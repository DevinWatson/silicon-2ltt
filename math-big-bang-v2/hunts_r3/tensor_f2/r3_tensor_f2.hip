// ============================================================================
// Round-3.5 Slot-0 90%-Duty-Cycle Native GPU Harvester — GF(2) Tensor-Rank Engine
//   Full Wave32 Collaborative Population-Beam Kauers-Moosbauer + Moosbauer-Poole
//   Flip-Graph + 8-Probe Scan + 1-Step Reduction Lookahead + Deeper +1/+2 `plus`
//   + Partner-Guided `split` & Cascading Collinear `merge` + Exact GL(n,F_2)
//   Elementary Shear Conjugation & Square Cyclic-Transpose + Sideways Beam
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO FP/BF16, ZERO scratch spills, ZERO divisions.
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3
//       -std=c++17 -Wall -Wextra -Werror hunts_r3/tensor_f2/r3_tensor_f2.hip
//       -o E:\math-big-bang-v2\hunts_r3\hsaco\r3_tensor_f2.hsaco
// ============================================================================

#include "../../hunts_r2/native/r2_abi.h"

#define DEV static inline __attribute__((device))
#define SHARED __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(64, 256)))

// ----------------------------------------------------------------------------
// Constants & Error Codes
// ----------------------------------------------------------------------------

static constexpr uint64_t R3_F2_CONST_MAGIC       = 0x52334632544E5301ULL;
static constexpr uint32_t R3_F2_CONST_VERSION     = 1u;
static constexpr uint32_t R3_F2_NUM_SHAPES        = 8u;
static constexpr uint32_t R3_F2_SEEDS_PER_SHAPE   = 4u;
static constexpr uint32_t R3_F2_MAX_RANK          = 128u;
static constexpr uint64_t R3_F2_CONST_TOTAL_BYTES = 51776ULL;
static constexpr uint32_t R3_F2_ARENA_INIT_MAGIC  = 0x52334632u;
static constexpr uint64_t R3_F2_NO_CHAMP_KEY      = 0xFFFFFFFFFFFFFFFFULL;
static constexpr uint32_t R3_F2_TRIPLES_PER_CHUNK = 14u;

static constexpr uint64_t R3_ERR_BAD_MAGIC        = 1ULL;
static constexpr uint64_t R3_ERR_BAD_HUNT_ID      = 2ULL;
static constexpr uint64_t R3_ERR_BAD_ARENA        = 3ULL;
static constexpr uint64_t R3_ERR_BAD_CONST        = 4ULL;
static constexpr uint64_t R3_ERR_BAD_BLOCK        = 5ULL;
static constexpr uint64_t R3_ERR_RANK_BOUNDS      = 6ULL;

// Per-warp unified LDS layout (448 uint32_t = 1,792 B per warp; 8 warps = 14,336 B <= 32,768 B)
static constexpr uint32_t WARP_LDS_STRIDE = 448u;
static constexpr uint32_t OFF_U           = 0u;
static constexpr uint32_t OFF_V           = 128u;
static constexpr uint32_t OFF_W           = 256u;
static constexpr uint32_t OFF_WM          = 384u;

// ----------------------------------------------------------------------------
// Constant Buffer Structures (51,776 B exact, matches build_const_r3_f2.py)
// ----------------------------------------------------------------------------

struct R3F2ConstHeader {
    uint64_t magic;
    uint32_t version;
    uint32_t num_shapes;
    uint32_t seeds_per_shape;
    uint32_t max_rank;
    uint64_t total_bytes;
    uint64_t reserved[4];
};

struct R3F2ShapeMeta {
    uint32_t tidx;
    uint32_t n;
    uint32_t m;
    uint32_t p;
    uint32_t dim_a;
    uint32_t dim_b;
    uint32_t dim_c;
    uint32_t schoolbook_rank;
    uint32_t record_rank;
    uint32_t best_seed_rank;
    uint32_t pad0;
    uint32_t pad1;
    uint32_t seed_ranks[4];
};

struct R3F2SeedScheme {
    uint32_t tidx;
    uint32_t sidx;
    uint32_t rank;
    uint32_t pad0;
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint64_t reserved[4];
    uint32_t U[R3_F2_MAX_RANK];
    uint32_t V[R3_F2_MAX_RANK];
    uint32_t W[R3_F2_MAX_RANK];
};

struct R3F2ConstBuf {
    R3F2ConstHeader hdr;
    R3F2ShapeMeta   shapes[R3_F2_NUM_SHAPES];
    R3F2SeedScheme  seeds[R3_F2_NUM_SHAPES * R3_F2_SEEDS_PER_SHAPE];
};

static_assert(sizeof(R3F2ConstHeader) == 64u, "R3F2ConstHeader must be 64 B");
static_assert(sizeof(R3F2ShapeMeta) == 64u, "R3F2ShapeMeta must be 64 B");
static_assert(sizeof(R3F2SeedScheme) == 1600u, "R3F2SeedScheme must be 1600 B");
static_assert(sizeof(R3F2ConstBuf) == R3_F2_CONST_TOTAL_BYTES, "R3F2ConstBuf size mismatch");

// ----------------------------------------------------------------------------
// Persistent Arena Layout (4,096 B global header + 4,096 B per walker slot)
//   At 1.75 GiB (1,879,048,192 B): 458,751 persistent walkers per stream
//   (917,502 across 2 async streams), each holding BOTH active (U,V,W) AND
//   immutable-when-pinned best (best_U, best_V, best_W) for race-free beam!
// ----------------------------------------------------------------------------

struct alignas(64) R3F2ArenaGlobalHeader {
    uint32_t best_even[R3_F2_NUM_SHAPES];        // Bank 0 global best rank per shape
    uint32_t best_odd[R3_F2_NUM_SHAPES];         // Bank 1 global best rank per shape
    uint64_t champ_even[R3_F2_NUM_SHAPES * 8u];  // Bank 0: 8 diverse champion buckets per shape
    uint64_t champ_odd[R3_F2_NUM_SHAPES * 8u];   // Bank 1: 8 diverse champion buckets per shape
    uint32_t init_magic;
    uint32_t hdr_pad0;                           // Align bank_seq to 8-byte boundary (offset 1096)
    uint64_t bank_seq[2];                        // Per-arena stream-local ping-pong stamps (batch_seq + 1)
    uint32_t pad[1024u - 278u];
};

struct alignas(64) R3F2WalkerSlot {
    uint64_t traj_seed;        // Exact episode starting seed
    uint64_t rng_state;        // Current in-episode SplitMix64 state
    uint64_t restart_epoch;    // Monotonic episode counter
    uint64_t best_sig_lo;      // Canonical 128-bit digest lo at best_step_idx
    uint64_t best_sig_hi;      // Canonical 128-bit digest hi at best_step_idx
    uint32_t tidx;             // Target shape index (0..7)
    uint32_t seed_idx;         // Seed index (0..3 const_buf, 4 = beam champion clone)
    uint32_t cur_rank;         // Current active rank (1..128)
    uint32_t best_rank;        // Best rank reached in current episode
    uint32_t best_step_idx;    // Step index (0..ep_len) where best_rank occurred
    uint32_t ep_step;          // Current step (0..ep_len; 0 => fresh load)
    uint32_t ep_len;           // Episode length
    uint32_t stagnation;       // Steps since last rank drop or sideways basin switch
    uint32_t walker_mode;      // 8-bit strategy hyperparameter word
    uint32_t flips_done;       // Diagnostic flip count in episode
    uint32_t plus_done;        // Diagnostic plus+split count in episode
    uint32_t best_flips_at;    // flips_done at best_step_idx
    uint32_t best_plus_at;     // plus_done at best_step_idx
    uint32_t slot_ever_best;   // Lowest rank stored in best_U/V/W (or initial seed rank)
    uint32_t emitted_best_rk;  // Lowest rank already emitted in current episode
    uint32_t best_stored_rk;   // Exact valid rank currently stored in best_U/V/W (0 = none)
    uint32_t tunnel_cool;      // Post-plus/split mixing cooldown (blocks immediate undo!)
    uint32_t tunneled_flag;    // 1 after a +1/+2 tunnel; enables sideways r==best_rank beam save
    uint32_t best_pop;         // Total popcount of scheme in best_U/V/W (for sparsity-aware beam!)
    uint32_t hdr_pad[3];       // Pad metadata header to exact 128 bytes
    uint32_t U[R3_F2_MAX_RANK];
    uint32_t V[R3_F2_MAX_RANK];
    uint32_t W[R3_F2_MAX_RANK];
    uint32_t best_U[R3_F2_MAX_RANK];
    uint32_t best_V[R3_F2_MAX_RANK];
    uint32_t best_W[R3_F2_MAX_RANK];
    uint32_t tail_pad[224];    // 128 + 1536 + 1536 + 896 = 4,096 B exact!
};

static_assert(sizeof(R3F2ArenaGlobalHeader) == 4096u, "R3F2ArenaGlobalHeader must be 4096 B");
static_assert(sizeof(R3F2WalkerSlot) == 4096u, "R3F2WalkerSlot must be 4096 B");

// ----------------------------------------------------------------------------
// Canonical 7-Round BLAKE3_u64("SG3:RNG", seed || epoch || kid || wid) & SM64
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

DEV uint64_t bb3_sg3_rng_seed(uint64_t seed, uint64_t epoch, uint64_t kid, uint64_t wid) {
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
    st += 0x9E3779B97F4A7C15ULL;
    return sm64_mix(st);
}

DEV uint32_t mod_u10(uint32_t x, uint32_t m) {
    if (m <= 1u) return 0u;
    uint32_t r = x & 1023u;
    #pragma clang loop unroll(disable)
    for (int32_t b = 9; b >= 0; b--) {
        uint32_t sub = m << (uint32_t)b;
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

// Zero-division exact ceil(r / 14) for r in 1..128
DEV uint32_t ceil_div_14(uint32_t r) {
    uint32_t q = 0u;
    uint32_t rem = r;
    #pragma clang loop unroll(disable)
    while (rem > 14u) {
        rem -= 14u;
        q += 1u;
    }
    return q + 1u;
}

DEV void warp_lds_fence() {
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

DEV uint32_t select_from_4words_lds(const uint32_t* s_lds, uint32_t base_off, uint32_t rem) {
    uint32_t w0 = s_lds[base_off + 0u];
    uint32_t c0 = (uint32_t)__builtin_popcount(w0);
    if (rem < c0) return select_nth_bit32(w0, rem);
    rem -= c0;
    uint32_t w1 = s_lds[base_off + 1u];
    uint32_t c1 = (uint32_t)__builtin_popcount(w1);
    if (rem < c1) return 32u + select_nth_bit32(w1, rem);
    rem -= c1;
    uint32_t w2 = s_lds[base_off + 2u];
    uint32_t c2 = (uint32_t)__builtin_popcount(w2);
    if (rem < c2) return 64u + select_nth_bit32(w2, rem);
    rem -= c2;
    return 96u + select_nth_bit32(s_lds[base_off + 3u], rem);
}

// ----------------------------------------------------------------------------
// Round-4 Exact Weighted Shape Schedule, Seed Picker & Symmetry Primitives
// ----------------------------------------------------------------------------

// 16-slot nibble schedule [0,1,2,3,4,5,6,7, 2,3,4,5, 2,3,4,5]:
//   75% weight on WR-adjacent shapes (<3,4,4>:3, <4,4,4>:3, <3,4,5>:3, <4,4,5>:3);
//   keeps <3,3,3>:1, <3,3,4>:1, <4,5,5>:1, <5,5,5>:1 active AND maps w=0..7 -> tidx=0..7!
DEV uint32_t choose_tidx_for_walker(uint64_t w, uint32_t focus) {
    if (focus >= 1u && focus <= R3_F2_NUM_SHAPES) return focus - 1u;
    uint32_t shift = (uint32_t)((w & 15ULL) << 2);
    return (uint32_t)((0x5432543276543210ULL >> shift) & 7ULL);
}

DEV uint32_t choose_seed_for_epoch(uint64_t walker_idx, uint64_t epoch, uint64_t aux_flags) {
    if ((aux_flags & 0x10ULL) != 0ULL) return 3u; // Schoolbook-only calibration mode
    if (epoch == 0ULL) return (uint32_t)((walker_idx >> 4) & 3ULL);
    uint32_t h = (uint32_t)(sm64_mix(walker_idx ^ (epoch * 0x9E3779B97F4A7C15ULL)) & 7ULL);
    if (h >= 6u) return 3u; // 25% schoolbook exploration (prevents degree-0 black-hole absorption!)
    return mod_u10(h, 3u);  // 25% each for seeds 0, 1, 2
}

DEV uint32_t col0_mask(uint32_t rows, uint32_t cols) {
    uint32_t m = 0u;
    uint32_t sh = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t rr = 0u; rr < rows; rr++) {
        m |= (1u << sh);
        sh += cols;
    }
    return m;
}

DEV uint32_t transpose_sq_mask(uint32_t x, uint32_t n) {
    uint32_t out = 0u;
    uint32_t pos = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t rr = 0u; rr < n; rr++) {
        uint32_t q = rr;
        #pragma clang loop unroll(disable)
        for (uint32_t cc = 0u; cc < n; cc++) {
            if ((x >> pos) & 1u) out |= (1u << q);
            pos += 1u;
            q += n;
        }
    }
    return out;
}

// Exact tensor-preserving cyclic-transpose (square shapes) or GL(n)xGL(m)xGL(p) shear (all shapes)
DEV void warp_apply_symmetry(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t r,
    uint32_t n,
    uint32_t m,
    uint32_t p,
    uint64_t d,
    uint32_t lane
) {
    uint32_t chunks = (r + 31u) >> 5;
    if (n == m && m == p && ((d >> 60) & 3ULL) == 0ULL) {
        // Exact cyclic trace symmetry: (U, V, W) -> (V, W^T, U^T)
        #pragma clang loop unroll(disable)
        for (uint32_t ch = 0u; ch < chunks; ch++) {
            uint32_t k = (ch << 5) + lane;
            if (k < r) {
                uint32_t uk = s_lds[wbase + OFF_U + k];
                uint32_t vk = s_lds[wbase + OFF_V + k];
                uint32_t wk = s_lds[wbase + OFF_W + k];
                s_lds[wbase + OFF_U + k] = vk;
                s_lds[wbase + OFF_V + k] = transpose_sq_mask(wk, n);
                s_lds[wbase + OFF_W + k] = transpose_sq_mask(uk, n);
            }
        }
    } else {
        // Exact invertible GL(n)xGL(m)xGL(p) elementary shear conjugation over GF(2)
        uint32_t which = mod_u10((uint32_t)d, 3u);
        uint32_t dim = (which == 0u) ? n : ((which == 1u) ? m : p);
        uint32_t a = mod_u10((uint32_t)(d >> 8), dim);
        uint32_t br = mod_u10((uint32_t)(d >> 16), dim - 1u);
        uint32_t b = (br >= a) ? (br + 1u) : br;
        if (which == 0u) {
            uint32_t rm_a = (1u << m) - 1u;
            uint32_t rm_c = (1u << p) - 1u;
            uint32_t am = a * m, bm = b * m, ap = a * p, bp = b * p;
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < chunks; ch++) {
                uint32_t k = (ch << 5) + lane;
                if (k < r) {
                    uint32_t uk = s_lds[wbase + OFF_U + k];
                    uint32_t wk = s_lds[wbase + OFF_W + k];
                    s_lds[wbase + OFF_U + k] = uk ^ (((uk >> am) & rm_a) << bm);
                    s_lds[wbase + OFF_W + k] = wk ^ (((wk >> bp) & rm_c) << ap);
                }
            }
        } else if (which == 1u) {
            uint32_t cm_a = col0_mask(n, m);
            uint32_t rm_b = (1u << p) - 1u;
            uint32_t ap = a * p, bp = b * p;
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < chunks; ch++) {
                uint32_t k = (ch << 5) + lane;
                if (k < r) {
                    uint32_t uk = s_lds[wbase + OFF_U + k];
                    uint32_t vk = s_lds[wbase + OFF_V + k];
                    s_lds[wbase + OFF_U + k] = uk ^ (((uk >> b) & cm_a) << a);
                    s_lds[wbase + OFF_V + k] = vk ^ (((vk >> ap) & rm_b) << bp);
                }
            }
        } else {
            uint32_t cm_b = col0_mask(m, p);
            uint32_t cm_c = col0_mask(n, p);
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < chunks; ch++) {
                uint32_t k = (ch << 5) + lane;
                if (k < r) {
                    uint32_t vk = s_lds[wbase + OFF_V + k];
                    uint32_t wk = s_lds[wbase + OFF_W + k];
                    s_lds[wbase + OFF_V + k] = vk ^ (((vk >> b) & cm_b) << a);
                    s_lds[wbase + OFF_W + k] = wk ^ (((wk >> a) & cm_c) << b);
                }
            }
        }
    }
    warp_lds_fence();
}

// ----------------------------------------------------------------------------
// Unified Single-Instance Cascading Reduction Queue (Collinear Merge + Zero Drop)
// ----------------------------------------------------------------------------

DEV void warp_drain_reduce_queue(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t& r,
    uint32_t lane
) {
    uint32_t wm_off = wbase + OFF_WM;
    #pragma clang loop unroll(disable)
    for (uint32_t q = 0u; q < 3u; q++) {
        uint32_t p = s_lds[wm_off + 12u + q];
        if (p >= r) continue;

        #pragma clang loop unroll(disable)
        for (uint32_t chain = 0u; chain < 6u; chain++) {
            if (p >= r) break;
            uint32_t up = s_lds[wbase + OFF_U + p];
            uint32_t vp = s_lds[wbase + OFF_V + p];
            uint32_t wp = s_lds[wbase + OFF_W + p];
            uint32_t last = r - 1u;

            if (up == 0u || vp == 0u || wp == 0u) {
                if (lane == 0u) {
                    if (p != last) {
                        s_lds[wbase + OFF_U + p] = s_lds[wbase + OFF_U + last];
                        s_lds[wbase + OFF_V + p] = s_lds[wbase + OFF_V + last];
                        s_lds[wbase + OFF_W + p] = s_lds[wbase + OFF_W + last];
                    }
                    #pragma clang loop unroll(disable)
                    for (uint32_t t = q + 1u; t < 3u; t++) {
                        uint32_t idx = s_lds[wm_off + 12u + t];
                        if (idx == p) s_lds[wm_off + 12u + t] = 0xFFFFFFFFu;
                        else if (p != last && idx == last) s_lds[wm_off + 12u + t] = p;
                    }
                }
                warp_lds_fence();
                r = last;
                break;
            }

            uint32_t hit = 0xFFFFFFFFu;
            uint32_t chunks = (r + 31u) >> 5;
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < chunks; ch++) {
                uint32_t k = (ch << 5) + lane;
                bool m2 = false;
                if (k < r && k != p) {
                    bool eu = (s_lds[wbase + OFF_U + k] == up);
                    bool ev = (s_lds[wbase + OFF_V + k] == vp);
                    bool ew = (s_lds[wbase + OFF_W + k] == wp);
                    m2 = (eu && ev) || (eu && ew) || (ev && ew);
                }
                uint32_t bm = __builtin_amdgcn_ballot_w32(m2);
                if (bm != 0u) {
                    hit = (ch << 5) + (uint32_t)__builtin_ctz(bm);
                    break;
                }
            }
            if (hit == 0xFFFFFFFFu) break;

            if (lane == 0u) {
                if (s_lds[wbase + OFF_U + hit] == up && s_lds[wbase + OFF_V + hit] == vp) {
                    s_lds[wbase + OFF_W + hit] ^= wp;
                } else if (s_lds[wbase + OFF_U + hit] == up && s_lds[wbase + OFF_W + hit] == wp) {
                    s_lds[wbase + OFF_V + hit] ^= vp;
                } else {
                    s_lds[wbase + OFF_U + hit] ^= up;
                }
                if (p != last) {
                    s_lds[wbase + OFF_U + p] = s_lds[wbase + OFF_U + last];
                    s_lds[wbase + OFF_V + p] = s_lds[wbase + OFF_V + last];
                    s_lds[wbase + OFF_W + p] = s_lds[wbase + OFF_W + last];
                }
                #pragma clang loop unroll(disable)
                for (uint32_t t = q + 1u; t < 3u; t++) {
                    uint32_t idx = s_lds[wm_off + 12u + t];
                    if (idx == p) s_lds[wm_off + 12u + t] = 0xFFFFFFFFu;
                    else if (p != last && idx == last) s_lds[wm_off + 12u + t] = p;
                }
            }
            warp_lds_fence();
            if (p != last && hit == last) hit = p;
            r = last;
            p = hit;
        }
    }
}

// ----------------------------------------------------------------------------
// Round-3.5 Partner-Guided `split` + Flip & XOR-Closure / Min-Hamming `plus`
// ----------------------------------------------------------------------------

DEV void warp_apply_tunnel_jump(
    uint32_t* s_lds,
    uint32_t wbase,
    uint32_t& r,
    uint64_t d,
    uint32_t walker_mode,
    uint32_t lane
) {
    uint32_t wm_off = wbase + OFF_WM;
    if (lane == 0u) {
        s_lds[wm_off + 12u] = 0xFFFFFFFFu;
        s_lds[wm_off + 13u] = 0xFFFFFFFFu;
        s_lds[wm_off + 14u] = 0xFFFFFFFFu;
    }
    warp_lds_fence();

    uint32_t i = mod_u10((uint32_t)d, r);
    uint32_t new_idx = r;
    uint32_t move_kind = (uint32_t)((d >> 56) & 3ULL);
    uint32_t did_split = 0u;
    uint32_t chunks = (r + 31u) >> 5;

    if (move_kind == 0u) {
        // ---- Exact Partner-Guided `split` + Immediate Flip (NEVER self-destructs!) ----
        // Splits factor a_i = a_j ^ (a_i ^ a_j) preferring exact strict submask (a_i & a_j == a_j)
        // or minimum XOR weight with an existing partner j, then immediately flips with j!
        uint32_t ax = mod_u10((uint32_t)(d >> 16), 3u);
        uint32_t a_off = wbase + (ax << 7);
        uint32_t ai = s_lds[a_off + i];

        uint32_t my_sc = 127u;
        uint32_t my_j = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t ch = 0u; ch < chunks; ch++) {
            uint32_t k = (ch << 5) + lane;
            if (k < r && k != i) {
                uint32_t ak = s_lds[a_off + k];
                if (ak != ai) {
                    uint32_t xw = (uint32_t)__builtin_popcount(ai ^ ak);
                    uint32_t sc = ((ai & ak) == ak) ? xw : (32u + xw);
                    if (sc > 126u) sc = 126u;
                    if (sc < my_sc) { my_sc = sc; my_j = k; }
                }
            }
        }
        uint32_t active = 0xFFFFFFFFu;
        #pragma clang loop unroll(disable)
        for (int32_t b = 6; b >= 0; b--) {
            uint32_t bit = 1u << (uint32_t)b;
            uint32_t m = __builtin_amdgcn_ballot_w32((my_sc & bit) == 0u) & active;
            if (m != 0u) active = m;
        }
        uint32_t win_lane = (uint32_t)__builtin_ctz(active);
        uint32_t min_sc = __builtin_amdgcn_readlane(my_sc, win_lane);
        uint32_t j = __builtin_amdgcn_readlane(my_j, win_lane);

        if (min_sc < 127u) {
            uint32_t sdir = (uint32_t)((d >> 32) & 1ULL);
            if (lane == 0u) {
                uint32_t ui = s_lds[wbase + OFF_U + i];
                uint32_t vi = s_lds[wbase + OFF_V + i];
                uint32_t wi = s_lds[wbase + OFF_W + i];
                uint32_t uj = s_lds[wbase + OFF_U + j];
                uint32_t vj = s_lds[wbase + OFF_V + j];
                uint32_t wj = s_lds[wbase + OFF_W + j];
                if (ax == 0u) {
                    s_lds[wbase + OFF_U + i] = ui ^ uj;
                    if (sdir == 0u) {
                        s_lds[wbase + OFF_W + j] = wi ^ wj;
                        s_lds[wbase + OFF_U + new_idx] = uj;
                        s_lds[wbase + OFF_V + new_idx] = vi ^ vj;
                        s_lds[wbase + OFF_W + new_idx] = wi;
                    } else {
                        s_lds[wbase + OFF_V + j] = vi ^ vj;
                        s_lds[wbase + OFF_U + new_idx] = uj;
                        s_lds[wbase + OFF_V + new_idx] = vi;
                        s_lds[wbase + OFF_W + new_idx] = wi ^ wj;
                    }
                } else if (ax == 1u) {
                    s_lds[wbase + OFF_V + i] = vi ^ vj;
                    if (sdir == 0u) {
                        s_lds[wbase + OFF_W + j] = wi ^ wj;
                        s_lds[wbase + OFF_U + new_idx] = ui ^ uj;
                        s_lds[wbase + OFF_V + new_idx] = vj;
                        s_lds[wbase + OFF_W + new_idx] = wi;
                    } else {
                        s_lds[wbase + OFF_U + j] = ui ^ uj;
                        s_lds[wbase + OFF_U + new_idx] = ui;
                        s_lds[wbase + OFF_V + new_idx] = vj;
                        s_lds[wbase + OFF_W + new_idx] = wi ^ wj;
                    }
                } else {
                    s_lds[wbase + OFF_W + i] = wi ^ wj;
                    if (sdir == 0u) {
                        s_lds[wbase + OFF_V + j] = vi ^ vj;
                        s_lds[wbase + OFF_U + new_idx] = ui ^ uj;
                        s_lds[wbase + OFF_V + new_idx] = vi;
                        s_lds[wbase + OFF_W + new_idx] = wj;
                    } else {
                        s_lds[wbase + OFF_U + j] = ui ^ uj;
                        s_lds[wbase + OFF_U + new_idx] = ui;
                        s_lds[wbase + OFF_V + new_idx] = vi ^ vj;
                        s_lds[wbase + OFF_W + new_idx] = wj;
                    }
                }
                s_lds[wm_off + 12u] = new_idx;
                s_lds[wm_off + 13u] = j;
                s_lds[wm_off + 14u] = i;
            }
            warp_lds_fence();
            r = new_idx + 1u;
            did_split = 1u;
        }
    }

    if (did_split == 0u) {
        // ---- Kauers-Moosbauer `plus` with XOR-Closure External-Edge Bias ----
        uint32_t j = 0u;
        uint32_t ui = s_lds[wbase + OFF_U + i];
        uint32_t vi = s_lds[wbase + OFF_V + i];
        uint32_t wi = s_lds[wbase + OFF_W + i];

        if (move_kind == 1u || move_kind == 2u) {
            uint32_t best_j = 0u;
            uint32_t best_sc = 0u;
            uint32_t seed_c = (uint32_t)(d >> 10);
            #pragma clang loop unroll(disable)
            for (uint32_t pr = 0u; pr < 6u; pr++) {
                uint32_t cr = mod_u10(seed_c + pr * 19u, r - 1u);
                uint32_t cand = (cr >= i) ? (cr + 1u) : cr;
                uint32_t xu = ui ^ s_lds[wbase + OFF_U + cand];
                uint32_t xv = vi ^ s_lds[wbase + OFF_V + cand];
                uint32_t xw = wi ^ s_lds[wbase + OFF_W + cand];
                uint32_t hu = 0u, hv = 0u, hw = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t ch = 0u; ch < chunks; ch++) {
                    uint32_t k = (ch << 5) + lane;
                    bool mu = (k < r) && (s_lds[wbase + OFF_U + k] == xu);
                    bool mv = (k < r) && (s_lds[wbase + OFF_V + k] == xv);
                    bool mw = (k < r) && (s_lds[wbase + OFF_W + k] == xw);
                    hu |= __builtin_amdgcn_ballot_w32(mu);
                    hv |= __builtin_amdgcn_ballot_w32(mv);
                    hw |= __builtin_amdgcn_ballot_w32(mw);
                }
                uint32_t sc = ((hu != 0u) ? 1u : 0u) + ((hv != 0u) ? 1u : 0u) + ((hw != 0u) ? 1u : 0u);
                if (pr == 0u || sc > best_sc) {
                    best_sc = sc;
                    best_j = cand;
                    if (best_sc >= 2u) break;
                }
            }
            j = best_j;
        } else if ((walker_mode & 1u) != 0u) {
            uint32_t my_h = 127u;
            uint32_t my_j = (i == 0u) ? 1u : 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < chunks; ch++) {
                uint32_t k = (ch << 5) + lane;
                if (k < r && k != i) {
                    uint32_t h = (uint32_t)__builtin_popcount(s_lds[wbase + OFF_U + k] ^ ui)
                               + (uint32_t)__builtin_popcount(s_lds[wbase + OFF_V + k] ^ vi)
                               + (uint32_t)__builtin_popcount(s_lds[wbase + OFF_W + k] ^ wi);
                    if (h > 126u) h = 126u;
                    if (h < my_h) { my_h = h; my_j = k; }
                }
            }
            uint32_t active = 0xFFFFFFFFu;
            #pragma clang loop unroll(disable)
            for (int32_t b = 6; b >= 0; b--) {
                uint32_t bit = 1u << (uint32_t)b;
                uint32_t m = __builtin_amdgcn_ballot_w32((my_h & bit) == 0u) & active;
                if (m != 0u) active = m;
            }
            j = __builtin_amdgcn_readlane(my_j, (uint32_t)__builtin_ctz(active));
        } else {
            uint32_t jr = mod_u10((uint32_t)(d >> 10), r - 1u);
            j = (jr >= i) ? (jr + 1u) : jr;
        }

        uint32_t ptype = mod_u10((uint32_t)(d >> 20), 3u);
        if (lane == 0u) {
            uint32_t uj = s_lds[wbase + OFF_U + j];
            uint32_t vj = s_lds[wbase + OFF_V + j];
            uint32_t wj = s_lds[wbase + OFF_W + j];
            if (ptype == 0u) {
                s_lds[wbase + OFF_U + new_idx] = ui;
                s_lds[wbase + OFF_V + new_idx] = vi ^ vj;
                s_lds[wbase + OFF_W + new_idx] = wj;
                s_lds[wbase + OFF_W + i] = wi ^ wj;
                s_lds[wbase + OFF_U + j] = ui ^ uj;
            } else if (ptype == 1u) {
                s_lds[wbase + OFF_U + new_idx] = uj;
                s_lds[wbase + OFF_V + new_idx] = vi;
                s_lds[wbase + OFF_W + new_idx] = wi ^ wj;
                s_lds[wbase + OFF_U + i] = ui ^ uj;
                s_lds[wbase + OFF_V + j] = vi ^ vj;
            } else {
                s_lds[wbase + OFF_U + new_idx] = ui ^ uj;
                s_lds[wbase + OFF_V + new_idx] = vj;
                s_lds[wbase + OFF_W + new_idx] = wi;
                s_lds[wbase + OFF_V + i] = vi ^ vj;
                s_lds[wbase + OFF_W + j] = wi ^ wj;
            }
            s_lds[wm_off + 12u] = new_idx;
            s_lds[wm_off + 13u] = j;
            s_lds[wm_off + 14u] = i;
        }
        warp_lds_fence();
        r = new_idx + 1u;
    }

    warp_drain_reduce_queue(s_lds, wbase, r, lane);
}

// ----------------------------------------------------------------------------
// Validation, CAS-Capped Multi-Record Claim, and Block-Wide Warp Reduction
// ----------------------------------------------------------------------------

DEV uint64_t validate_cfg_and_const(
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg
) {
    if (cfg->abi_magic != R2_ABI_MAGIC) return R3_ERR_BAD_MAGIC;
    if (cfg->hunt_id != R2_HUNT_ID_PVSNP) return R3_ERR_BAD_HUNT_ID;
    if (cfg->arena_bytes < 8192ULL) return R3_ERR_BAD_ARENA;
    if (cfg->block_threads < 32u || cfg->block_threads > 256u || (cfg->block_threads & 31u) != 0u) {
        return R3_ERR_BAD_BLOCK;
    }
    if (const_buf == nullptr || cfg->const_bytes != R3_F2_CONST_TOTAL_BYTES) return R3_ERR_BAD_CONST;
    const R3F2ConstBuf* cb = reinterpret_cast<const R3F2ConstBuf*>(const_buf);
    if (cb->hdr.magic != R3_F2_CONST_MAGIC || cb->hdr.version != R3_F2_CONST_VERSION) {
        return R3_ERR_BAD_CONST;
    }
    return 0ULL;
}

// Atomically reserve `count` contiguous records in out_records, or fail cleanly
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

DEV void reduce_block_warps(
    uint32_t warp_id,
    uint32_t lane,
    uint32_t n_warps,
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
        for (uint32_t w = 0u; w < n_warps; w++) {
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

DEV uint32_t hash_lds_scheme(
    const uint32_t* s_lds,
    uint32_t wbase,
    uint32_t r,
    uint64_t& sig_lo,
    uint64_t& sig_hi
) {
    uint64_t h0 = 0x5233463253494730ULL ^ ((uint64_t)r * 0x9E3779B97F4A7C15ULL);
    uint64_t h1 = 0x5233463253494731ULL ^ (((uint64_t)r << 32) | (uint64_t)r);
    uint32_t pop = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t hi = 0u; hi < r; hi++) {
        uint32_t u32 = s_lds[wbase + OFF_U + hi];
        uint32_t v32 = s_lds[wbase + OFF_V + hi];
        uint32_t w32 = s_lds[wbase + OFF_W + hi];
        pop += (uint32_t)__builtin_popcount(u32)
             + (uint32_t)__builtin_popcount(v32)
             + (uint32_t)__builtin_popcount(w32);
        uint64_t uu = (uint64_t)u32;
        uint64_t vv = (uint64_t)v32;
        uint64_t ww = (uint64_t)w32;
        uint64_t a = uu | (vv << 32);
        uint64_t b = ww | ((uu ^ vv) << 32);
        h0 ^= sm64_mix(a ^ sm64_mix(b ^ 0xA0761D6478BD642FULL));
        h1 += sm64_mix(b ^ sm64_mix(a ^ 0xE7037ED1A0B428DBULL));
    }
    sig_lo = sm64_mix(h0 ^ (uint64_t)r);
    sig_hi = sm64_mix(h1 ^ ((uint64_t)r << 16));
    return (pop > 4095u) ? 4095u : pop;
}

// ============================================================================
// Kernel 1: r2_init_state — Fast Deterministic Persistent Arena Initialization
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

    uint32_t bsz = cfg->block_threads;
    if (lid >= bsz) return;

    uint32_t n_warps = bsz >> 5;
    uint32_t warp_id = lid >> 5;
    uint32_t lane = lid & 31u;

    const R3F2ConstBuf* cb = reinterpret_cast<const R3F2ConstBuf*>(const_buf);
    R3F2ArenaGlobalHeader* ghdr = reinterpret_cast<R3F2ArenaGlobalHeader*>(state_arena);
    R3F2WalkerSlot* slots = reinterpret_cast<R3F2WalkerSlot*>(state_arena + 4096u);
    uint64_t num_walkers = (cfg->arena_bytes >> 12) - 1ULL;
    uint64_t gwarp = (uint64_t)wgid * (uint64_t)n_warps + (uint64_t)warp_id;
    uint64_t total_warps = (uint64_t)cfg->grid_blocks * (uint64_t)n_warps;

    if (wgid == 0u && lid == 0u) {
        uint32_t force_sb = ((cfg->aux_flags & 0x10ULL) != 0ULL) ? 1u : 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t t = 0u; t < R3_F2_NUM_SHAPES; t++) {
            uint32_t init_r = force_sb ? cb->shapes[t].schoolbook_rank : (cb->shapes[t].best_seed_rank + 1u);
            ghdr->best_even[t] = init_r;
            ghdr->best_odd[t] = init_r;
            #pragma clang loop unroll(disable)
            for (uint32_t b = 0u; b < 8u; b++) {
                ghdr->champ_even[t * 8u + b] = R3_F2_NO_CHAMP_KEY;
                ghdr->champ_odd[t * 8u + b] = R3_F2_NO_CHAMP_KEY;
            }
        }
        ghdr->init_magic = R3_F2_ARENA_INIT_MAGIC;
        ghdr->hdr_pad0 = 0u;
        ghdr->bank_seq[0] = 0ULL;
        ghdr->bank_seq[1] = 0ULL;
    }

    uint64_t w_evals = 0ULL;
    uint64_t w_xlo = 0ULL;
    uint64_t w_xhi = 0ULL;
    uint32_t focus = (uint32_t)(cfg->aux_flags & 0xFULL);

    if (lane == 0u) {
        #pragma clang loop unroll(disable)
        for (uint64_t w = gwarp; w < num_walkers; w += total_warps) {
            uint32_t tidx = choose_tidx_for_walker(w, focus);
            uint32_t sidx = choose_seed_for_epoch(w, 0ULL, cfg->aux_flags);
            uint64_t traj_seed = bb3_sg3_rng_seed(cfg->seed_u64, 0ULL, (uint64_t)tidx, w);
            uint32_t wmode = (uint32_t)((traj_seed >> 40) & 0xFFULL);
            uint32_t ep_len = 1024u << (((wmode >> 6) & 3u) << 1); // {1024, 4096, 16384, 65536}
            const R3F2SeedScheme* sd = &cb->seeds[tidx * R3_F2_SEEDS_PER_SHAPE + sidx];
            uint32_t srk = sd->rank;

            R3F2WalkerSlot* sl = &slots[w];
            sl->traj_seed       = traj_seed;
            sl->rng_state       = traj_seed;
            sl->restart_epoch   = 0ULL;
            sl->best_sig_lo     = sd->sig_lo;
            sl->best_sig_hi     = sd->sig_hi;
            sl->tidx            = tidx;
            sl->seed_idx        = sidx;
            sl->cur_rank        = srk;
            sl->best_rank       = srk;
            sl->best_step_idx   = 0u;
            sl->ep_step         = 0u;
            sl->ep_len          = ep_len;
            sl->stagnation      = 0u;
            sl->walker_mode     = wmode;
            sl->flips_done      = 0u;
            sl->plus_done       = 0u;
            sl->best_flips_at   = 0u;
            sl->best_plus_at    = 0u;
            sl->slot_ever_best  = srk;
            sl->emitted_best_rk = srk;
            sl->best_stored_rk  = 0u;
            sl->tunnel_cool     = 0u;
            sl->tunneled_flag   = 0u;
            sl->best_pop        = 4095u;
            #pragma clang loop unroll(disable)
            for (uint32_t p = 0u; p < 3u; p++) {
                sl->hdr_pad[p] = 0u;
            }

            w_evals += 1ULL;
            w_xlo ^= sd->sig_lo ^ ((uint64_t)tidx << 56);
            w_xhi ^= sm64_mix(traj_seed ^ w);
        }
    }

    reduce_block_warps(warp_id, lane, n_warps, s_red, w_evals, 0ULL, w_xlo, w_xhi, 0ULL, 0ULL, 0ULL, stats);
}

// ============================================================================
// Kernel 2: r2_step_batch — Round-3.5 Wave32 Flip-Graph + +1/+2 `plus`/`split`
//           + GL Shear & Cyclic-Transpose + Sideways-Diverse Population Beam
// ============================================================================

KERNEL void r2_step_batch(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records
) {
    SHARED uint32_t s_lds[8u * WARP_LDS_STRIDE];

    uint32_t lid = __builtin_amdgcn_workitem_id_x();
    uint32_t wgid = __builtin_amdgcn_workgroup_id_x();
    uint64_t cfg_err = validate_cfg_and_const(const_buf, cfg);
    if (cfg_err != 0ULL) {
        if (wgid == 0u && lid == 0u) {
            __atomic_fetch_max(&stats->error_code, cfg_err, __ATOMIC_RELAXED);
        }
        return;
    }

    uint32_t bsz = cfg->block_threads;
    if (lid >= bsz) return;

    uint32_t n_warps = bsz >> 5;
    uint32_t warp_id = lid >> 5;
    uint32_t lane = lid & 31u;
    uint32_t wbase = warp_id * WARP_LDS_STRIDE;
    uint32_t wm_off = wbase + OFF_WM;

    uint64_t num_walkers = (cfg->arena_bytes >> 12) - 1ULL;
    uint64_t gwarp = (uint64_t)wgid * (uint64_t)n_warps + (uint64_t)warp_id;

    uint64_t w_evals = 0ULL;
    uint64_t w_hits = 0ULL;
    uint64_t w_xlo = 0ULL;
    uint64_t w_xhi = 0ULL;
    uint64_t w_ma = 0ULL;
    uint64_t w_mb = 0ULL;
    uint64_t w_err = 0ULL;

    R3F2ArenaGlobalHeader* ghdr = reinterpret_cast<R3F2ArenaGlobalHeader*>(state_arena);

    // Stream-local race-free ping-pong bank selection (works for --streams 1, 2, or N!):
    // Each stream's arena toggles bank 0 <-> bank 1 strictly on its own launches via stamp = batch_seq + 1.
    uint64_t stamp = cfg->batch_seq + 1ULL;
    uint64_t bseq0 = __atomic_load_n(&ghdr->bank_seq[0], __ATOMIC_RELAXED);
    uint64_t bseq1 = __atomic_load_n(&ghdr->bank_seq[1], __ATOMIC_RELAXED);
    uint32_t wr_bank = (bseq0 == stamp) ? 0u : ((bseq1 == stamp) ? 1u : ((bseq1 > bseq0) ? 0u : 1u));
    uint32_t rd_bank = wr_bank ^ 1u;
    if (wgid == 0u) {
        uint32_t* rd_b0 = (rd_bank == 0u) ? ghdr->best_even  : ghdr->best_odd;
        uint32_t* wr_b0 = (wr_bank == 0u) ? ghdr->best_even  : ghdr->best_odd;
        uint64_t* rd_c0 = (rd_bank == 0u) ? ghdr->champ_even : ghdr->champ_odd;
        uint64_t* wr_c0 = (wr_bank == 0u) ? ghdr->champ_even : ghdr->champ_odd;
        #pragma clang loop unroll(disable)
        for (uint32_t k = lid; k < 64u; k += bsz) {
            uint64_t rck0 = rd_c0[k];
            if (rck0 != R3_F2_NO_CHAMP_KEY) {
                __atomic_fetch_min(&wr_c0[k], rck0, __ATOMIC_RELAXED);
            }
            if (k < R3_F2_NUM_SHAPES) {
                __atomic_fetch_min(&wr_b0[k], rd_b0[k], __ATOMIC_RELAXED);
            }
        }
        if (lid == 0u) {
            __atomic_store_n(&ghdr->bank_seq[wr_bank], stamp, __ATOMIC_RELAXED);
        }
    }

    if (gwarp < num_walkers) {
        const R3F2ConstBuf* cb = reinterpret_cast<const R3F2ConstBuf*>(const_buf);
        R3F2WalkerSlot* slots = reinterpret_cast<R3F2WalkerSlot*>(state_arena + 4096u);

        uint64_t walker_idx = mod_u64((cfg->work_offset >> 5) + gwarp, num_walkers);
        R3F2WalkerSlot* sl = &slots[walker_idx];

        // wm[0..11]: partner masks (mu/mv/mw); wm[12..14]: reduction queue
        // wm[16..17]: traj_seed      wm[18..19]: restart_epoch   wm[20..21]: best_sig_lo   wm[22..23]: best_sig_hi
        // wm[24]: seed_idx           wm[25]: best_step_idx       wm[26]: ep_len            wm[27]: flips_done
        // wm[28]: plus_done          wm[29]: best_flips_at       wm[30]: best_plus_at      wm[31]: slot_ever_best
        // wm[32]: emitted_best_rk    wm[33]: emit_flag           wm[34]: emit_seed_idx     wm[35]: emit_best_rk
        // wm[36]: emit_wmode         wm[37]: emit_best_step      wm[38]: best_stored_rk    wm[39]: is_pinned_champ
        // wm[40]: rd_champ_rk        wm[41..42]: rd_champ_idx    wm[43..44]: emit_epoch    wm[45..46]: emit_sig_lo
        // wm[47..48]: emit_sig_hi    wm[49]: prev_global_best    wm[50]: rec_rank          wm[51]: thin_early_ok
        // wm[52]: flags (bit0=small_arena, bit1=wr_bank, bit2=thin32)  wm[53]: tidx        wm[54..55]: walker_idx
        // wm[56..57]: w_hits         wm[58]: wrote_best_this_batch  wm[59]: should_save_tmp
        // wm[60]: packed (n | m<<8 | p<<16 | best_seed_rk<<24)
        // wm[61]: tunnel_cool        wm[62]: tunneled_flag       wm[63]: best_pop
        uint32_t r           = sl->cur_rank;
        uint32_t best_rank   = sl->best_rank;
        uint32_t ep_step     = sl->ep_step;
        uint32_t stagnation  = sl->stagnation;
        uint32_t walker_mode = sl->walker_mode;
        uint64_t rng         = sl->rng_state;

        if (lane == 0u) {
            uint32_t tidx = sl->tidx & 7u;
            uint32_t my_b = (uint32_t)((walker_idx >> 4) & 7ULL);
            uint32_t* rd_best_arr = (rd_bank == 0u) ? ghdr->best_even  : ghdr->best_odd;
            uint64_t* rd_ch_arr   = (rd_bank == 0u) ? ghdr->champ_even : ghdr->champ_odd;

            uint32_t prev_gb = rd_best_arr[tidx];
            uint64_t my_ckey = rd_ch_arr[tidx * 8u + my_b];
            uint32_t is_pinned = (my_ckey != R3_F2_NO_CHAMP_KEY && (my_ckey & 0xFFFFFFFFULL) == walker_idx) ? 1u : 0u;

            // Scan all 8 buckets for tidx to find min champion rank, then pick a diverse top bucket!
            uint32_t min_c_rk = 255u;
            #pragma clang loop unroll(disable)
            for (uint32_t b = 0u; b < 8u; b++) {
                uint64_t ck = rd_ch_arr[tidx * 8u + b];
                if (ck != R3_F2_NO_CHAMP_KEY) {
                    uint32_t cr = (uint32_t)(ck >> 56);
                    if (cr < min_c_rk) min_c_rk = cr;
                }
            }
            uint64_t picked_ck = R3_F2_NO_CHAMP_KEY;
            if (min_c_rk < 255u) {
                uint32_t start_b = (uint32_t)((walker_idx ^ cfg->batch_seq) & 7ULL);
                #pragma clang loop unroll(disable)
                for (uint32_t k = 0u; k < 8u; k++) {
                    uint32_t b = (start_b + k) & 7u;
                    uint64_t ck = rd_ch_arr[tidx * 8u + b];
                    if (ck != R3_F2_NO_CHAMP_KEY && (uint32_t)(ck >> 56) <= min_c_rk + 1u) {
                        picked_ck = ck;
                        break;
                    }
                }
            }

            uint32_t rd_c_rk = (picked_ck != R3_F2_NO_CHAMP_KEY) ? (uint32_t)(picked_ck >> 56) : 255u;
            uint64_t rd_c_idx = (picked_ck != R3_F2_NO_CHAMP_KEY) ? (picked_ck & 0xFFFFFFFFULL) : R3_F2_NO_CHAMP_KEY;

            const R3F2ShapeMeta* sm = &cb->shapes[tidx];
            uint32_t packed_dims = (sm->n & 0xFFu)
                                 | ((sm->m & 0xFFu) << 8)
                                 | ((sm->p & 0xFFu) << 16)
                                 | ((sm->best_seed_rank & 0xFFu) << 24);

            uint64_t ts  = sl->traj_seed;
            uint64_t re  = sl->restart_epoch;
            uint64_t bsl = sl->best_sig_lo;
            uint64_t bsh = sl->best_sig_hi;
            s_lds[wm_off + 16u] = (uint32_t)ts;  s_lds[wm_off + 17u] = (uint32_t)(ts >> 32);
            s_lds[wm_off + 18u] = (uint32_t)re;  s_lds[wm_off + 19u] = (uint32_t)(re >> 32);
            s_lds[wm_off + 20u] = (uint32_t)bsl; s_lds[wm_off + 21u] = (uint32_t)(bsl >> 32);
            s_lds[wm_off + 22u] = (uint32_t)bsh; s_lds[wm_off + 23u] = (uint32_t)(bsh >> 32);
            s_lds[wm_off + 24u] = sl->seed_idx;
            s_lds[wm_off + 25u] = sl->best_step_idx;
            s_lds[wm_off + 26u] = sl->ep_len;
            s_lds[wm_off + 27u] = sl->flips_done;
            s_lds[wm_off + 28u] = sl->plus_done;
            s_lds[wm_off + 29u] = sl->best_flips_at;
            s_lds[wm_off + 30u] = sl->best_plus_at;
            s_lds[wm_off + 31u] = sl->slot_ever_best;
            s_lds[wm_off + 32u] = sl->emitted_best_rk;
            s_lds[wm_off + 33u] = 0u;
            s_lds[wm_off + 35u] = 255u;
            s_lds[wm_off + 38u] = sl->best_stored_rk;
            s_lds[wm_off + 39u] = is_pinned;
            s_lds[wm_off + 40u] = rd_c_rk;
            s_lds[wm_off + 41u] = (uint32_t)rd_c_idx;
            s_lds[wm_off + 42u] = (uint32_t)(rd_c_idx >> 32);
            s_lds[wm_off + 49u] = prev_gb;
            s_lds[wm_off + 50u] = sm->record_rank;
            uint32_t small_a = (num_walkers <= 64ULL) ? 1u : 0u;
            uint32_t thin32 = (small_a != 0u || (((walker_idx >> 7) & 31ULL) == 0ULL)) ? 1u : 0u;
            s_lds[wm_off + 51u] = (small_a != 0u || (((walker_idx >> 7) & 7ULL) == (cfg->batch_seq & 7ULL))) ? 1u : 0u;
            s_lds[wm_off + 52u] = small_a | (wr_bank << 1) | (thin32 << 2);
            s_lds[wm_off + 53u] = tidx;
            s_lds[wm_off + 54u] = (uint32_t)walker_idx;
            s_lds[wm_off + 55u] = (uint32_t)(walker_idx >> 32);
            s_lds[wm_off + 56u] = 0u;
            s_lds[wm_off + 57u] = 0u;
            s_lds[wm_off + 58u] = 0u;
            s_lds[wm_off + 59u] = 0u;
            s_lds[wm_off + 60u] = packed_dims;
            s_lds[wm_off + 61u] = sl->tunnel_cool;
            s_lds[wm_off + 62u] = sl->tunneled_flag;
            s_lds[wm_off + 63u] = sl->best_pop;
        }
        warp_lds_fence();

        // Population-Beam Promotion: clone a strictly better read-only global champion
        // (or finish a deferred ep_step==0 beam-clone load, or clone a fresh equal-rank champion at ep_step==0).
        uint32_t rd_c_rk = s_lds[wm_off + 40u];
        uint32_t want_beam_clone = 0u;
        if (rd_c_rk < 255u) {
            uint32_t clone_gate = (((walker_idx ^ cfg->batch_seq) & 3ULL) != 0ULL) ? 1u : 0u;
            uint32_t deferred_clone = (ep_step == 0u && s_lds[wm_off + 24u] == 4u) ? 1u : 0u;
            if (deferred_clone != 0u || (clone_gate != 0u && (rd_c_rk < best_rank || (ep_step == 0u && rd_c_rk <= best_rank)))) {
                want_beam_clone = 1u;
            }
        }

        if (want_beam_clone != 0u) {
            uint64_t cidx = (uint64_t)s_lds[wm_off + 41u] | ((uint64_t)s_lds[wm_off + 42u] << 32);
            const R3F2WalkerSlot* csl = &slots[cidx];
            r = rd_c_rk;
            best_rank = rd_c_rk;
            ep_step = 0u;
            stagnation = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < 4u; ch++) {
                uint32_t idx = (ch << 5) + lane;
                s_lds[wbase + OFF_U + idx] = csl->best_U[idx];
                s_lds[wbase + OFF_V + idx] = csl->best_V[idx];
                s_lds[wbase + OFF_W + idx] = csl->best_W[idx];
            }
            if (lane == 0u) {
                s_lds[wm_off + 24u] = 4u; // seed_idx = 4 marks beam champion clone
                s_lds[wm_off + 25u] = 0u;
                s_lds[wm_off + 27u] = 0u;
                s_lds[wm_off + 28u] = 0u;
                s_lds[wm_off + 29u] = 0u;
                s_lds[wm_off + 30u] = 0u;
                s_lds[wm_off + 32u] = rd_c_rk;
                s_lds[wm_off + 61u] = 0u;
                s_lds[wm_off + 62u] = 0u;
            }
        } else if (ep_step == 0u) {
            uint32_t tidx = s_lds[wm_off + 53u];
            uint32_t force_sb = ((cfg->aux_flags & 0x10ULL) != 0ULL) ? 1u : 0u;
            uint32_t focus_now = (uint32_t)(cfg->aux_flags & 0xFULL);
            uint32_t sidx = (force_sb != 0u) ? 3u : (s_lds[wm_off + 24u] & 3u);
            const R3F2SeedScheme* sd = &cb->seeds[tidx * R3_F2_SEEDS_PER_SHAPE + sidx];
            r = sd->rank;
            best_rank = r;
            uint32_t is_b1_base = (cfg->batch_seq == 1ULL
                                   && force_sb == 0u
                                   && s_lds[wm_off + 39u] == 0u
                                   && ((focus_now == 0u) ? (walker_idx < R3_F2_NUM_SHAPES) : (walker_idx == 0ULL))) ? 1u : 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < 4u; ch++) {
                uint32_t idx = (ch << 5) + lane;
                uint32_t uu = sd->U[idx];
                uint32_t vv = sd->V[idx];
                uint32_t ww = sd->W[idx];
                s_lds[wbase + OFF_U + idx] = uu;
                s_lds[wbase + OFF_V + idx] = vv;
                s_lds[wbase + OFF_W + idx] = ww;
                if (is_b1_base != 0u) {
                    sl->best_U[idx] = (idx < r) ? uu : 0u;
                    sl->best_V[idx] = (idx < r) ? vv : 0u;
                    sl->best_W[idx] = (idx < r) ? ww : 0u;
                }
            }
            warp_lds_fence();
            if (lane == 0u) {
                s_lds[wm_off + 24u] = sidx;
                s_lds[wm_off + 32u] = r;
                s_lds[wm_off + 61u] = 0u;
                s_lds[wm_off + 62u] = 0u;
                if (is_b1_base != 0u) {
                    uint64_t b_slo = 0ULL, b_shi = 0ULL;
                    uint32_t b_pop = hash_lds_scheme(s_lds, wbase, r, b_slo, b_shi);
                    s_lds[wm_off + 20u] = (uint32_t)b_slo; s_lds[wm_off + 21u] = (uint32_t)(b_slo >> 32);
                    s_lds[wm_off + 22u] = (uint32_t)b_shi; s_lds[wm_off + 23u] = (uint32_t)(b_shi >> 32);
                    s_lds[wm_off + 25u] = 0u;
                    s_lds[wm_off + 33u] = 1u;
                    s_lds[wm_off + 34u] = sidx;
                    s_lds[wm_off + 35u] = r;
                    s_lds[wm_off + 36u] = walker_mode;
                    s_lds[wm_off + 37u] = 0u;
                    s_lds[wm_off + 38u] = r;
                    s_lds[wm_off + 43u] = s_lds[wm_off + 18u]; s_lds[wm_off + 44u] = s_lds[wm_off + 19u];
                    s_lds[wm_off + 45u] = (uint32_t)b_slo; s_lds[wm_off + 46u] = (uint32_t)(b_slo >> 32);
                    s_lds[wm_off + 47u] = (uint32_t)b_shi; s_lds[wm_off + 48u] = (uint32_t)(b_shi >> 32);
                    s_lds[wm_off + 58u] = 1u;
                    s_lds[wm_off + 63u] = b_pop;
                    uint32_t rec_rk = s_lds[wm_off + 50u];
                    uint32_t pgb = s_lds[wm_off + 49u];
                    if (r <= rec_rk || r < pgb) {
                        uint64_t hh = ((uint64_t)s_lds[wm_off + 56u] | ((uint64_t)s_lds[wm_off + 57u] << 32)) + 1ULL;
                        s_lds[wm_off + 56u] = (uint32_t)hh;
                        s_lds[wm_off + 57u] = (uint32_t)(hh >> 32);
                    }
                }
            }
        } else {
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < 4u; ch++) {
                uint32_t idx = (ch << 5) + lane;
                s_lds[wbase + OFF_U + idx] = sl->U[idx];
                s_lds[wbase + OFF_V + idx] = sl->V[idx];
                s_lds[wbase + OFF_W + idx] = sl->W[idx];
            }
        }
        warp_lds_fence();

        uint32_t inner_n = cfg->inner_iters;
        #pragma clang loop unroll(disable)
        for (uint32_t it = 0u; it < inner_n; it++) {
            if (r == 0u || r > R3_F2_MAX_RANK) {
                w_err = R3_ERR_RANK_BOUNDS;
                break;
            }

            if (lane == 0u) {
                s_lds[wm_off + 12u] = 0xFFFFFFFFu;
                s_lds[wm_off + 13u] = 0xFFFFFFFFu;
                s_lds[wm_off + 14u] = 0xFFFFFFFFu;
            }
            warp_lds_fence();

            uint32_t max_slack = 2u + (((walker_mode >> 1) & 1u) | (((walker_mode >> 2) & 1u) << 1)); // {2, 3, 4, 5} -> up to best_rank + 5!
            uint32_t p_plus = 128u << (((walker_mode >> 3) & 3u) << 1); // {128, 512, 2048, 8192}
            uint32_t slack_lim = best_rank + max_slack;
            if (slack_lim > (R3_F2_MAX_RANK - 1u)) slack_lim = R3_F2_MAX_RANK - 1u;

            if (stagnation >= 64u && ((ep_step + 1u) & 511u) == 0u) {
                // ---- Path A: Periodic Exact GL(n,F_2) Shear / Square Cyclic-Transpose ----
                uint64_t d = sm64_next(rng);
                uint32_t pdims = s_lds[wm_off + 60u];
                warp_apply_symmetry(
                    s_lds, wbase, r,
                    pdims & 0xFFu, (pdims >> 8) & 0xFFu, (pdims >> 16) & 0xFFu,
                    d, lane
                );
            } else if (r >= slack_lim && stagnation >= (p_plus << 1)) {
                // ---- Path B: Pullback to Cross-Walker Beam / Best Snapshot after Stalled Tunnel ----
                uint32_t cur_rd_rk = s_lds[wm_off + 40u];
                uint32_t cur_bst_rk = s_lds[wm_off + 38u];
                if (cur_rd_rk < 255u && cur_rd_rk <= best_rank) {
                    uint64_t cidx = (uint64_t)s_lds[wm_off + 41u] | ((uint64_t)s_lds[wm_off + 42u] << 32);
                    const R3F2WalkerSlot* csl = &slots[cidx];
                    r = cur_rd_rk;
                    best_rank = cur_rd_rk;
                    #pragma clang loop unroll(disable)
                    for (uint32_t ch = 0u; ch < 4u; ch++) {
                        uint32_t idx = (ch << 5) + lane;
                        s_lds[wbase + OFF_U + idx] = csl->best_U[idx];
                        s_lds[wbase + OFF_V + idx] = csl->best_V[idx];
                        s_lds[wbase + OFF_W + idx] = csl->best_W[idx];
                    }
                } else if (cur_bst_rk > 0u && cur_bst_rk <= best_rank) {
                    uint64_t widx_p = (uint64_t)s_lds[wm_off + 54u] | ((uint64_t)s_lds[wm_off + 55u] << 32);
                    const R3F2WalkerSlot* sl_p = &slots[widx_p];
                    r = cur_bst_rk;
                    best_rank = cur_bst_rk;
                    #pragma clang loop unroll(disable)
                    for (uint32_t ch = 0u; ch < 4u; ch++) {
                        uint32_t idx = (ch << 5) + lane;
                        s_lds[wbase + OFF_U + idx] = sl_p->best_U[idx];
                        s_lds[wbase + OFF_V + idx] = sl_p->best_V[idx];
                        s_lds[wbase + OFF_W + idx] = sl_p->best_W[idx];
                    }
                } else if (cur_rd_rk < 255u) {
                    uint64_t cidx = (uint64_t)s_lds[wm_off + 41u] | ((uint64_t)s_lds[wm_off + 42u] << 32);
                    const R3F2WalkerSlot* csl = &slots[cidx];
                    r = cur_rd_rk;
                    if (cur_rd_rk < best_rank) best_rank = cur_rd_rk;
                    #pragma clang loop unroll(disable)
                    for (uint32_t ch = 0u; ch < 4u; ch++) {
                        uint32_t idx = (ch << 5) + lane;
                        s_lds[wbase + OFF_U + idx] = csl->best_U[idx];
                        s_lds[wbase + OFF_V + idx] = csl->best_V[idx];
                        s_lds[wbase + OFF_W + idx] = csl->best_W[idx];
                    }
                } else {
                    uint32_t tidx_p = s_lds[wm_off + 53u];
                    uint32_t sidx_p = ((cfg->aux_flags & 0x10ULL) != 0ULL) ? 3u : (s_lds[wm_off + 24u] & 3u);
                    const R3F2SeedScheme* sd_p = &cb->seeds[tidx_p * R3_F2_SEEDS_PER_SHAPE + sidx_p];
                    r = sd_p->rank;
                    if (r < best_rank) best_rank = r;
                    #pragma clang loop unroll(disable)
                    for (uint32_t ch = 0u; ch < 4u; ch++) {
                        uint32_t idx = (ch << 5) + lane;
                        s_lds[wbase + OFF_U + idx] = sd_p->U[idx];
                        s_lds[wbase + OFF_V + idx] = sd_p->V[idx];
                        s_lds[wbase + OFF_W + idx] = sd_p->W[idx];
                    }
                }
                if (lane == 0u) {
                    s_lds[wm_off + 61u] = 0u;
                    s_lds[wm_off + 62u] = 0u;
                }
                warp_lds_fence();
                stagnation = 0u;
            } else if (stagnation >= p_plus && r >= 2u && r < slack_lim) {
                // ---- Path C: Round-4 Deeper +2/+3/+4 Chained `plus` + `split` + Symmetry Kicks ----
                uint64_t dk = sm64_next(rng);
                uint32_t j_sel = (uint32_t)(dk & 3ULL);
                uint32_t n_jumps = 1u;
                if (r <= best_rank + 1u) {
                    if (max_slack == 5u) {
                        n_jumps = 3u + (j_sel & 1u); // +3 or +4 deep barrier tunneling!
                    } else if (max_slack == 4u) {
                        n_jumps = 2u + (j_sel & 1u); // +2 or +3 barrier tunneling!
                    } else if (max_slack == 3u) {
                        n_jumps = 2u;                // +2 barrier tunneling!
                    } else {
                        n_jumps = 1u + (j_sel & 1u); // +1 or +2 agile tunneling!
                    }
                } else {
                    n_jumps = 1u + (j_sel & 1u);
                }

                // Pre-kick exact GL(n)xGL(m)xGL(p) shear / square cyclic-transpose
                uint32_t pre_sym = (n_jumps >= 3u) ? ((((dk >> 2) & 1ULL) == 0ULL) ? 1u : 0u)
                                                   : ((((dk >> 2) & 3ULL) == 0ULL) ? 1u : 0u);
                if (pre_sym != 0u) {
                    uint64_t ds = sm64_next(rng);
                    uint32_t pdims = s_lds[wm_off + 60u];
                    warp_apply_symmetry(
                        s_lds, wbase, r,
                        pdims & 0xFFu, (pdims >> 8) & 0xFFu, (pdims >> 16) & 0xFFu,
                        ds, lane
                    );
                }

                uint32_t done_jp = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t jp = 0u; jp < n_jumps; jp++) {
                    if (r < 2u || r >= slack_lim || r >= R3_F2_MAX_RANK) break;
                    uint64_t d = sm64_next(rng);
                    warp_apply_tunnel_jump(s_lds, wbase, r, d, walker_mode, lane);
                    done_jp += 1u;
                }

                // Post-kick exact symmetry conjugation on 25% of deep +3/+4 chains
                if (done_jp >= 3u && ((dk >> 4) & 3ULL) == 0ULL) {
                    uint64_t ds2 = sm64_next(rng);
                    uint32_t pdims2 = s_lds[wm_off + 60u];
                    warp_apply_symmetry(
                        s_lds, wbase, r,
                        pdims2 & 0xFFu, (pdims2 >> 8) & 0xFFu, (pdims2 >> 16) & 0xFFu,
                        ds2, lane
                    );
                }

                if (lane == 0u) {
                    s_lds[wm_off + 28u] += done_jp;
                    uint32_t base_cool = ((walker_mode & 3u) << 3); // {0, 8, 16, 24}
                    uint32_t extra_cool = (done_jp > 1u) ? ((done_jp - 1u) << 3) : 0u;
                    s_lds[wm_off + 61u] = base_cool + extra_cool;
                    s_lds[wm_off + 62u] = 1u; // Mark tunneled for sideways basin capture
                }
                warp_lds_fence();
                stagnation = 0u;
            } else {
                // ---- Path D: Wave32 8-Probe Weight-Capped Flip + Cooldown-Gated 1-Step Lookahead + Merge ----
                uint64_t d = sm64_next(rng);
                uint32_t i = mod_u10((uint32_t)d, r);
                uint32_t stride = (r > 1u) ? (1u + mod_u10((uint32_t)(d >> 40), r - 1u)) : 1u;
                uint32_t wc_sel = ((walker_mode >> 5) & 1u) | ((walker_mode & 1u) << 1);
                uint32_t w_cap = (wc_sel == 0u) ? 2u : ((wc_sel == 1u) ? 3u : 32u);
                uint32_t chunks = (r + 31u) >> 5;
                uint32_t cnt_u = 0u, cnt_v = 0u, cnt_w = 0u;
                uint32_t direct_red = 0u;

                #pragma clang loop unroll(disable)
                for (uint32_t attempt = 0u; attempt < 8u; attempt++) {
                    if (attempt > 0u) {
                        i += stride;
                        if (i >= r) i -= r;
                    }
                    uint32_t ui = s_lds[wbase + OFF_U + i];
                    uint32_t vi = s_lds[wbase + OFF_V + i];
                    uint32_t wi = s_lds[wbase + OFF_W + i];
                    uint32_t pui = (uint32_t)__builtin_popcount(ui);
                    uint32_t pvi = (uint32_t)__builtin_popcount(vi);
                    uint32_t pwi = (uint32_t)__builtin_popcount(wi);
                    cnt_u = 0u; cnt_v = 0u; cnt_w = 0u;
                    if (lane < 12u) s_lds[wm_off + lane] = 0u;
                    warp_lds_fence();

                    direct_red = 0u;
                    #pragma clang loop unroll(disable)
                    for (uint32_t ch = 0u; ch < chunks; ch++) {
                        uint32_t j = (ch << 5) + lane;
                        bool eu = false, ev = false, ew = false, dhit = false;
                        if (j < r && j != i) {
                            uint32_t uj = s_lds[wbase + OFF_U + j];
                            uint32_t vj = s_lds[wbase + OFF_V + j];
                            uint32_t wj = s_lds[wbase + OFF_W + j];
                            eu = (uj == ui);
                            ev = (vj == vi);
                            ew = (wj == wi);
                            dhit = (eu && ev) || (eu && ew) || (ev && ew);
                            if (!dhit && w_cap < 32u) {
                                if (eu) {
                                    uint32_t pvj = (uint32_t)__builtin_popcount(vj);
                                    uint32_t pwj = (uint32_t)__builtin_popcount(wj);
                                    uint32_t lb = (pvi > pvj) ? pvi : pvj;
                                    if (w_cap > lb) lb = w_cap;
                                    uint32_t lc = (pwi > pwj) ? pwi : pwj;
                                    if (w_cap > lc) lc = w_cap;
                                    if ((uint32_t)__builtin_popcount(vi ^ vj) > lb || (uint32_t)__builtin_popcount(wi ^ wj) > lc) eu = false;
                                }
                                if (ev) {
                                    uint32_t puj = (uint32_t)__builtin_popcount(uj);
                                    uint32_t pwj = (uint32_t)__builtin_popcount(wj);
                                    uint32_t la = (pui > puj) ? pui : puj;
                                    if (w_cap > la) la = w_cap;
                                    uint32_t lc = (pwi > pwj) ? pwi : pwj;
                                    if (w_cap > lc) lc = w_cap;
                                    if ((uint32_t)__builtin_popcount(ui ^ uj) > la || (uint32_t)__builtin_popcount(wi ^ wj) > lc) ev = false;
                                }
                                if (ew) {
                                    uint32_t puj = (uint32_t)__builtin_popcount(uj);
                                    uint32_t pvj = (uint32_t)__builtin_popcount(vj);
                                    uint32_t la = (pui > puj) ? pui : puj;
                                    if (w_cap > la) la = w_cap;
                                    uint32_t lb = (pvi > pvj) ? pvi : pvj;
                                    if (w_cap > lb) lb = w_cap;
                                    if ((uint32_t)__builtin_popcount(ui ^ uj) > la || (uint32_t)__builtin_popcount(vi ^ vj) > lb) ew = false;
                                }
                            }
                        }
                        if (__builtin_amdgcn_ballot_w32(dhit) != 0u) {
                            direct_red = 1u;
                            break;
                        }
                        uint32_t bu = __builtin_amdgcn_ballot_w32(eu);
                        uint32_t bv = __builtin_amdgcn_ballot_w32(ev);
                        uint32_t bw = __builtin_amdgcn_ballot_w32(ew);
                        if (lane == 0u) {
                            s_lds[wm_off + 0u + ch] = bu;
                            s_lds[wm_off + 4u + ch] = bv;
                            s_lds[wm_off + 8u + ch] = bw;
                        }
                        cnt_u += (uint32_t)__builtin_popcount(bu);
                        cnt_v += (uint32_t)__builtin_popcount(bv);
                        cnt_w += (uint32_t)__builtin_popcount(bw);
                    }
                    warp_lds_fence();
                    if (direct_red != 0u || (cnt_u + cnt_v + cnt_w) > 0u) break;
                }

                if (direct_red != 0u) {
                    if (lane == 0u) {
                        s_lds[wm_off + 12u] = i;
                        s_lds[wm_off + 27u] += 1u;
                    }
                    warp_lds_fence();
                    warp_drain_reduce_queue(s_lds, wbase, r, lane);
                } else if ((cnt_u + cnt_v + cnt_w) > 0u) {
                    uint32_t c_ax = 0u, c_j = 0u, c_dir = 0u, found = 0u;
                    uint32_t cool_now = s_lds[wm_off + 61u];
                    if (cool_now == 0u || r <= best_rank) {
                        uint32_t checked = 0u;
                        #pragma clang loop unroll(disable)
                        for (uint32_t ax = 0u; ax < 3u && found == 0u && checked < 8u; ax++) {
                            uint32_t a_off = wbase + (ax << 7);
                            uint32_t b_off = wbase + ((ax == 0u) ? OFF_V : OFF_U);
                            uint32_t c_off = wbase + ((ax == 2u) ? OFF_V : OFF_W);
                            uint32_t ai = s_lds[a_off + i];
                            uint32_t bi = s_lds[b_off + i];
                            uint32_t ci = s_lds[c_off + i];

                            #pragma clang loop unroll(disable)
                            for (uint32_t ch = 0u; ch < chunks && found == 0u && checked < 8u; ch++) {
                                uint32_t mask = s_lds[wm_off + (ax << 2) + ch];
                                #pragma clang loop unroll(disable)
                                while (mask != 0u && checked < 8u) {
                                    uint32_t j = (ch << 5) + (uint32_t)__builtin_ctz(mask);
                                    mask &= (mask - 1u);
                                    uint32_t bj = s_lds[b_off + j];
                                    uint32_t cj = s_lds[c_off + j];
                                    uint32_t bn = bi ^ bj;
                                    uint32_t cn = ci ^ cj;
                                    uint32_t res = 0u;
                                    if (bn == 0u || cn == 0u) {
                                        res = 1u;
                                    } else {
                                        #pragma clang loop unroll(disable)
                                        for (uint32_t ck = 0u; ck < chunks; ck++) {
                                            uint32_t k = (ck << 5) + lane;
                                            bool h0 = false, h1 = false;
                                            if (k < r && k != i && k != j) {
                                                uint32_t ak = s_lds[a_off + k];
                                                uint32_t bk = s_lds[b_off + k];
                                                uint32_t ckv = s_lds[c_off + k];
                                                h0 = (ak == ai && (bk == bn || ckv == cn))
                                                  || (bk == bn && ckv == ci)
                                                  || (bk == bj && ckv == cn);
                                                h1 = (bk == bn && ckv == cj)
                                                  || (bk == bi && ckv == cn);
                                            }
                                            if (__builtin_amdgcn_ballot_w32(h0) != 0u) { res = 1u; break; }
                                            if (__builtin_amdgcn_ballot_w32(h1) != 0u) res = 2u;
                                        }
                                    }
                                    checked += 1u;
                                    if (res != 0u) {
                                        c_ax = ax; c_j = j; c_dir = (res == 1u) ? 0u : 1u; found = 1u;
                                        break;
                                    }
                                }
                            }
                        }
                    }

                    if (found == 0u) {
                        uint32_t pick = mod_u10((uint32_t)(d >> 20), cnt_u + cnt_v + cnt_w);
                        if (pick < cnt_u) {
                            c_ax = 0u; c_j = select_from_4words_lds(s_lds, wm_off + 0u, pick);
                        } else if (pick < cnt_u + cnt_v) {
                            c_ax = 1u; c_j = select_from_4words_lds(s_lds, wm_off + 4u, pick - cnt_u);
                        } else {
                            c_ax = 2u; c_j = select_from_4words_lds(s_lds, wm_off + 8u, pick - cnt_u - cnt_v);
                        }
                        c_dir = (uint32_t)((d >> 36) & 1ULL);
                    }

                    if (lane == 0u) {
                        uint32_t b_off = wbase + ((c_ax == 0u) ? OFF_V : OFF_U);
                        uint32_t c_off = wbase + ((c_ax == 2u) ? OFF_V : OFF_W);
                        if (c_dir == 0u) {
                            s_lds[b_off + i] ^= s_lds[b_off + c_j];
                            s_lds[c_off + c_j] ^= s_lds[c_off + i];
                        } else {
                            s_lds[b_off + c_j] ^= s_lds[b_off + i];
                            s_lds[c_off + i] ^= s_lds[c_off + c_j];
                        }
                        s_lds[wm_off + 12u] = i;
                        s_lds[wm_off + 13u] = c_j;
                        s_lds[wm_off + 27u] += 1u;
                        if (cool_now > 0u) s_lds[wm_off + 61u] = cool_now - 1u;
                    }
                    warp_lds_fence();
                    warp_drain_reduce_queue(s_lds, wbase, r, lane);
                } else {
                    // Degree-0 / ultra-sparse vertex: fast-forward stagnation to trigger plus/split!
                    stagnation += 7u;
                }
            }

            ep_step += 1u;
            w_evals += 1ULL;

            if (r < best_rank) {
                best_rank = r;
                stagnation = 0u;

                uint32_t is_pinned = s_lds[wm_off + 39u];
                uint32_t cur_stored = s_lds[wm_off + 38u];
                uint32_t should_save_best = (is_pinned == 0u && (cur_stored == 0u || r < cur_stored)) ? 1u : 0u;

                if (lane == 0u) {
                    uint64_t sig_lo = 0ULL, sig_hi = 0ULL;
                    uint32_t pop = hash_lds_scheme(s_lds, wbase, r, sig_lo, sig_hi);

                    s_lds[wm_off + 61u] = 0u;
                    s_lds[wm_off + 62u] = 0u;
                    s_lds[wm_off + 25u] = ep_step;
                    s_lds[wm_off + 29u] = s_lds[wm_off + 27u];
                    s_lds[wm_off + 30u] = s_lds[wm_off + 28u];
                    s_lds[wm_off + 20u] = (uint32_t)sig_lo; s_lds[wm_off + 21u] = (uint32_t)(sig_lo >> 32);
                    s_lds[wm_off + 22u] = (uint32_t)sig_hi; s_lds[wm_off + 23u] = (uint32_t)(sig_hi >> 32);
                    if (r < s_lds[wm_off + 31u]) s_lds[wm_off + 31u] = r;

                    uint32_t rec_rk = s_lds[wm_off + 50u];
                    uint32_t pgb = s_lds[wm_off + 49u];
                    uint32_t thin_ok = s_lds[wm_off + 51u];
                    uint32_t best_seed_rk = (s_lds[wm_off + 60u] >> 24) & 0xFFu;
                    if (r <= rec_rk || r < pgb) {
                        uint64_t hh = ((uint64_t)s_lds[wm_off + 56u] | ((uint64_t)s_lds[wm_off + 57u] << 32)) + 1ULL;
                        s_lds[wm_off + 56u] = (uint32_t)hh;
                        s_lds[wm_off + 57u] = (uint32_t)(hh >> 32);
                    }

                    uint32_t should_emit = 0u;
                    uint32_t f52 = s_lds[wm_off + 52u];
                    uint32_t small_a = f52 & 1u;
                    uint32_t thin32 = (f52 >> 2) & 1u;
                    if (r < s_lds[wm_off + 32u] && is_pinned == 0u) {
                        if (r < rec_rk) {
                            should_emit = 1u; // WORLD RECORD BEATEN: 100% emit!
                        } else if (r == rec_rk) {
                            if (pgb > rec_rk) {
                                // First arrival at WR: 100% if below seed (<3,3,4> 30->29), else 1/32 thin (<3,3,3> 27->23)
                                if (r < best_seed_rk || thin32 != 0u) should_emit = 1u;
                            } else if ((sig_lo & 1023ULL) == 0ULL || small_a != 0u) {
                                should_emit = 1u;
                            }
                        } else if (r < pgb) {
                            if (r < best_seed_rk) {
                                should_emit = 1u; // Genuine global drop strictly below best seed: 100% emit!
                            } else if (r == best_seed_rk) {
                                if (thin32 != 0u) should_emit = 1u; // First arrival at best_seed_rk: 1/32 thin!
                            } else if (thin_ok != 0u) {
                                should_emit = 1u; // Schoolbook calibration descent (> best_seed_rk): 1/8 thin!
                            }
                        }
                    }

                    if (should_emit != 0u) {
                        s_lds[wm_off + 32u] = r;
                        if (r < s_lds[wm_off + 35u]) {
                            s_lds[wm_off + 33u] = 1u;
                            s_lds[wm_off + 34u] = s_lds[wm_off + 24u];
                            s_lds[wm_off + 35u] = r;
                            s_lds[wm_off + 36u] = walker_mode;
                            s_lds[wm_off + 37u] = ep_step;
                            s_lds[wm_off + 43u] = s_lds[wm_off + 18u]; s_lds[wm_off + 44u] = s_lds[wm_off + 19u];
                            s_lds[wm_off + 45u] = s_lds[wm_off + 20u]; s_lds[wm_off + 46u] = s_lds[wm_off + 21u];
                            s_lds[wm_off + 47u] = s_lds[wm_off + 22u]; s_lds[wm_off + 48u] = s_lds[wm_off + 23u];
                            should_save_best = 1u;
                        }
                    }
                    s_lds[wm_off + 59u] = should_save_best;
                    if (should_save_best != 0u) {
                        s_lds[wm_off + 38u] = r;
                        s_lds[wm_off + 58u] = 1u;
                        s_lds[wm_off + 63u] = pop;
                    }
                }
                warp_lds_fence();

                if (s_lds[wm_off + 59u] != 0u && is_pinned == 0u) {
                    uint64_t widx_s = (uint64_t)s_lds[wm_off + 54u] | ((uint64_t)s_lds[wm_off + 55u] << 32);
                    R3F2WalkerSlot* sl_s = &slots[widx_s];
                    #pragma clang loop unroll(disable)
                    for (uint32_t ch = 0u; ch < 4u; ch++) {
                        uint32_t idx = (ch << 5) + lane;
                        sl_s->best_U[idx] = (idx < r) ? s_lds[wbase + OFF_U + idx] : 0u;
                        sl_s->best_V[idx] = (idx < r) ? s_lds[wbase + OFF_V + idx] : 0u;
                        sl_s->best_W[idx] = (idx < r) ? s_lds[wbase + OFF_W + idx] : 0u;
                    }
                }
            } else if (r == best_rank && s_lds[wm_off + 62u] != 0u) {
                // Sideways Return After +1/+2 Tunneling: capture fresh basin ONLY when
                // no stored scheme exists yet OR strictly sparser than existing stored scheme!
                stagnation = 0u;
                uint32_t is_pinned = s_lds[wm_off + 39u];
                uint32_t save_sideways = 0u;
                if (lane == 0u) {
                    s_lds[wm_off + 61u] = 0u;
                    s_lds[wm_off + 62u] = 0u;
                    uint32_t cur_stored = s_lds[wm_off + 38u];
                    if (is_pinned == 0u && s_lds[wm_off + 33u] == 0u && (cur_stored == 0u || r <= cur_stored)) {
                        uint64_t sig_lo = 0ULL, sig_hi = 0ULL;
                        uint32_t pop = hash_lds_scheme(s_lds, wbase, r, sig_lo, sig_hi);
                        if (cur_stored == 0u || r < cur_stored || pop < s_lds[wm_off + 63u]) {
                            s_lds[wm_off + 20u] = (uint32_t)sig_lo; s_lds[wm_off + 21u] = (uint32_t)(sig_lo >> 32);
                            s_lds[wm_off + 22u] = (uint32_t)sig_hi; s_lds[wm_off + 23u] = (uint32_t)(sig_hi >> 32);
                            s_lds[wm_off + 38u] = r;
                            if (s_lds[wm_off + 58u] == 0u) s_lds[wm_off + 58u] = 2u; // 2 = sideways basin escape
                            s_lds[wm_off + 63u] = pop;
                            save_sideways = 1u;
                        }
                    }
                    s_lds[wm_off + 59u] = save_sideways;
                }
                warp_lds_fence();
                if (s_lds[wm_off + 59u] != 0u && is_pinned == 0u) {
                    uint64_t widx_s = (uint64_t)s_lds[wm_off + 54u] | ((uint64_t)s_lds[wm_off + 55u] << 32);
                    R3F2WalkerSlot* sl_s = &slots[widx_s];
                    #pragma clang loop unroll(disable)
                    for (uint32_t ch = 0u; ch < 4u; ch++) {
                        uint32_t idx = (ch << 5) + lane;
                        sl_s->best_U[idx] = (idx < r) ? s_lds[wbase + OFF_U + idx] : 0u;
                        sl_s->best_V[idx] = (idx < r) ? s_lds[wbase + OFF_V + idx] : 0u;
                        sl_s->best_W[idx] = (idx < r) ? s_lds[wbase + OFF_W + idx] : 0u;
                    }
                }
            } else {
                stagnation += 1u;
            }

            // Bounded episode restart (re-clones read-only global champion 75% of the time!)
            if (ep_step >= s_lds[wm_off + 26u]) {
                uint64_t next_ep = ((uint64_t)s_lds[wm_off + 18u] | ((uint64_t)s_lds[wm_off + 19u] << 32)) + 1ULL;
                uint64_t widx = (uint64_t)s_lds[wm_off + 54u] | ((uint64_t)s_lds[wm_off + 55u] << 32);
                uint32_t tidx = s_lds[wm_off + 53u];
                uint64_t next_ts = sm64_mix(
                    cfg->seed_u64
                    ^ sm64_mix(next_ep ^ ((uint64_t)tidx << 56))
                    ^ sm64_mix(widx ^ 0x5233463252455354ULL)
                );
                rng = next_ts;
                walker_mode = (uint32_t)((next_ts >> 40) & 0xFFULL);
                uint32_t next_ep_len = 1024u << (((walker_mode >> 6) & 3u) << 1);
                uint32_t use_champ = (s_lds[wm_off + 40u] < 255u && (((widx ^ next_ep) & 3ULL) != 0ULL)) ? 1u : 0u;

                if (use_champ != 0u) {
                    uint32_t crk = s_lds[wm_off + 40u];
                    uint64_t cidx = (uint64_t)s_lds[wm_off + 41u] | ((uint64_t)s_lds[wm_off + 42u] << 32);
                    const R3F2WalkerSlot* csl = &slots[cidx];
                    r = crk;
                    best_rank = crk;
                    ep_step = 0u;
                    stagnation = 0u;
                    if (lane == 0u) {
                        s_lds[wm_off + 16u] = (uint32_t)next_ts; s_lds[wm_off + 17u] = (uint32_t)(next_ts >> 32);
                        s_lds[wm_off + 18u] = (uint32_t)next_ep; s_lds[wm_off + 19u] = (uint32_t)(next_ep >> 32);
                        s_lds[wm_off + 24u] = 4u;
                        s_lds[wm_off + 25u] = 0u;
                        s_lds[wm_off + 26u] = next_ep_len;
                        s_lds[wm_off + 27u] = 0u;
                        s_lds[wm_off + 28u] = 0u;
                        s_lds[wm_off + 29u] = 0u;
                        s_lds[wm_off + 30u] = 0u;
                        s_lds[wm_off + 32u] = crk;
                        s_lds[wm_off + 61u] = 0u;
                        s_lds[wm_off + 62u] = 0u;
                    }
                    warp_lds_fence();
                    if (it + 1u < inner_n) {
                        #pragma clang loop unroll(disable)
                        for (uint32_t ch = 0u; ch < 4u; ch++) {
                            uint32_t idx = (ch << 5) + lane;
                            s_lds[wbase + OFF_U + idx] = csl->best_U[idx];
                            s_lds[wbase + OFF_V + idx] = csl->best_V[idx];
                            s_lds[wbase + OFF_W + idx] = csl->best_W[idx];
                        }
                        warp_lds_fence();
                    }
                } else {
                    uint32_t next_sidx = choose_seed_for_epoch(widx, next_ep, cfg->aux_flags);
                    const R3F2SeedScheme* nsd = &cb->seeds[tidx * R3_F2_SEEDS_PER_SHAPE + next_sidx];
                    r = nsd->rank;
                    best_rank = r;
                    ep_step = 0u;
                    stagnation = 0u;
                    if (lane == 0u) {
                        s_lds[wm_off + 16u] = (uint32_t)next_ts;      s_lds[wm_off + 17u] = (uint32_t)(next_ts >> 32);
                        s_lds[wm_off + 18u] = (uint32_t)next_ep;      s_lds[wm_off + 19u] = (uint32_t)(next_ep >> 32);
                        s_lds[wm_off + 20u] = (uint32_t)nsd->sig_lo;  s_lds[wm_off + 21u] = (uint32_t)(nsd->sig_lo >> 32);
                        s_lds[wm_off + 22u] = (uint32_t)nsd->sig_hi;  s_lds[wm_off + 23u] = (uint32_t)(nsd->sig_hi >> 32);
                        s_lds[wm_off + 24u] = next_sidx;
                        s_lds[wm_off + 25u] = 0u;
                        s_lds[wm_off + 26u] = next_ep_len;
                        s_lds[wm_off + 27u] = 0u;
                        s_lds[wm_off + 28u] = 0u;
                        s_lds[wm_off + 29u] = 0u;
                        s_lds[wm_off + 30u] = 0u;
                        s_lds[wm_off + 32u] = r;
                        s_lds[wm_off + 61u] = 0u;
                        s_lds[wm_off + 62u] = 0u;
                    }
                    warp_lds_fence();
                    if (it + 1u < inner_n) {
                        #pragma clang loop unroll(disable)
                        for (uint32_t ch = 0u; ch < 4u; ch++) {
                            uint32_t idx = (ch << 5) + lane;
                            s_lds[wbase + OFF_U + idx] = nsd->U[idx];
                            s_lds[wbase + OFF_V + idx] = nsd->V[idx];
                            s_lds[wbase + OFF_W + idx] = nsd->W[idx];
                        }
                        warp_lds_fence();
                    }
                }
            }
        }

        // Persist updated active (U, V, W) to arena ONLY if episode is mid-flight (ep_step > 0)
        uint64_t widx_out = (uint64_t)s_lds[wm_off + 54u] | ((uint64_t)s_lds[wm_off + 55u] << 32);
        R3F2WalkerSlot* sl_out = &slots[widx_out];
        if (ep_step > 0u) {
            #pragma clang loop unroll(disable)
            for (uint32_t ch = 0u; ch < 4u; ch++) {
                uint32_t idx = (ch << 5) + lane;
                sl_out->U[idx] = s_lds[wbase + OFF_U + idx];
                sl_out->V[idx] = s_lds[wbase + OFF_V + idx];
                sl_out->W[idx] = s_lds[wbase + OFF_W + idx];
            }
        }

        if (lane == 0u) {
            uint32_t tidx = s_lds[wm_off + 53u];
            uint64_t bsl = (uint64_t)s_lds[wm_off + 20u] | ((uint64_t)s_lds[wm_off + 21u] << 32);
            uint64_t bsh = (uint64_t)s_lds[wm_off + 22u] | ((uint64_t)s_lds[wm_off + 23u] << 32);
            w_hits = (uint64_t)s_lds[wm_off + 56u] | ((uint64_t)s_lds[wm_off + 57u] << 32);

            sl_out->traj_seed       = (uint64_t)s_lds[wm_off + 16u] | ((uint64_t)s_lds[wm_off + 17u] << 32);
            sl_out->rng_state       = rng;
            sl_out->restart_epoch   = (uint64_t)s_lds[wm_off + 18u] | ((uint64_t)s_lds[wm_off + 19u] << 32);
            sl_out->best_sig_lo     = bsl;
            sl_out->best_sig_hi     = bsh;
            sl_out->seed_idx        = s_lds[wm_off + 24u];
            sl_out->cur_rank        = r;
            sl_out->best_rank       = best_rank;
            sl_out->best_step_idx   = s_lds[wm_off + 25u];
            sl_out->ep_step         = ep_step;
            sl_out->ep_len          = s_lds[wm_off + 26u];
            sl_out->stagnation      = stagnation;
            sl_out->walker_mode     = walker_mode;
            sl_out->flips_done      = s_lds[wm_off + 27u];
            sl_out->plus_done       = s_lds[wm_off + 28u];
            sl_out->best_flips_at   = s_lds[wm_off + 29u];
            sl_out->best_plus_at    = s_lds[wm_off + 30u];
            sl_out->slot_ever_best  = s_lds[wm_off + 31u];
            sl_out->emitted_best_rk = s_lds[wm_off + 32u];
            sl_out->best_stored_rk  = s_lds[wm_off + 38u];
            sl_out->tunnel_cool     = s_lds[wm_off + 61u];
            sl_out->tunneled_flag   = s_lds[wm_off + 62u];
            sl_out->best_pop        = s_lds[wm_off + 63u];

            uint32_t wr_bank_out = (s_lds[wm_off + 52u] >> 1) & 1u;
            uint32_t* wr_best_arr = (wr_bank_out == 0u) ? ghdr->best_even  : ghdr->best_odd;
            uint64_t* wr_ch_arr   = (wr_bank_out == 0u) ? ghdr->champ_even : ghdr->champ_odd;

            // Promote stored best into THIS walker's bucket (widx_out>>4)&7:
            //   wrote_mode == 1 (strict drop): all 8 buckets (0..3 sparsity-ordered, 4..7 tie-hash diverse)
            //   wrote_mode == 2 (sideways tunnel return): only seed escapes (seed_idx != 4) or buckets 6..7
            //     so a single lucky beam clone NEVER monoculture-overwrites independent lineages in buckets 0..5!
            uint32_t stored_rk = s_lds[wm_off + 38u];
            uint32_t wrote_mode = s_lds[wm_off + 58u];
            uint32_t my_b_out = (uint32_t)((widx_out >> 4) & 7ULL);
            if (stored_rk > 0u && stored_rk <= R3_F2_MAX_RANK
                && (wrote_mode == 1u || (wrote_mode == 2u && (s_lds[wm_off + 24u] != 4u || my_b_out >= 6u)))) {
                uint32_t tie_h = (uint32_t)(sm64_mix(widx_out ^ (cfg->batch_seq * 0x9E3779B97F4A7C15ULL) ^ bsl) & 0xFFFFFFULL);
                uint32_t b_pop = s_lds[wm_off + 63u] & 0xFFFu;
                uint32_t score24 = ((my_b_out & 4u) == 0u) ? ((b_pop << 12) | (tie_h & 0xFFFu)) : tie_h;
                uint64_t new_ckey = (((uint64_t)stored_rk) << 56) | (((uint64_t)score24) << 32) | (widx_out & 0xFFFFFFFFULL);
                __atomic_fetch_min(&wr_ch_arr[tidx * 8u + my_b_out], new_ckey, __ATOMIC_RELAXED);
            }

            uint32_t emit_flag = s_lds[wm_off + 33u];
            uint32_t emit_best_rk = s_lds[wm_off + 35u];
            uint32_t rec_rk = s_lds[wm_off + 50u];
            const R3F2ShapeMeta* sm = &cb->shapes[tidx];

            if (emit_flag != 0u) {
                __atomic_fetch_min(&wr_best_arr[tidx], emit_best_rk, __ATOMIC_RELAXED);
            }

            // Emit exact self-contained full (U, V, W) witness as `n_chunks` R2CandidateRecords!
            if (emit_flag != 0u && w_err == 0ULL && out_records != nullptr && cfg->max_out_records > 0u
                && stored_rk == emit_best_rk && emit_best_rk >= 1u && emit_best_rk <= R3_F2_MAX_RANK) {
                uint32_t n_chunks = ceil_div_14(emit_best_rk);
                uint32_t base_os = claim_out_slots(&stats->records_emitted, n_chunks, cfg->max_out_records);
                if (base_os != 0xFFFFFFFFu) {
                    uint32_t wr_beaten = (emit_best_rk < rec_rk) ? 1u : 0u;
                    uint32_t e_sidx = s_lds[wm_off + 34u];
                    uint32_t e_wmode = s_lds[wm_off + 36u];
                    uint32_t e_step = s_lds[wm_off + 37u];
                    uint32_t e_ep32 = s_lds[wm_off + 43u];
                    uint64_t e_slo = (uint64_t)s_lds[wm_off + 45u] | ((uint64_t)s_lds[wm_off + 46u] << 32);
                    uint64_t e_shi = (uint64_t)s_lds[wm_off + 47u] | ((uint64_t)s_lds[wm_off + 48u] << 32);
                    uint64_t score = (((uint64_t)wr_beaten) << 40)
                                   | (((uint64_t)(256u - emit_best_rk)) << 16)
                                   | ((uint64_t)tidx << 8)
                                   | (uint64_t)e_sidx;
                    uint64_t shape_word = (uint64_t)sm->dim_a
                                        | ((uint64_t)sm->dim_b << 8)
                                        | ((uint64_t)sm->dim_c << 16)
                                        | ((uint64_t)sm->schoolbook_rank << 24)
                                        | ((uint64_t)sm->n << 40)
                                        | ((uint64_t)sm->m << 48)
                                        | ((uint64_t)sm->p << 56);

                    #pragma clang loop unroll(disable)
                    for (uint32_t c = 0u; c < n_chunks; c++) {
                        R2CandidateRecord* rec = &out_records[base_os + c];
                        rec->seed_u64         = cfg->seed_u64;
                        rec->batch_seq        = cfg->batch_seq;
                        rec->work_id          = widx_out;
                        rec->hunt_id          = R2_HUNT_ID_PVSNP;
                        rec->kind_id          = 1u + tidx;
                        rec->score_q16        = (int64_t)score;
                        rec->secondary_metric = ((int64_t)tidx << 32) | ((int64_t)wr_beaten << 16) | (int64_t)emit_best_rk;
                        rec->sig_lo           = e_slo;
                        rec->sig_hi           = e_shi;
                        rec->payload_u64[0]   = (uint64_t)tidx
                                              | ((uint64_t)emit_best_rk << 8)
                                              | ((uint64_t)c << 16)
                                              | ((uint64_t)n_chunks << 24)
                                              | ((uint64_t)e_sidx << 32)
                                              | ((uint64_t)e_wmode << 40)
                                              | ((uint64_t)rec_rk << 48)
                                              | ((uint64_t)wr_beaten << 56);
                        rec->payload_u64[1]   = (uint64_t)e_step | ((uint64_t)e_ep32 << 32);

                        // Pack 14 exact (U, V, W) triples = 42 uint32_t -> 21 uint64_t in payload_u64[2..22]
                        uint32_t t0 = c * R3_F2_TRIPLES_PER_CHUNK;
                        #pragma clang loop unroll(disable)
                        for (uint32_t g = 0u; g < 7u; g++) {
                            uint32_t k0 = t0 + (g << 1);
                            uint32_t k1 = k0 + 1u;
                            uint32_t u0 = (k0 < emit_best_rk) ? sl_out->best_U[k0] : 0u;
                            uint32_t v0 = (k0 < emit_best_rk) ? sl_out->best_V[k0] : 0u;
                            uint32_t w0 = (k0 < emit_best_rk) ? sl_out->best_W[k0] : 0u;
                            uint32_t u1 = (k1 < emit_best_rk) ? sl_out->best_U[k1] : 0u;
                            uint32_t v1 = (k1 < emit_best_rk) ? sl_out->best_V[k1] : 0u;
                            uint32_t w1 = (k1 < emit_best_rk) ? sl_out->best_W[k1] : 0u;
                            rec->payload_u64[2u + g * 3u + 0u] = (uint64_t)u0 | ((uint64_t)v0 << 32);
                            rec->payload_u64[2u + g * 3u + 1u] = (uint64_t)w0 | ((uint64_t)u1 << 32);
                            rec->payload_u64[2u + g * 3u + 2u] = (uint64_t)v1 | ((uint64_t)w1 << 32);
                        }
                        rec->payload_u64[23] = shape_word;
                    }
                }
            }

            uint32_t seb = s_lds[wm_off + 31u];
            uint32_t margin_saved = (sm->schoolbook_rank > seb) ? (sm->schoolbook_rank - seb) : 0u;
            uint32_t wr_flag = (seb < rec_rk) ? 1u : 0u;
            w_ma = (((uint64_t)wr_flag) << 40) | (((uint64_t)margin_saved) << 16) | ((uint64_t)tidx << 8) | (uint64_t)(255u - seb);
            w_mb = ((uint64_t)wr_flag << 32) | (uint64_t)margin_saved;
            w_xlo = bsl ^ ((uint64_t)r << 48) ^ ((uint64_t)ep_step << 32);
            w_xhi = sm64_mix(rng ^ widx_out ^ bsh);
        }
    }

    reduce_block_warps(warp_id, lane, n_warps, s_lds, w_evals, w_hits, w_xlo, w_xhi, w_ma, w_mb, w_err, stats);
}
