// ============================================================================
// Round-5 Slot-0 Dedicated 100%-Slot Ramsey World-Record Hunter (`hunts_r5/ramsey_wr`)
//   100% of GPU warps (`16x` more Ramsey bandwidth than Round 4!) focused on 6 targets:
//     * ridx=0 (35%): R(3,10)>=41 (n=40, s=3, t=10) - seeded from Round-4 E=9 champion!
//     * ridx=1 (25%): R(4,7)>=50  (n=49, s=4, t=7)  - seeded from Round-4 E=37 champion!
//     * ridx=2 (20%): R(5,6)>=59  (n=58, s=5, t=6)  - 26-word upper tri + 2-chunk record pair!
//     * ridx=3 (10%): R(4,6)>=37  (n=36, s=4, t=6)  - seeded from Round-4 E=47 champion!
//     * ridx=4 ( 5%): R(3,11)>=48 (n=47, s=3, t=11) - seeded from Round-4 E=38 champion!
//     * ridx=5 ( 5%): R(4,5)>=25  (n=24, s=4, t=5)  - calibration (strictly E>=12 seeds).
//
// Next-Gen Pure-Silicon Algorithmic Upgrades:
//   1. Persistent 1024-byte warp slots (`best_ut[26]` + `cur_ut[26]` + `defect_mask`),
//      untouched batch-1 baseline emit BEFORE SA (0 seed regressions guaranteed!).
//   2. Defect-Targeted Sampling (`defect_mask`): 70% of 32-lane proposals target vertices
//      actively touching K_s (or comp(K_t)) defects; exact O(n) Wave32 refresh for s=3,
//      capped Wave32 refresh every 16 steps for s=4,5.
//   3. Kempe Triangle-Eliminating 2-Edge Swaps for R(3,10) & R(3,11): bitwise 2-hop
//      triangle-free replacement mask (`tf_cand = non_u & ~two_hop`) + exact O(1)-call
//      `cur_kt == 0` complement delta identity!
//   4. 2-Edge Degree-Preserving Swaps + Capped Circulant/2-Block-Circulant Orbit Flips
//      (`t <= 7` only, deterministic 8192-iter/lane cap).
//   5. Deterministic Race-Free 4-Bank Inter-Warp Elite Beam Cloning (`R5ArenaHeader`):
//      stagnating / lagging warps clone stream-best elite + 3..6 edge exact-delta kick
//      with 100% bit-exact GPU == CPU replay!
//   6. Atomic 1-chunk (`n <= 49`, `kind_id = 1`) / 2-chunk (`n > 49`, `kind_id = 2, 3`)
//      `R2CandidateRecord` emission via `CAS(cur -> cur + count)`.
//
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO FP/BF16, ZERO v_div, ZERO scratch/spills,
// VGPR <= 96, LDS <= 16,384 B (16 waves/SIMD!), 100% deterministic CPU replay!
// ============================================================================

#include "../../hunts_r2/native/r2_abi.h"

#define DEV static inline __attribute__((device))
#define SHARED __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(64, 256)))

// ----------------------------------------------------------------------------
// Constant Buffer & ABI Constants (Matches `build_const_r5_ramsey.py` Exact)
// ----------------------------------------------------------------------------

static constexpr uint64_t R5_RAMSEY_CONST_MAGIC       = 0x523552414D575201ULL;
static constexpr uint32_t R5_RAMSEY_CONST_VERSION     = 1u;
static constexpr uint64_t R5_RAMSEY_CONST_TOTAL_BYTES = 14784ULL;

static constexpr uint32_t R5_HUNT_ID_RAMSEY           = 1u;
static constexpr uint32_t R5_KIND_RAMSEY_1CHUNK       = 1u;
static constexpr uint32_t R5_KIND_RAMSEY_CHUNK0       = 2u;
static constexpr uint32_t R5_KIND_RAMSEY_CHUNK1       = 3u;

static constexpr uint32_t R5_N_TARGETS                = 6u;
static constexpr uint32_t R5_N_SEEDS                  = 8u;
static constexpr uint32_t R5_UT_WORDS                 = 26u;
static constexpr uint32_t R5_MAX_N                    = 58u;

static constexpr uint32_t MAX_WARPS_PER_BLK           = 8u;
static constexpr uint32_t MAX_EMIT_PER_BATCH          = 64u;
static constexpr uint32_t ARENA_HEADER_BYTES          = 8192u;
static constexpr uint32_t ARENA_SLOT_BYTES            = 1024u;

static constexpr uint64_t ERR_BAD_MAGIC               = 1ULL;
static constexpr uint64_t ERR_BAD_HUNT_ID             = 2ULL;
static constexpr uint64_t ERR_BAD_ARENA               = 3ULL;
static constexpr uint64_t ERR_BAD_CONST               = 4ULL;
static constexpr uint64_t ERR_BAD_BLOCK               = 5ULL;

struct R5RamseyConstHeader {
    uint64_t magic;
    uint32_t version;
    uint32_t n_targets;
    uint32_t n_seeds;
    uint32_t n_temp_levels;
    uint32_t ut_u64_words;
    uint32_t max_n;
    uint64_t total_bytes;
    uint64_t reserved[3];
};

struct R5RamseyTarget {
    uint32_t ridx;
    uint32_t n;
    uint32_t s;
    uint32_t t;
    uint32_t w_s;
    uint32_t w_t;
    uint32_t d_min;
    uint32_t d_max;
    uint32_t steps_per_iter;
    uint32_t emit_thresh_E;
    uint32_t survey_lb;
    uint32_t survey_ub;
    uint32_t is_calibration;
    uint32_t min_seed_E;
    uint64_t mask_n;
};

struct R5RamseySeed {
    uint64_t upper_tri[R5_UT_WORDS];
    uint32_t init_ks;
    uint32_t init_kt;
    uint32_t init_E;
    uint32_t seed_kind;
    uint64_t defect_mask;
    uint64_t reserved[3];
};

struct R5RamseyConstBuf {
    R5RamseyConstHeader hdr;
    uint16_t            exp_lut[16][64];
    R5RamseyTarget      targets[R5_N_TARGETS];
    R5RamseySeed        seeds[R5_N_TARGETS][R5_N_SEEDS];
};

static_assert(sizeof(R5RamseyConstHeader) == 64u, "R5RamseyConstHeader must be 64 B");
static_assert(sizeof(R5RamseyTarget) == 64u, "R5RamseyTarget must be 64 B");
static_assert(sizeof(R5RamseySeed) == 256u, "R5RamseySeed must be 256 B");
static_assert(sizeof(R5RamseyConstBuf) == R5_RAMSEY_CONST_TOTAL_BYTES, "R5RamseyConstBuf size mismatch");

// ----------------------------------------------------------------------------
// Deterministic 4-Bank Inter-Warp Elite Header (8 KiB) + 1 KiB Warp Arena Slot
// ----------------------------------------------------------------------------

struct alignas(64) R5EliteSnap {
    uint64_t ut[R5_UT_WORDS];
    uint32_t ks;
    uint32_t kt;
    uint32_t E;
    uint32_t valid;
    uint64_t pad[4];
};

struct alignas(64) R5ArenaHeader {
    uint64_t    win_key[4][R5_N_TARGETS];
    uint64_t    hdr_pad[8];
    R5EliteSnap snap[4][R5_N_TARGETS];
    uint64_t    tail_pad[224];
};

struct alignas(64) R5ArenaSlot {
    uint64_t u64[128];
};

static_assert(sizeof(R5EliteSnap) == 256u, "R5EliteSnap must be 256 B");
static_assert(sizeof(R5ArenaHeader) == ARENA_HEADER_BYTES, "R5ArenaHeader must be 8192 B");
static_assert(sizeof(R5ArenaSlot) == ARENA_SLOT_BYTES, "R5ArenaSlot must be 1024 B");

// ----------------------------------------------------------------------------
// Shared LDS Union (`16,256 B <= 16,384 B` -> 16 waves/SIMD max occupancy!)
// ----------------------------------------------------------------------------

struct R5LdsRamsey {
    uint64_t adj[MAX_WARPS_PER_BLK][R5_MAX_N];
    uint64_t stk[MAX_WARPS_PER_BLK][6][32];
    uint16_t tabu[MAX_WARPS_PER_BLK][16];
};

union R5BlockLds {
    R5LdsRamsey a;
    uint64_t    warp_red[MAX_WARPS_PER_BLK][7];
};

static_assert(sizeof(R5BlockLds) <= 16384u, "R5BlockLds must fit in 16 KiB LDS");

static SHARED R5BlockLds g_lds;

// ----------------------------------------------------------------------------
// Pure-Integer PRNG, Zero-Division Modulo & Wave32 Helpers
// ----------------------------------------------------------------------------

DEV uint64_t sm64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

DEV uint64_t sm64_next(uint64_t& st) {
    st += 0x9E3779B97F4A7C15ULL;
    return sm64_mix(st);
}

DEV uint32_t u32_uniform(uint32_t x) {
    return (uint32_t)__builtin_amdgcn_readfirstlane((int32_t)x);
}

DEV uint64_t u64_uniform(uint64_t x) {
    uint32_t lo = (uint32_t)__builtin_amdgcn_readfirstlane((int32_t)(uint32_t)(x & 0xFFFFFFFFULL));
    uint32_t hi = (uint32_t)__builtin_amdgcn_readfirstlane((int32_t)(uint32_t)(x >> 32));
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

DEV uint32_t pin_u32(uint32_t x) {
    asm volatile("" : "+v"(x));
    return x;
}

// Pure-integer zero-division modulo: x in 0..65535, 1 <= m <= 255
DEV uint32_t mod_u32_small(uint32_t x, uint32_t m) {
    if (m <= 1u) return 0u;
    uint32_t r = x & 0xFFFFu;
    #pragma clang loop unroll(disable)
    for (int32_t b = 15; b >= 0; b--) {
        uint32_t sub = m << (uint32_t)b;
        if (sub <= 0xFFFFu && r >= sub) {
            r -= sub;
        }
    }
    return r;
}

DEV uint32_t nth_set_bit64(uint64_t mask, uint32_t k) {
    uint64_t m = mask;
    #pragma clang loop unroll(disable)
    for (uint32_t c = 0u; c < k; c++) {
        m &= m - 1ULL;
    }
    return (uint32_t)__builtin_ctzll(m);
}

DEV uint32_t w32_bcast_u32(uint32_t val, uint32_t src_lane) {
    return (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(src_lane << 2), (int32_t)val);
}

DEV uint32_t w32_sum_u32(uint32_t val, uint32_t lane) {
    #pragma clang loop unroll(disable)
    for (uint32_t d = 16u; d > 0u; d >>= 1) {
        val += (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ d) << 2), (int32_t)val);
    }
    return val;
}

DEV uint64_t w32_or_u64(uint64_t val, uint32_t lane) {
    uint32_t lo = (uint32_t)(val & 0xFFFFFFFFULL);
    uint32_t hi = (uint32_t)(val >> 32);
    #pragma clang loop unroll(disable)
    for (uint32_t d = 16u; d > 0u; d >>= 1) {
        uint32_t peer = lane ^ d;
        lo |= (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), (int32_t)lo);
        hi |= (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), (int32_t)hi);
    }
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

DEV void w32_argmin_u64(uint64_t key, uint32_t lane, uint64_t& out_key, uint32_t& out_lane) {
    uint64_t bk = key;
    uint32_t bl = lane;
    #pragma clang loop unroll(disable)
    for (uint32_t d = 16u; d > 0u; d >>= 1) {
        uint32_t peer = lane ^ d;
        uint32_t plo = (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), (int32_t)(uint32_t)(bk & 0xFFFFFFFFULL));
        uint32_t phi = (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), (int32_t)(uint32_t)(bk >> 32));
        uint64_t pk  = ((uint64_t)phi << 32) | (uint64_t)plo;
        uint32_t pl  = (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), (int32_t)bl);
        if (pk < bk || (pk == bk && pl < bl)) {
            bk = pk;
            bl = pl;
        }
    }
    out_key = bk;
    out_lane = bl;
}

// Atomic contiguous multi-slot claim (`count = 1` for n <= 49, `count = 2` for n > 49)
DEV uint32_t claim_out_slots(uint64_t* counter_ptr, uint32_t max_out, uint32_t is_priority, uint32_t count) {
    uint32_t soft = is_priority ? MAX_EMIT_PER_BATCH : 24u;
    uint32_t cap = (max_out < soft) ? max_out : soft;
    uint64_t cur = __atomic_load_n(counter_ptr, __ATOMIC_RELAXED);
    while (cur + (uint64_t)count <= (uint64_t)cap) {
        uint64_t desired = cur + (uint64_t)count;
        if (__atomic_compare_exchange_n(counter_ptr, &cur, desired, true, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
            return (uint32_t)cur;
        }
    }
    return max_out;
}

DEV uint64_t validate_cfg_and_const(const uint8_t* const_buf, const R2DispatchConfig* cfg) {
    if (cfg == nullptr || cfg->abi_magic != R2_ABI_MAGIC) return ERR_BAD_MAGIC;
    if (cfg->hunt_id != R5_HUNT_ID_RAMSEY) return ERR_BAD_HUNT_ID;
    if (cfg->block_threads < 32u || cfg->block_threads > 256u || (cfg->block_threads & 31u) != 0u) return ERR_BAD_BLOCK;
    uint64_t total_warps = (uint64_t)cfg->grid_blocks * (uint64_t)(cfg->block_threads >> 5);
    uint64_t need_arena = (uint64_t)ARENA_HEADER_BYTES + total_warps * (uint64_t)ARENA_SLOT_BYTES;
    if (total_warps == 0ULL || cfg->arena_bytes < need_arena) return ERR_BAD_ARENA;
    if (const_buf == nullptr || cfg->const_bytes != R5_RAMSEY_CONST_TOTAL_BYTES) return ERR_BAD_CONST;
    const R5RamseyConstHeader* h = reinterpret_cast<const R5RamseyConstHeader*>(const_buf);
    if (h->magic != R5_RAMSEY_CONST_MAGIC || h->version != R5_RAMSEY_CONST_VERSION || h->total_bytes != R5_RAMSEY_CONST_TOTAL_BYTES) {
        return ERR_BAD_CONST;
    }
    return 0ULL;
}

// Period-20 100%-Ramsey Warp Schedule:
//   ridx=0 R(3,10)>=41: 7/20 = 35%  (m in {0, 6..11})
//   ridx=1 R(4,7)>=50 : 5/20 = 25%  (m in {1, 12..15})
//   ridx=2 R(5,6)>=59 : 4/20 = 20%  (m in {2, 16..18})
//   ridx=3 R(4,6)>=37 : 2/20 = 10%  (m in {3, 19})
//   ridx=4 R(3,11)>=48: 1/20 =  5%  (m == 4)
//   ridx=5 R(4,5)>=25 : 1/20 =  5%  (m == 5, calibration)
DEV uint32_t sched_ramsey_ridx(uint32_t wgid) {
    uint32_t m = mod_u32_small(wgid, 20u);
    if (m < 6u) return m;
    if (m < 12u) return 0u;
    if (m < 16u) return 1u;
    if (m < 19u) return 2u;
    return 3u;
}

// ----------------------------------------------------------------------------
// Graph Packing (`26 x u64`), Hashing & Bitmask Clique Counters
// ----------------------------------------------------------------------------

DEV void ramsey_unpack26_to_lds(const uint64_t* ut26, uint32_t n, uint32_t lane, uint64_t* adj) {
    if (lane < R5_MAX_N) adj[lane] = 0ULL;
    if (lane + 32u < R5_MAX_N) adj[lane + 32u] = 0ULL;
    __builtin_amdgcn_wave_barrier();
    if (lane == 0u) {
        uint32_t bit_idx = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < n; i++) {
            uint64_t row_i = adj[i];
            #pragma clang loop unroll(disable)
            for (uint32_t j = i + 1u; j < n; j++) {
                uint64_t w = ut26[bit_idx >> 6];
                if ((w >> (bit_idx & 63u)) & 1ULL) {
                    row_i |= (1ULL << j);
                    adj[j] |= (1ULL << i);
                }
                bit_idx += 1u;
            }
            adj[i] = row_i;
        }
    }
    __builtin_amdgcn_wave_barrier();
}

DEV void ramsey_pack26_from_lds(const uint64_t* adj, uint32_t n, uint64_t* ut26) {
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < R5_UT_WORDS; k++) ut26[k] = 0ULL;
    uint32_t bit_idx = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n; i++) {
        uint64_t row_i = adj[i];
        #pragma clang loop unroll(disable)
        for (uint32_t j = i + 1u; j < n; j++) {
            if ((row_i >> j) & 1ULL) {
                ut26[bit_idx >> 6] |= (1ULL << (bit_idx & 63u));
            }
            bit_idx += 1u;
        }
    }
}

DEV void ramsey_hash_ut26(uint32_t ridx, const uint64_t* ut26, uint64_t& slo, uint64_t& shi) {
    uint64_t h0 = 0x523552414D534559ULL ^ ((uint64_t)ridx << 48);
    uint64_t h1 = 0x9E3779B97F4A7C15ULL ^ ((uint64_t)ridx * 0xBF58476D1CE4E5B9ULL);
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < R5_UT_WORDS; k++) {
        h0 = sm64_mix(h0 ^ ut26[k] ^ ((uint64_t)k << 56));
        h1 = sm64_mix(h1 + ut26[k] + 0x517CC1B727220A95ULL);
    }
    slo = h0;
    shi = h1;
}

DEV uint64_t get_nbr_mask(const uint64_t* adj, uint32_t v, uint64_t mask_n, uint32_t is_comp) {
    uint64_t a = adj[v];
    return is_comp ? ((~a) & mask_n & ~(1ULL << v)) : a;
}

DEV uint32_t count_k_lds_le8(
    const uint64_t* adj,
    uint64_t mask,
    uint32_t rem,
    uint64_t mask_n,
    uint32_t is_comp,
    uint32_t lane,
    uint64_t (*stk_warp)[32]
) {
    if (rem == 1u) {
        return (uint32_t)__builtin_popcountll(mask);
    }
    if (rem == 2u) {
        uint32_t c = 0u;
        uint64_t m = mask;
        #pragma clang loop unroll(disable)
        while (m) {
            uint32_t v = (uint32_t)__builtin_ctzll(m);
            m &= m - 1ULL;
            c += (uint32_t)__builtin_popcountll(get_nbr_mask(adj, v, mask_n, is_comp) & m);
        }
        return c;
    }
    if ((uint32_t)__builtin_popcountll(mask) < rem) return 0u;
    uint32_t c = 0u;
    int32_t sp = 0;
    stk_warp[0][lane] = mask;
    #pragma clang loop unroll(disable)
    while (sp >= 0) {
        uint32_t cur_rem = rem - (uint32_t)sp;
        uint64_t cur_m = stk_warp[sp][lane];
        if (cur_rem == 3u) {
            #pragma clang loop unroll(disable)
            while ((uint32_t)__builtin_popcountll(cur_m) >= 3u) {
                uint32_t v1 = (uint32_t)__builtin_ctzll(cur_m);
                cur_m &= cur_m - 1ULL;
                uint64_t m2 = cur_m & get_nbr_mask(adj, v1, mask_n, is_comp);
                #pragma clang loop unroll(disable)
                while (m2) {
                    uint32_t v2 = (uint32_t)__builtin_ctzll(m2);
                    m2 &= m2 - 1ULL;
                    c += (uint32_t)__builtin_popcountll(get_nbr_mask(adj, v2, mask_n, is_comp) & m2);
                }
            }
            sp -= 1;
        } else if ((uint32_t)__builtin_popcountll(cur_m) < cur_rem) {
            sp -= 1;
        } else {
            uint32_t v = (uint32_t)__builtin_ctzll(cur_m);
            cur_m &= cur_m - 1ULL;
            stk_warp[sp][lane] = cur_m;
            uint64_t nxt = cur_m & get_nbr_mask(adj, v, mask_n, is_comp);
            if ((uint32_t)__builtin_popcountll(nxt) >= cur_rem - 1u) {
                sp += 1;
                stk_warp[sp][lane] = nxt;
            }
        }
    }
    return c;
}

DEV uint32_t count_k_lds(
    const uint64_t* adj,
    uint64_t mask,
    uint32_t rem,
    uint64_t mask_n,
    uint32_t is_comp,
    uint32_t lane,
    uint64_t (*stk_warp)[32]
) {
    if (rem <= 8u) {
        return count_k_lds_le8(adj, mask, rem, mask_n, is_comp, lane, stk_warp);
    }
    uint32_t c = 0u;
    uint64_t m = mask;
    #pragma clang loop unroll(disable)
    while ((uint32_t)__builtin_popcountll(m) >= rem) {
        uint32_t v = (uint32_t)__builtin_ctzll(m);
        m &= m - 1ULL;
        uint64_t nxt = m & get_nbr_mask(adj, v, mask_n, is_comp);
        if ((uint32_t)__builtin_popcountll(nxt) >= rem - 1u) {
            c += count_k_lds_le8(adj, nxt, rem - 1u, mask_n, is_comp, lane, stk_warp);
        }
    }
    return c;
}

// Capped exact DFS counter for orbit-flip evaluation & fast early-exit defect scans
DEV uint32_t count_k_lds_capped(
    const uint64_t* adj,
    uint64_t mask,
    uint32_t rem,
    uint64_t mask_n,
    uint32_t is_comp,
    uint32_t lane,
    uint64_t (*stk_warp)[32],
    uint32_t& iters_left,
    uint32_t max_c,
    uint32_t& aborted
) {
    if (rem == 2u) {
        uint32_t c = 0u;
        uint64_t m = mask;
        #pragma clang loop unroll(disable)
        while (m) {
            uint32_t v = (uint32_t)__builtin_ctzll(m);
            m &= m - 1ULL;
            c += (uint32_t)__builtin_popcountll(get_nbr_mask(adj, v, mask_n, is_comp) & m);
            if (c > max_c) { aborted = 1u; return c; }
        }
        return c;
    }
    if ((uint32_t)__builtin_popcountll(mask) < rem) return 0u;
    uint32_t c = 0u;
    int32_t sp = 0;
    stk_warp[0][lane] = mask;
    #pragma clang loop unroll(disable)
    while (sp >= 0) {
        if (iters_left == 0u || c > max_c) {
            aborted = 1u;
            return c;
        }
        iters_left -= 1u;
        uint32_t cur_rem = rem - (uint32_t)sp;
        uint64_t cur_m = stk_warp[sp][lane];
        if (cur_rem == 3u) {
            #pragma clang loop unroll(disable)
            while ((uint32_t)__builtin_popcountll(cur_m) >= 3u) {
                if (iters_left == 0u || c > max_c) {
                    aborted = 1u;
                    return c;
                }
                iters_left -= 1u;
                uint32_t v1 = (uint32_t)__builtin_ctzll(cur_m);
                cur_m &= cur_m - 1ULL;
                uint64_t m2 = cur_m & get_nbr_mask(adj, v1, mask_n, is_comp);
                #pragma clang loop unroll(disable)
                while (m2) {
                    uint32_t v2 = (uint32_t)__builtin_ctzll(m2);
                    m2 &= m2 - 1ULL;
                    c += (uint32_t)__builtin_popcountll(get_nbr_mask(adj, v2, mask_n, is_comp) & m2);
                    if (c > max_c) { aborted = 1u; return c; }
                }
            }
            sp -= 1;
        } else if ((uint32_t)__builtin_popcountll(cur_m) < cur_rem) {
            sp -= 1;
        } else {
            uint32_t v = (uint32_t)__builtin_ctzll(cur_m);
            cur_m &= cur_m - 1ULL;
            stk_warp[sp][lane] = cur_m;
            uint64_t nxt = cur_m & get_nbr_mask(adj, v, mask_n, is_comp);
            if ((uint32_t)__builtin_popcountll(nxt) >= cur_rem - 1u) {
                sp += 1;
                stk_warp[sp][lane] = nxt;
            }
        }
    }
    return c;
}

// 32-lane parallel capped full-graph K_k counter for orbit flips (`k <= 7` strictly!)
DEV uint32_t count_full_w32(
    const uint64_t* adj,
    uint32_t n,
    uint32_t k,
    uint64_t mask_n,
    uint32_t is_comp,
    uint32_t lane,
    uint64_t (*stk_warp)[32],
    uint32_t max_cnt
) {
    uint32_t local_cnt = 0u;
    uint32_t iters_left = 8192u;
    uint32_t aborted = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t v0 = lane; v0 + k <= n && !aborted; v0 += 32u) {
        uint64_t hi_mask = mask_n & ~((1ULL << (v0 + 1u)) - 1ULL);
        uint64_t sub0 = get_nbr_mask(adj, v0, mask_n, is_comp) & hi_mask;
        if ((uint32_t)__builtin_popcountll(sub0) < k - 1u) continue;
        uint32_t rem_c = (max_cnt >= local_cnt) ? (max_cnt - local_cnt) : 0u;
        local_cnt += count_k_lds_capped(adj, sub0, k - 1u, mask_n, is_comp, lane, stk_warp, iters_left, rem_c, aborted);
        if (local_cnt > max_cnt) aborted = 1u;
    }
    uint32_t any_ab = w32_sum_u32(aborted, lane);
    uint32_t tot = w32_sum_u32(local_cnt, lane);
    return (any_ab != 0u) ? 0xFFFFFFFFu : tot;
}

// ----------------------------------------------------------------------------
// Wave32 Defect Mask Builders (`s == 3` exact O(n); `s > 3` early-exit capped)
// ----------------------------------------------------------------------------

DEV uint64_t compute_defect_mask_s3_w32(const uint64_t* adj, uint32_t n, uint32_t lane) {
    uint64_t loc = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t u = lane; u < n; u += 32u) {
        uint64_t au = adj[u];
        uint64_t m = au & ~((1ULL << (u + 1u)) - 1ULL);
        #pragma clang loop unroll(disable)
        while (m) {
            uint32_t v = (uint32_t)__builtin_ctzll(m);
            m &= m - 1ULL;
            uint64_t tri = au & adj[v];
            if (tri != 0ULL) {
                loc |= (1ULL << u) | (1ULL << v) | tri;
            }
        }
    }
    return w32_or_u64(loc, lane);
}

DEV uint64_t compute_defect_mask_ge4_w32(
    const uint64_t* adj,
    uint32_t n,
    uint32_t s,
    uint32_t t,
    uint64_t mask_n,
    uint32_t cur_ks,
    uint32_t cur_kt,
    uint32_t lane,
    uint64_t (*stk_warp)[32]
) {
    uint64_t loc = 0ULL;
    if (cur_ks > 0u) {
        #pragma clang loop unroll(disable)
        for (uint32_t u = lane; u < n; u += 32u) {
            uint32_t iters = 512u;
            uint32_t ab = 0u;
            uint32_t c = count_k_lds_capped(adj, adj[u], s - 1u, mask_n, 0u, lane, stk_warp, iters, 0u, ab);
            if (c > 0u) loc |= (1ULL << u);
        }
    } else if (cur_kt > 0u && t <= 7u) {
        #pragma clang loop unroll(disable)
        for (uint32_t u = lane; u < n; u += 32u) {
            uint32_t iters = 512u;
            uint32_t ab = 0u;
            uint64_t ca = (~adj[u]) & mask_n & ~(1ULL << u);
            uint32_t c = count_k_lds_capped(adj, ca, t - 1u, mask_n, 1u, lane, stk_warp, iters, 0u, ab);
            if (c > 0u) loc |= (1ULL << u);
        }
    }
    return w32_or_u64(loc, lane);
}

DEV void toggle_ramsey_orbit_lane0(uint64_t* adj, uint32_t n, uint32_t orb_type, uint32_t d) {
    if (orb_type == 0u) {
        uint32_t lim = (2u * d == n) ? d : n;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < lim; i++) {
            uint32_t j = i + d;
            if (j >= n) j -= n;
            adj[i] ^= (1ULL << j);
            adj[j] ^= (1ULL << i);
        }
    } else {
        uint32_t m = n >> 1;
        if (orb_type == 1u) {
            uint32_t lim = (2u * d == m) ? d : m;
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < lim; i++) {
                uint32_t j = i + d;
                if (j >= m) j -= m;
                adj[i] ^= (1ULL << j);
                adj[j] ^= (1ULL << i);
            }
        } else if (orb_type == 2u) {
            uint32_t lim = (2u * d == m) ? d : m;
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < lim; i++) {
                uint32_t j = i + d;
                if (j >= m) j -= m;
                uint32_t u = m + i;
                uint32_t v = m + j;
                adj[u] ^= (1ULL << v);
                adj[v] ^= (1ULL << u);
            }
        } else {
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < m; i++) {
                uint32_t j = i + d;
                if (j >= m) j -= m;
                uint32_t v = m + j;
                adj[i] ^= (1ULL << v);
                adj[v] ^= (1ULL << i);
            }
        }
    }
}

// ----------------------------------------------------------------------------
// Atomic 1-Chunk (n <= 49) / 2-Chunk (n > 49) Record Emitter
// ----------------------------------------------------------------------------

DEV void emit_ramsey_record_lane0(
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t work_id,
    const R5RamseyTarget* tgt,
    uint32_t cur_ks,
    uint32_t cur_kt,
    uint32_t cur_E,
    uint32_t step_cnt,
    uint32_t seed_idx,
    uint32_t temp_idx,
    uint64_t init_rng,
    uint64_t cur_rng,
    const uint64_t* ut26,
    const uint64_t* adj
) {
    if (out_records == nullptr || cfg->max_out_records == 0u) return;
    uint32_t n = tgt->n;
    uint32_t need_chunks = (n > 49u) ? 2u : 1u;
    uint32_t is_prio = (cur_E == 0u || cfg->batch_seq == 1ULL) ? 1u : 0u;
    uint32_t os = claim_out_slots(&stats->records_emitted, cfg->max_out_records, is_prio, need_chunks);
    if (os + need_chunks > cfg->max_out_records) return;

    uint32_t edge_cnt = 0u;
    uint32_t min_deg = 255u;
    uint32_t max_deg = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n; i++) {
        uint32_t di = (uint32_t)__builtin_popcountll(adj[i]);
        edge_cnt += di;
        if (di < min_deg) min_deg = di;
        if (di > max_deg) max_deg = di;
    }
    edge_cnt >>= 1;

    uint64_t slo = 0ULL, shi = 0ULL;
    ramsey_hash_ut26(tgt->ridx, ut26, slo, shi);

    uint32_t clamped_E = (cur_E > 1000000u) ? 1000000u : cur_E;
    int64_t score_q16 = (int64_t)((uint64_t)(1000000u - clamped_E) << 16);
    uint64_t p0 = (uint64_t)tgt->ridx
                | ((uint64_t)n << 8)
                | ((uint64_t)tgt->s << 16)
                | ((uint64_t)tgt->t << 24)
                | ((uint64_t)(cur_ks & 0xFFFFu) << 32)
                | ((uint64_t)(cur_kt & 0xFFFFu) << 48);
    uint64_t p1 = (uint64_t)step_cnt
                | ((uint64_t)(seed_idx & 0xFFFFu) << 32)
                | ((uint64_t)(temp_idx & 0xFFu) << 48)
                | ((uint64_t)(tgt->w_s & 0xFu) << 56)
                | ((uint64_t)(tgt->w_t & 0xFu) << 60);
    uint64_t p23 = (uint64_t)cur_E
                 | ((uint64_t)(edge_cnt & 0xFFFFu) << 32)
                 | ((uint64_t)(min_deg & 0xFFu) << 48)
                 | ((uint64_t)(max_deg & 0xFFu) << 56);

    R2CandidateRecord* r0 = &out_records[os];
    r0->seed_u64 = cfg->seed_u64;
    r0->batch_seq = cfg->batch_seq;
    r0->work_id = work_id;
    r0->hunt_id = R5_HUNT_ID_RAMSEY;
    r0->kind_id = (need_chunks == 1u) ? R5_KIND_RAMSEY_1CHUNK : R5_KIND_RAMSEY_CHUNK0;
    r0->score_q16 = score_q16;
    r0->secondary_metric = (int64_t)cur_E;
    r0->sig_lo = slo;
    r0->sig_hi = shi;
    r0->payload_u64[0] = p0;
    r0->payload_u64[1] = p1;
    r0->payload_u64[2] = init_rng;
    r0->payload_u64[3] = cur_rng;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 19u; k++) r0->payload_u64[4u + k] = ut26[k];
    r0->payload_u64[23] = p23;

    if (need_chunks == 2u) {
        R2CandidateRecord* r1 = &out_records[os + 1u];
        r1->seed_u64 = cfg->seed_u64;
        r1->batch_seq = cfg->batch_seq;
        r1->work_id = work_id;
        r1->hunt_id = R5_HUNT_ID_RAMSEY;
        r1->kind_id = R5_KIND_RAMSEY_CHUNK1;
        r1->score_q16 = score_q16;
        r1->secondary_metric = (int64_t)cur_E;
        r1->sig_lo = slo;
        r1->sig_hi = shi;
        r1->payload_u64[0] = p0;
        r1->payload_u64[1] = p1;
        r1->payload_u64[2] = init_rng;
        r1->payload_u64[3] = cur_rng;
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < 7u; k++) r1->payload_u64[4u + k] = ut26[19u + k];
        #pragma clang loop unroll(disable)
        for (uint32_t k = 7u; k < 19u; k++) r1->payload_u64[4u + k] = 0ULL;
        r1->payload_u64[23] = p23;
    }
}

// ----------------------------------------------------------------------------
// Inter-Warp Elite Clone + 3..6 Edge Exact-Delta Kick (100% Deterministic!)
// ----------------------------------------------------------------------------

DEV void clone_elite_with_kick(
    const R5EliteSnap* snap,
    const R5RamseyTarget* tgt,
    uint32_t lane,
    uint64_t* adj,
    uint16_t* tabu,
    uint64_t (*stk)[32],
    uint64_t& rng,
    uint32_t& cur_ks,
    uint32_t& cur_kt,
    uint32_t& cur_E
) {
    uint32_t n = tgt->n;
    uint64_t mask_n = tgt->mask_n;
    ramsey_unpack26_to_lds(snap->ut, n, lane, adj);
    if (lane < 16u) tabu[lane] = 0u;
    __builtin_amdgcn_wave_barrier();

    cur_ks = snap->ks;
    cur_kt = snap->kt;
    cur_E = snap->E;

    uint64_t kd0 = sm64_next(rng);
    uint32_t k_flips = 3u + (uint32_t)(kd0 & 3ULL); // 3..6 edge kick!
    #pragma clang loop unroll(disable)
    for (uint32_t kf = 0u; kf < k_flips; kf++) {
        uint64_t kd = sm64_next(rng);
        uint32_t ok = 0u;
        uint32_t ku = 0u, kv = 1u, khe = 0u;
        uint32_t dks = 0u, dkt = 0u;
        if (lane == 0u) {
            #pragma clang loop unroll(disable)
            for (uint32_t tr = 0u; tr < 8u; tr++) {
                uint32_t cu = mod_u32_small((uint32_t)(kd & 0xFFFFULL), n);
                uint32_t cvr = mod_u32_small((uint32_t)((kd >> 16) & 0xFFFFULL), n - 1u);
                uint32_t cv = (cvr >= cu) ? (cvr + 1u) : cvr;
                if (cu > cv) { uint32_t tmp = cu; cu = cv; cv = tmp; }
                uint64_t au = adj[cu];
                uint64_t av = adj[cv];
                uint32_t he = (uint32_t)((au >> cv) & 1ULL);
                uint32_t du = (uint32_t)__builtin_popcountll(au);
                uint32_t dv = (uint32_t)__builtin_popcountll(av);
                uint32_t valid = he ? ((du > tgt->d_min && dv > tgt->d_min) ? 1u : 0u)
                                    : ((du < tgt->d_max && dv < tgt->d_max) ? 1u : 0u);
                if (valid) {
                    ok = 1u; ku = cu; kv = cv; khe = he;
                    break;
                }
                kd = sm64_mix(kd ^ 0x9E3779B97F4A7C15ULL);
            }
            if (ok) {
                if (cur_ks == 0u && khe) {
                    dks = 0u;
                } else if (tgt->s == 3u) {
                    dks = (uint32_t)__builtin_popcountll(adj[ku] & adj[kv]);
                } else {
                    dks = count_k_lds(adj, adj[ku] & adj[kv], tgt->s - 2u, mask_n, 0u, 0u, stk);
                }
                if (cur_kt == 0u && !khe) {
                    dkt = 0u;
                } else {
                    dkt = count_k_lds(adj, (~(adj[ku] | adj[kv])) & mask_n & ~(1ULL << ku) & ~(1ULL << kv), tgt->t - 2u, mask_n, 1u, 0u, stk);
                }
                adj[ku] ^= (1ULL << kv);
                adj[kv] ^= (1ULL << ku);
            }
        }
        __builtin_amdgcn_wave_barrier();
        ok = w32_bcast_u32(ok, 0u);
        if (ok) {
            khe = w32_bcast_u32(khe, 0u);
            dks = w32_bcast_u32(dks, 0u);
            dkt = w32_bcast_u32(dkt, 0u);
            if (khe) {
                cur_ks -= dks;
                cur_kt += dkt;
            } else {
                cur_ks += dks;
                cur_kt -= dkt;
            }
            cur_E = tgt->w_s * cur_ks + tgt->w_t * cur_kt;
        }
    }
}

// ----------------------------------------------------------------------------
// Per-Warp Initialization & Step Core
// ----------------------------------------------------------------------------

DEV void init_ramsey_warp(
    R5ArenaSlot* slot,
    const R5RamseyConstBuf* cb,
    uint64_t seed_u64,
    uint64_t warp_gid,
    uint32_t wgid,
    uint32_t warp_id,
    uint32_t ridx,
    uint32_t lane
) {
    if (lane != 0u) return;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 128u; k++) slot->u64[k] = 0ULL;

    uint64_t rng = sm64_mix(seed_u64 ^ 0x523552414D494E49ULL ^ (warp_gid * 0x9E3779B97F4A7C15ULL));
    uint64_t d0 = sm64_next(rng);
    uint64_t d1 = sm64_next(rng);
    uint32_t is_base = (wgid < R5_N_TARGETS && warp_id == 0u) ? 1u : 0u;
    // Bias 50% of non-baseline warps directly onto seed_idx=0 (best Round-4 champion!)
    // and spread the remaining 50% across diverse seeds 1..7!
    uint32_t seed_idx = is_base ? 0u : (((d0 >> 3) & 1ULL) ? 0u : (uint32_t)(1ULL + (mod_u32_small((uint32_t)(d0 >> 8), 7u))));
    uint32_t temp_idx = (uint32_t)((warp_gid ^ (d1 >> 16)) & 15ULL);
    uint32_t walker_mode = (warp_id >= 6u) ? 1u : 0u;
    const R5RamseySeed* sd = &cb->seeds[ridx][seed_idx];

    slot->u64[0] = rng;
    slot->u64[1] = rng;
    slot->u64[2] = (uint64_t)ridx | ((uint64_t)sd->init_ks << 32);
    slot->u64[3] = (uint64_t)sd->init_kt | ((uint64_t)sd->init_E << 32);
    slot->u64[4] = (uint64_t)sd->init_E; // lo=best_E, hi=step_cnt=0
    uint32_t flags = (seed_idx & 0xFFu)
                   | ((temp_idx & 0xFu) << 8)
                   | ((walker_mode & 0x3u) << 12)
                   | ((is_base & 1u) << 16);
    slot->u64[5] = ((uint64_t)flags << 32);
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < R5_UT_WORDS; k++) {
        slot->u64[6u + k] = sd->upper_tri[k];
        slot->u64[40u + k] = sd->upper_tri[k];
    }
    slot->u64[36] = (0xFFFFULL << 16); // lo16=tabu_head=0, bits16..31=last_emit_E=0xFFFF, hi32=clone_cnt=0
    uint64_t slo = 0ULL, shi = 0ULL;
    ramsey_hash_ut26(ridx, &slot->u64[6], slo, shi);
    slot->u64[37] = slo;
    slot->u64[38] = (uint64_t)sd->init_ks | ((uint64_t)sd->init_kt << 32);
    slot->u64[39] = ((uint64_t)seed_idx << 32) | ((uint64_t)temp_idx << 48);
    slot->u64[66] = sd->defect_mask;
}

DEV void step_ramsey_warp(
    R5ArenaHeader* hdr,
    R5ArenaSlot* slot,
    const R5RamseyConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t ridx,
    uint32_t lane,
    uint64_t& out_ev,
    uint64_t& out_ht,
    uint64_t& out_xlo,
    uint64_t& out_xhi,
    uint64_t& out_ma
) {
    uint32_t wid_p = pin_u32(warp_id);
    ridx = u32_uniform(ridx);
    const R5RamseyTarget* tgt = &cb->targets[ridx];
    uint32_t n = u32_uniform(tgt->n);
    uint64_t mask_n = u64_uniform(tgt->mask_n);

    uint32_t b_use  = (uint32_t)(cfg->batch_seq & 3ULL);
    uint32_t b_pub  = (b_use + 1u) & 3u;
    uint32_t b_vote = (b_use + 2u) & 3u;

    // 4-Bank Elite Publish Phase (unique winner of previous batch publishes its pre-batch best_ut!)
    if (lane == 0u) {
        uint64_t pwk = hdr->win_key[b_pub][ridx];
        if (pwk != 0xFFFFFFFFFFFFFFFFULL && (uint32_t)(pwk & 0xFFFFFFFFULL) == (uint32_t)warp_gid) {
            R5EliteSnap* dst = &hdr->snap[b_pub][ridx];
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < R5_UT_WORDS; k++) dst->ut[k] = slot->u64[40u + k];
            dst->ks = (uint32_t)(slot->u64[38] & 0xFFFFFFFFULL);
            dst->kt = (uint32_t)(slot->u64[38] >> 32);
            dst->E  = (uint32_t)(slot->u64[4] & 0xFFFFFFFFULL);
            dst->valid = 1u;
        }
    }
    __builtin_amdgcn_wave_barrier();

    uint64_t* adj = g_lds.a.adj[wid_p];
    uint16_t* tabu = g_lds.a.tabu[wid_p];
    uint64_t (*stk)[32] = g_lds.a.stk[wid_p];

    ramsey_unpack26_to_lds(&slot->u64[6], n, lane, adj);
    if (lane < 16u) {
        uint64_t tw = slot->u64[32u + (lane >> 2)];
        tabu[lane] = (uint16_t)((tw >> ((lane & 3u) << 4)) & 0xFFFFu);
    }
    __builtin_amdgcn_wave_barrier();

    uint64_t rng = u64_uniform(slot->u64[0]);
    uint32_t cur_ks = u32_uniform((uint32_t)(slot->u64[2] >> 32));
    uint32_t cur_kt = u32_uniform((uint32_t)(slot->u64[3] & 0xFFFFFFFFULL));
    uint32_t cur_E  = u32_uniform((uint32_t)(slot->u64[3] >> 32));
    uint32_t best_E = u32_uniform((uint32_t)(slot->u64[4] & 0xFFFFFFFFULL));
    uint32_t step_cnt = u32_uniform((uint32_t)(slot->u64[4] >> 32));
    uint32_t no_imp = u32_uniform((uint32_t)(slot->u64[5] & 0xFFFFFFFFULL));
    uint32_t flags = u32_uniform((uint32_t)(slot->u64[5] >> 32));
    uint32_t meta36 = u32_uniform((uint32_t)(slot->u64[36] & 0xFFFFFFFFULL));
    uint32_t clone_cnt = u32_uniform((uint32_t)(slot->u64[36] >> 32));
    uint64_t defect_mask = u64_uniform(slot->u64[66]);

    uint32_t evals = 0u;
    uint32_t hits = 0u;
    uint32_t emit_bits = 0u;

    uint32_t n_steps = u32_uniform(cfg->inner_iters * tgt->steps_per_iter);
    // Designated baseline warps (wgid=0..5, warp_id=0) emit exact untouched seed_idx=0 on batch 1!
    if (cfg->batch_seq == 1ULL && ((flags >> 16) & 1u) == 1u) {
        flags &= ~(1u << 16);
        emit_bits = 1u;
        n_steps = 0u;
    }

    // Periodic Inter-Warp Elite Beam Cloning trigger (handled by unified clone block on st==0!)
    uint32_t periodic_clone = 0u;
    if (n_steps > 0u && cfg->batch_seq >= 64ULL && (cfg->batch_seq & 63ULL) == 0ULL &&
        warp_id >= 2u && (warp_gid & 3ULL) != 0ULL) {
        const R5EliteSnap* es0 = &hdr->snap[b_use][ridx];
        if (u32_uniform(es0->valid) != 0u && u32_uniform(es0->E) > 0u && cur_E > u32_uniform(es0->E) + 4u) {
            periodic_clone = 1u;
        }
    }

    #pragma clang loop unroll(disable)
    for (uint32_t st = 0u; st < n_steps; st++) {
        uint32_t do_refresh_def = 0u;
        if (periodic_clone || no_imp >= 1024u) {
            const R5EliteSnap* es = &hdr->snap[b_use][ridx];
            uint32_t use_clone = periodic_clone;
            if (!periodic_clone) {
                uint32_t n_rs = (((flags >> 20) & 0xFFFu) + 1u) & 0xFFFu;
                uint32_t n_tp = (((flags >> 8) & 15u) + 1u) & 15u;
                if ((n_rs & 3u) != 3u && u32_uniform(es->valid) != 0u && u32_uniform(es->E) > 0u) {
                    flags = (flags & 0x000FF0FFu) | (n_tp << 8) | (n_rs << 20);
                    if (lane == 0u) slot->u64[1] = rng;
                    use_clone = 1u;
                } else {
                    uint32_t n_sd = ((flags & 0xFFu) + 1u + (uint32_t)(sm64_next(rng) & 7ULL)) & 7u;
                    flags = (flags & 0x000FF000u) | n_sd | (n_tp << 8) | (n_rs << 20);
                    if (lane == 0u) slot->u64[1] = rng;
                    const R5RamseySeed* sd = &cb->seeds[ridx][n_sd];
                    cur_ks = u32_uniform(sd->init_ks);
                    cur_kt = u32_uniform(sd->init_kt);
                    cur_E  = u32_uniform(sd->init_E);
                    defect_mask = u64_uniform(sd->defect_mask);
                    ramsey_unpack26_to_lds(sd->upper_tri, n, lane, adj);
                    if (lane < 16u) tabu[lane] = 0u;
                    __builtin_amdgcn_wave_barrier();
                }
            }
            if (use_clone) {
                clone_elite_with_kick(es, tgt, lane, adj, tabu, stk, rng, cur_ks, cur_kt, cur_E);
                clone_cnt += 1u;
                do_refresh_def = 1u;
            }
            periodic_clone = 0u;
            no_imp = 0u;
        }
        if (do_refresh_def) {
            defect_mask = (tgt->s == 3u)
                        ? (cur_ks > 0u ? compute_defect_mask_s3_w32(adj, n, lane) : 0ULL)
                        : compute_defect_mask_ge4_w32(adj, n, tgt->s, tgt->t, mask_n, cur_ks, cur_kt, lane, stk);
        }

        uint64_t step_draw = sm64_next(rng);
        uint32_t accept = 0u;
        uint32_t temp_idx = (flags >> 8) & 15u;
        uint32_t walker_mode = (flags >> 12) & 3u;
        uint32_t move_mode = 0u;

        // Move mode dispatch:
        //   3 = Kempe triangle-eliminating 2-edge swap (s == 3, cur_ks > 0)
        //   2 = Capped circulant / 2-block-circulant orbit flip (t <= 7 only)
        //   1 = Defect-targeted 2-edge degree-preserving swap (t <= 7 only)
        //   0 = Defect-targeted 32-lane steepest-32 single-edge flip (all 6 targets)
        if (tgt->s == 3u && cur_ks > 0u && defect_mask != 0ULL &&
            ((cur_kt == 0u && (step_cnt & 1u) == 1u) || (cur_kt > 0u && (step_cnt & 3u) == 3u))) {
            move_mode = 3u;
        } else if (tgt->t <= 7u && walker_mode == 1u && (step_cnt & 31u) == 15u) {
            move_mode = 2u;
        } else if (tgt->t <= 7u && (step_cnt & 3u) == 3u) {
            move_mode = 1u;
        }

        if (move_mode == 3u) {
            // Kempe Triangle-Eliminating 2-Edge Swap for R(3,10) & R(3,11):
            //   1. Pick defect vertex u from `defect_mask`
            //   2. Pick triangle edge (u, v) where (adj[u] & adj[v]) != 0
            //   3. Compute 2-hop mask of `au2 = adj[u] ^ (1<<v)` -> exact triangle-free `w` set!
            //   4. Evaluate exact delta_ks & delta_kt (single-call O(1)-fastpath when cur_kt == 0!)
            uint64_t ld = sm64_mix(step_draw ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x4B454D5045533333ULL);
            uint32_t def_cnt = (uint32_t)__builtin_popcountll(defect_mask);
            uint32_t u = nth_set_bit64(defect_mask, mod_u32_small((uint32_t)(ld & 0xFFFFULL), def_cnt));
            uint64_t au = adj[u];
            uint64_t tri_nbrs = 0ULL;
            uint64_t tm = au;
            #pragma clang loop unroll(disable)
            while (tm) {
                uint32_t cand_v = (uint32_t)__builtin_ctzll(tm);
                tm &= tm - 1ULL;
                if ((au & adj[cand_v]) != 0ULL) tri_nbrs |= (1ULL << cand_v);
            }

            uint32_t uvw_pack = 0u;
            int32_t delta_ks = 0, delta_kt = 0, dE = 1000000;
            uint64_t cand_key = 0xFFFFFFFFFFFFFFFFULL;
            uint32_t tn_cnt = (uint32_t)__builtin_popcountll(tri_nbrs);
            if (tn_cnt > 0u) {
                uint32_t v = nth_set_bit64(tri_nbrs, mod_u32_small((uint32_t)((ld >> 16) & 0xFFFFULL), tn_cnt));
                uint32_t dv = (uint32_t)__builtin_popcountll(adj[v]);
                if (dv > tgt->d_min) {
                    uint64_t au2 = au ^ (1ULL << v);
                    uint32_t dks1 = (uint32_t)__builtin_popcountll(au & adj[v]);
                    uint64_t two_hop = 0ULL;
                    uint64_t xm = au2;
                    #pragma clang loop unroll(disable)
                    while (xm) {
                        uint32_t x = (uint32_t)__builtin_ctzll(xm);
                        xm &= xm - 1ULL;
                        two_hop |= adj[x];
                    }
                    uint64_t non_u = (~au) & mask_n & ~(1ULL << u);
                    uint64_t tf_cand = non_u & ~two_hop;
                    uint64_t pool = (tf_cand != 0ULL) ? tf_cand : non_u;
                    uint32_t p_cnt = (uint32_t)__builtin_popcountll(pool);
                    if (p_cnt > 0u) {
                        uint32_t w = 0u;
                        uint32_t w_ok = 0u;
                        uint64_t wd = ld >> 32;
                        #pragma clang loop unroll(disable)
                        for (uint32_t tr = 0u; tr < 3u; tr++) {
                            uint32_t cw = nth_set_bit64(pool, mod_u32_small((uint32_t)(wd & 0xFFFFULL), p_cnt));
                            if ((uint32_t)__builtin_popcountll(adj[cw]) < tgt->d_max) {
                                w = cw; w_ok = 1u; break;
                            }
                            wd = sm64_mix(wd ^ 0x517CC1B727220A95ULL);
                        }
                        if (w_ok) {
                            uint32_t dks2 = (uint32_t)__builtin_popcountll(au2 & adj[w]);
                            delta_ks = (int32_t)dks2 - (int32_t)dks1;
                            if (cur_kt == 0u) {
                                uint64_t cm = (~(au | adj[v])) & mask_n & ~(1ULL << u) & ~(1ULL << v) & ~(1ULL << w);
                                delta_kt = (int32_t)count_k_lds(adj, cm, tgt->t - 2u, mask_n, 1u, lane, stk);
                            } else {
                                uint32_t dkt1 = count_k_lds(adj, (~(au | adj[v])) & mask_n & ~(1ULL << u) & ~(1ULL << v), tgt->t - 2u, mask_n, 1u, lane, stk);
                                uint32_t dkt2 = count_k_lds(adj, (~(au2 | adj[w])) & mask_n & ~(1ULL << u) & ~(1ULL << w), tgt->t - 2u, mask_n, 1u, lane, stk);
                                delta_kt = (int32_t)dkt1 - (int32_t)dkt2;
                            }
                            dE = (int32_t)tgt->w_s * delta_ks + (int32_t)tgt->w_t * delta_kt;
                            uvw_pack = (u & 0xFFu) | ((v & 0xFFu) << 8) | ((w & 0xFFu) << 16);
                            uint32_t biased = (uint32_t)(dE + 1048576);
                            cand_key = ((uint64_t)biased << 32) | ((uint64_t)(sm64_mix(ld) >> 32) & 0xFFFFFFFFULL);
                        }
                    }
                }
            }

            uint64_t min_k = 0ULL;
            uint32_t win_l = 0u;
            w32_argmin_u64(cand_key, lane, min_k, win_l);
            evals += 32u;

            if (min_k != 0xFFFFFFFFFFFFFFFFULL) {
                uint32_t wpack = w32_bcast_u32(uvw_pack, win_l);
                uint32_t wu = wpack & 0xFFu;
                uint32_t wv = (wpack >> 8) & 0xFFu;
                uint32_t ww = (wpack >> 16) & 0xFFu;
                int32_t  wdks = (int32_t)w32_bcast_u32((uint32_t)delta_ks, win_l);
                int32_t  wdkt = (int32_t)w32_bcast_u32((uint32_t)delta_kt, win_l);
                int32_t  wdE  = (int32_t)w32_bcast_u32((uint32_t)dE, win_l);
                if (wdE <= 0) {
                    accept = 1u;
                } else {
                    uint32_t d_cl = (wdE > 63) ? 63u : (uint32_t)wdE;
                    uint32_t thr = (uint32_t)cb->exp_lut[temp_idx][d_cl];
                    if ((uint32_t)((step_draw >> 48) & 0xFFFFULL) < thr) accept = 1u;
                }
                if (accept) {
                    uint32_t th = meta36 & 0xFFFFu;
                    if (lane == 0u) {
                        adj[wu] ^= (1ULL << wv) | (1ULL << ww);
                        adj[wv] ^= (1ULL << wu);
                        adj[ww] ^= (1ULL << wu);
                        uint32_t a1 = (wu < wv) ? wu : wv;
                        uint32_t b1 = (wu < wv) ? wv : wu;
                        tabu[th & 15u] = (uint16_t)((a1 & 0xFFu) | ((b1 & 0xFFu) << 8));
                    }
                    __builtin_amdgcn_wave_barrier();
                    meta36 = (meta36 & 0xFFFF0000u) | ((th + 1u) & 0xFFFFu);
                    cur_ks = (uint32_t)((int32_t)cur_ks + wdks);
                    cur_kt = (uint32_t)((int32_t)cur_kt + wdkt);
                    cur_E = tgt->w_s * cur_ks + tgt->w_t * cur_kt;
                }
            }
        } else if (move_mode == 2u) {
            // Capped Circulant / 2-Block-Circulant Orbit Flip (`t <= 7` only, 8192-iter/lane cap!)
            uint32_t orb_type = (uint32_t)(step_draw & 3ULL);
            uint32_t half_n = n >> 1;
            uint32_t hb = half_n >> 1;
            uint32_t d1 = 1u;
            uint32_t d2 = 0u;
            uint32_t is_two_orb = (uint32_t)((step_draw >> 4) & 1ULL);
            if (orb_type == 0u) {
                d1 = 1u + mod_u32_small((uint32_t)((step_draw >> 8) & 0xFFFFULL), half_n);
                if (is_two_orb && half_n > 1u) {
                    uint32_t dr = 1u + mod_u32_small((uint32_t)((step_draw >> 24) & 0xFFFFULL), half_n - 1u);
                    d2 = (dr >= d1) ? (dr + 1u) : dr;
                }
            } else if (orb_type <= 2u && hb >= 1u) {
                d1 = 1u + mod_u32_small((uint32_t)((step_draw >> 8) & 0xFFFFULL), hb);
                if (is_two_orb && hb > 1u) {
                    uint32_t dr = 1u + mod_u32_small((uint32_t)((step_draw >> 24) & 0xFFFFULL), hb - 1u);
                    d2 = (dr >= d1) ? (dr + 1u) : dr;
                }
            } else {
                orb_type = 3u;
                d1 = mod_u32_small((uint32_t)((step_draw >> 8) & 0xFFFFULL), half_n);
                if (is_two_orb && half_n > 1u) {
                    uint32_t dr = mod_u32_small((uint32_t)((step_draw >> 24) & 0xFFFFULL), half_n - 1u);
                    d2 = (dr >= d1) ? (dr + 1u) : dr;
                }
            }
            uint32_t has_d2 = (d2 != 0u || (orb_type == 3u && is_two_orb && half_n > 1u)) ? 1u : 0u;
            if (lane == 0u) {
                toggle_ramsey_orbit_lane0(adj, n, orb_type, d1);
                if (has_d2) toggle_ramsey_orbit_lane0(adj, n, orb_type, d2);
            }
            __builtin_amdgcn_wave_barrier();

            uint32_t bad_deg = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t vi = lane; vi < n; vi += 32u) {
                uint32_t dv = (uint32_t)__builtin_popcountll(adj[vi]);
                if (dv < tgt->d_min || dv > tgt->d_max) bad_deg = 1u;
            }
            bad_deg = w32_sum_u32(bad_deg, lane);
            evals += 1u;

            uint32_t orb_accept = 0u;
            uint32_t new_ks = cur_ks;
            uint32_t new_kt = cur_kt;
            if (bad_deg == 0u) {
                uint32_t skip_t = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t ph = 0u; ph < 2u; ph++) {
                    if (ph == 1u && skip_t) break;
                    uint32_t cap_c = (ph ? cur_kt : cur_ks) + 128u;
                    uint32_t cnt = count_full_w32(adj, n, ph ? tgt->t : tgt->s, mask_n, ph, lane, stk, cap_c);
                    if (cnt == 0xFFFFFFFFu) {
                        skip_t = 1u;
                    } else if (ph == 0u) {
                        new_ks = cnt;
                    } else {
                        new_kt = cnt;
                    }
                }
                if (!skip_t) {
                    uint32_t new_E = tgt->w_s * new_ks + tgt->w_t * new_kt;
                    int32_t dE = (int32_t)new_E - (int32_t)cur_E;
                    if (dE <= 0) {
                        orb_accept = 1u;
                    } else {
                        uint32_t d_cl = (dE > 63) ? 63u : (uint32_t)dE;
                        uint32_t thr = (uint32_t)cb->exp_lut[temp_idx][d_cl];
                        if ((uint32_t)((step_draw >> 48) & 0xFFFFULL) < thr) orb_accept = 1u;
                    }
                }
            }
            if (orb_accept) {
                accept = 1u;
                cur_ks = new_ks;
                cur_kt = new_kt;
                cur_E = tgt->w_s * cur_ks + tgt->w_t * cur_kt;
            } else {
                if (lane == 0u) {
                    if (has_d2) toggle_ramsey_orbit_lane0(adj, n, orb_type, d2);
                    toggle_ramsey_orbit_lane0(adj, n, orb_type, d1);
                }
                __builtin_amdgcn_wave_barrier();
            }
        } else if (move_mode == 1u) {
            // Defect-Targeted 32-Lane 2-Edge Degree-Preserving Swap (`t <= 7`)
            uint64_t ld = sm64_mix(step_draw ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x52414D5357415035ULL);
            uint32_t def_cnt = (uint32_t)__builtin_popcountll(defect_mask);
            uint32_t u = (def_cnt > 0u && ((uint32_t)((ld >> 48) & 0xFFFFULL) < 45875u))
                       ? nth_set_bit64(defect_mask, mod_u32_small((uint32_t)(ld & 0xFFFFULL), def_cnt))
                       : mod_u32_small((uint32_t)(ld & 0xFFFFULL), n);
            uint64_t au = adj[u];
            uint64_t non_u = (~au) & mask_n & ~(1ULL << u);
            uint32_t du = (uint32_t)__builtin_popcountll(au);
            uint32_t nu_cnt = (uint32_t)__builtin_popcountll(non_u);

            uint32_t uvw_pack = 0u;
            int32_t delta_ks = 0, delta_kt = 0, dE = 1000000;
            uint64_t cand_key = 0xFFFFFFFFFFFFFFFFULL;

            if (du > 0u && nu_cnt > 0u) {
                uint32_t v = nth_set_bit64(au, mod_u32_small((uint32_t)((ld >> 16) & 0xFFFFULL), du));
                uint32_t w = nth_set_bit64(non_u, mod_u32_small((uint32_t)((ld >> 32) & 0xFFFFULL), nu_cnt));
                uvw_pack = (u & 0xFFu) | ((v & 0xFFu) << 8) | ((w & 0xFFu) << 16);
                uint32_t dv = (uint32_t)__builtin_popcountll(adj[v]);
                uint32_t dw = (uint32_t)__builtin_popcountll(adj[w]);
                if (dv > tgt->d_min && dw < tgt->d_max) {
                    uint64_t au2 = au ^ (1ULL << v);
                    uint32_t dks1 = (cur_ks == 0u) ? 0u : count_k_lds(adj, au & adj[v], tgt->s - 2u, mask_n, 0u, lane, stk);
                    uint32_t dks2 = count_k_lds(adj, au2 & adj[w], tgt->s - 2u, mask_n, 0u, lane, stk);
                    delta_ks = (int32_t)dks2 - (int32_t)dks1;
                    if (cur_kt == 0u) {
                        uint64_t cm = (~(au | adj[v])) & mask_n & ~(1ULL << u) & ~(1ULL << v) & ~(1ULL << w);
                        delta_kt = (int32_t)count_k_lds(adj, cm, tgt->t - 2u, mask_n, 1u, lane, stk);
                    } else {
                        uint32_t dkt1 = count_k_lds(adj, (~(au | adj[v])) & mask_n & ~(1ULL << u) & ~(1ULL << v), tgt->t - 2u, mask_n, 1u, lane, stk);
                        uint32_t dkt2 = count_k_lds(adj, (~(au2 | adj[w])) & mask_n & ~(1ULL << u) & ~(1ULL << w), tgt->t - 2u, mask_n, 1u, lane, stk);
                        delta_kt = (int32_t)dkt1 - (int32_t)dkt2;
                    }
                    dE = (int32_t)tgt->w_s * delta_ks + (int32_t)tgt->w_t * delta_kt;
                    uint32_t biased = (uint32_t)(dE + 1048576);
                    cand_key = ((uint64_t)biased << 32) | ((uint64_t)(sm64_mix(ld) >> 32) & 0xFFFFFFFFULL);
                }
            }

            uint64_t min_k = 0ULL;
            uint32_t win_l = 0u;
            w32_argmin_u64(cand_key, lane, min_k, win_l);
            evals += 32u;

            if (min_k != 0xFFFFFFFFFFFFFFFFULL) {
                uint32_t wpack = w32_bcast_u32(uvw_pack, win_l);
                uint32_t wu = wpack & 0xFFu;
                uint32_t wv = (wpack >> 8) & 0xFFu;
                uint32_t ww = (wpack >> 16) & 0xFFu;
                int32_t  wdks = (int32_t)w32_bcast_u32((uint32_t)delta_ks, win_l);
                int32_t  wdkt = (int32_t)w32_bcast_u32((uint32_t)delta_kt, win_l);
                int32_t  wdE  = (int32_t)w32_bcast_u32((uint32_t)dE, win_l);
                if (wdE <= 0) {
                    accept = 1u;
                } else {
                    uint32_t d_cl = (wdE > 63) ? 63u : (uint32_t)wdE;
                    uint32_t thr = (uint32_t)cb->exp_lut[temp_idx][d_cl];
                    if ((uint32_t)((step_draw >> 48) & 0xFFFFULL) < thr) accept = 1u;
                }
                if (accept) {
                    uint32_t th = meta36 & 0xFFFFu;
                    if (lane == 0u) {
                        adj[wu] ^= (1ULL << wv) | (1ULL << ww);
                        adj[wv] ^= (1ULL << wu);
                        adj[ww] ^= (1ULL << wu);
                        uint32_t a1 = (wu < wv) ? wu : wv;
                        uint32_t b1 = (wu < wv) ? wv : wu;
                        tabu[th & 15u] = (uint16_t)((a1 & 0xFFu) | ((b1 & 0xFFu) << 8));
                    }
                    __builtin_amdgcn_wave_barrier();
                    meta36 = (meta36 & 0xFFFF0000u) | ((th + 1u) & 0xFFFFu);
                    cur_ks = (uint32_t)((int32_t)cur_ks + wdks);
                    cur_kt = (uint32_t)((int32_t)cur_kt + wdkt);
                    cur_E = tgt->w_s * cur_ks + tgt->w_t * cur_kt;
                }
            }
        } else {
            // Defect-Targeted 32-Lane Steepest-32 Single-Edge Flip (70% defect_mask bias!)
            uint64_t ld = sm64_mix(step_draw ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x52414D4C414E4535ULL);
            uint32_t def_cnt = (uint32_t)__builtin_popcountll(defect_mask);
            uint32_t u = 0u, v = 1u, has_e = 0u, deg_ok = 0u, dks = 0u;
            uint32_t max_draw = (tgt->s == 3u && cur_ks == 0u) ? 3u : 1u;
            uint64_t pd = ld;
            #pragma clang loop unroll(disable)
            for (uint32_t tr = 0u; tr < max_draw; tr++) {
                uint32_t use_def = (def_cnt > 0u && ((uint32_t)((pd >> 48) & 0xFFFFULL) < 45875u)) ? 1u : 0u;
                uint32_t cu = use_def ? nth_set_bit64(defect_mask, mod_u32_small((uint32_t)(pd & 0xFFFFULL), def_cnt))
                                      : mod_u32_small((uint32_t)(pd & 0xFFFFULL), n);
                uint32_t cvr = mod_u32_small((uint32_t)((pd >> 16) & 0xFFFFULL), n - 1u);
                uint32_t cv = (cvr >= cu) ? (cvr + 1u) : cvr;
                if (cu > cv) { uint32_t tmp = cu; cu = cv; cv = tmp; }
                uint64_t au = adj[cu];
                uint64_t av = adj[cv];
                uint32_t he = (uint32_t)((au >> cv) & 1ULL);
                uint32_t du = (uint32_t)__builtin_popcountll(au);
                uint32_t dv = (uint32_t)__builtin_popcountll(av);
                uint32_t ok = he ? ((du > tgt->d_min && dv > tgt->d_min) ? 1u : 0u)
                                 : ((du < tgt->d_max && dv < tgt->d_max) ? 1u : 0u);
                u = cu; v = cv; has_e = he; deg_ok = ok;
                if (ok && tgt->s == 3u) {
                    dks = (uint32_t)__builtin_popcountll(au & av);
                    if (he || dks == 0u) break;
                } else if (ok) {
                    break;
                }
                pd = sm64_mix(pd ^ 0x9E3779B97F4A7C15ULL);
            }

            uint32_t dkt = 0u;
            int32_t dE = 1000000;
            uint64_t cand_key = 0xFFFFFFFFFFFFFFFFULL;
            if (deg_ok) {
                uint32_t tri_forbid = (tgt->s == 3u && cur_ks == 0u && !has_e && dks > 0u && (step_cnt & 15u) != 15u) ? 1u : 0u;
                if (!tri_forbid) {
                    uint32_t edge_code = (u & 0xFFu) | ((v & 0xFFu) << 8);
                    uint32_t is_tabu = 0u;
                    #pragma clang loop unroll(disable)
                    for (uint32_t tk = 0u; tk < 16u; tk++) {
                        if ((uint32_t)tabu[tk] == edge_code) is_tabu = 1u;
                    }
                    if (tgt->s > 3u) {
                        dks = (cur_ks == 0u && has_e) ? 0u : count_k_lds(adj, adj[u] & adj[v], tgt->s - 2u, mask_n, 0u, lane, stk);
                    }
                    dkt = (cur_kt == 0u && !has_e) ? 0u : count_k_lds(adj, (~(adj[u] | adj[v])) & mask_n & ~(1ULL << u) & ~(1ULL << v), tgt->t - 2u, mask_n, 1u, lane, stk);
                    dE = has_e ? ((int32_t)(tgt->w_t * dkt) - (int32_t)(tgt->w_s * dks))
                               : ((int32_t)(tgt->w_s * dks) - (int32_t)(tgt->w_t * dkt));
                    uint32_t new_E = (uint32_t)((int32_t)cur_E + dE);
                    uint32_t pen = (is_tabu && new_E >= best_E) ? 64u : 0u;
                    if (tgt->s == 3u && cur_ks <= 12u && !has_e && dks > 0u) pen += 32u * dks;
                    uint32_t biased = (uint32_t)(dE + 1048576) + pen;
                    cand_key = ((uint64_t)biased << 32) | ((uint64_t)(ld >> 32) & 0xFFFFFFFFULL);
                }
            }

            uint64_t min_k = 0ULL;
            uint32_t win_l = 0u;
            w32_argmin_u64(cand_key, lane, min_k, win_l);
            evals += 32u;

            if (min_k != 0xFFFFFFFFFFFFFFFFULL) {
                uint32_t uvhe = w32_bcast_u32((u & 0xFFu) | ((v & 0xFFu) << 8) | (has_e << 16), win_l);
                uint32_t wu = uvhe & 0xFFu;
                uint32_t wv = (uvhe >> 8) & 0xFFu;
                uint32_t whe = (uvhe >> 16) & 1u;
                uint32_t wdks = w32_bcast_u32(dks, win_l);
                uint32_t wdkt = w32_bcast_u32(dkt, win_l);
                int32_t  wdE = (int32_t)w32_bcast_u32((uint32_t)dE, win_l);
                if (wdE <= 0) {
                    accept = 1u;
                } else {
                    uint32_t d_cl = (wdE > 63) ? 63u : (uint32_t)wdE;
                    uint32_t thr = (uint32_t)cb->exp_lut[temp_idx][d_cl];
                    if ((uint32_t)((step_draw >> 48) & 0xFFFFULL) < thr) accept = 1u;
                }
                if (accept) {
                    uint32_t th = meta36 & 0xFFFFu;
                    if (lane == 0u) {
                        adj[wu] ^= (1ULL << wv);
                        adj[wv] ^= (1ULL << wu);
                        tabu[th & 15u] = (uint16_t)(uvhe & 0xFFFFu);
                    }
                    __builtin_amdgcn_wave_barrier();
                    meta36 = (meta36 & 0xFFFF0000u) | ((th + 1u) & 0xFFFFu);
                    if (whe) {
                        cur_ks -= wdks;
                        cur_kt += wdkt;
                    } else {
                        cur_ks += wdks;
                        cur_kt -= wdkt;
                    }
                    cur_E = tgt->w_s * cur_ks + tgt->w_t * cur_kt;
                }
            }
        }

        step_cnt += 1u;
        if (accept) {
            // Refresh defect_mask: exact O(n) every accepted move for s==3, every 16 steps for s>3!
            if (tgt->s == 3u) {
                defect_mask = (cur_ks > 0u) ? compute_defect_mask_s3_w32(adj, n, lane) : 0ULL;
            } else if ((step_cnt & 15u) == 0u) {
                defect_mask = compute_defect_mask_ge4_w32(adj, n, tgt->s, tgt->t, mask_n, cur_ks, cur_kt, lane, stk);
            }

            if (cur_E < best_E || cur_E == 0u) {
                uint32_t strictly_new = (cur_E < best_E) ? 1u : 0u;
                if (strictly_new) {
                    best_E = cur_E;
                    no_imp = 0u;
                }
                if (lane == 0u) {
                    ramsey_pack26_from_lds(adj, n, &slot->u64[40]);
                    slot->u64[38] = (uint64_t)cur_ks | ((uint64_t)cur_kt << 32);
                    slot->u64[39] = (uint64_t)step_cnt
                                  | ((uint64_t)(flags & 0xFFu) << 32)
                                  | ((uint64_t)((flags >> 8) & 15u) << 48);
                }
                __builtin_amdgcn_wave_barrier();
                uint32_t last_e = (meta36 >> 16) & 0xFFFFu;
                uint32_t cadence_ok = (last_e == 0xFFFFu || cur_E <= 32u || cur_E + 8u <= last_e) ? 1u : 0u;
                if (cur_E == 0u || (strictly_new && cur_E <= tgt->emit_thresh_E && cadence_ok)) {
                    hits += 1u;
                    emit_bits |= 1u;
                    meta36 = (meta36 & 0xFFFFu) | ((cur_E & 0xFFFFu) << 16);
                    if (cur_E == 0u) {
                        emit_bits |= 2u;
                        break;
                    }
                }
            } else {
                no_imp += 1u;
            }
        } else {
            no_imp += 1u;
        }
    }

    // Persist working graph to slot->u64[6..31] FIRST
    if (lane == 0u) {
        ramsey_pack26_from_lds(adj, n, &slot->u64[6]);
    }
    __builtin_amdgcn_wave_barrier();

    // ALWAYS emit from persistent `best_ut` (`slot->u64[40..65]`) - NEVER heated cur_adj!
    if (emit_bits & 1u) {
        ramsey_unpack26_to_lds(&slot->u64[40], n, lane, adj);
        if (lane == 0u) {
            uint32_t bks = (uint32_t)(slot->u64[38] & 0xFFFFFFFFULL);
            uint32_t bkt = (uint32_t)(slot->u64[38] >> 32);
            uint32_t bstep = (uint32_t)(slot->u64[39] & 0xFFFFFFFFULL);
            uint32_t bseed = (uint32_t)((slot->u64[39] >> 32) & 0xFFFFULL);
            uint32_t btemp = (uint32_t)((slot->u64[39] >> 48) & 0xFFFFULL);
            emit_ramsey_record_lane0(
                cfg, stats, out_records, warp_gid, tgt, bks, bkt, best_E,
                bstep, bseed, btemp, slot->u64[1], rng, &slot->u64[40], adj
            );
        }
        __builtin_amdgcn_wave_barrier();
    }

    // If E == 0 hit, reset warp cleanly to a diverse seed so calibration / open search keeps hunting!
    if (emit_bits & 2u) {
        uint32_t n_rs = (((flags >> 20) & 0xFFFu) + 1u) & 0xFFFu;
        uint32_t n_sd = ((flags & 0xFFu) + 1u + (uint32_t)(sm64_next(rng) & 3ULL)) & 7u;
        uint32_t n_tp = (((flags >> 8) & 15u) + 3u) & 15u;
        flags = (flags & 0x000FF000u) | n_sd | (n_tp << 8) | (n_rs << 20);
        const R5RamseySeed* sd = &cb->seeds[ridx][n_sd];
        cur_ks = sd->init_ks;
        cur_kt = sd->init_kt;
        cur_E  = sd->init_E;
        best_E = sd->init_E;
        defect_mask = sd->defect_mask;
        meta36 = (meta36 & 0xFFFFu) | (0xFFFFu << 16);
        no_imp = 0u;
        if (lane == 0u) {
            slot->u64[1] = rng;
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < R5_UT_WORDS; k++) {
                slot->u64[6u + k] = sd->upper_tri[k];
                slot->u64[40u + k] = sd->upper_tri[k];
            }
            slot->u64[38] = (uint64_t)sd->init_ks | ((uint64_t)sd->init_kt << 32);
            slot->u64[39] = (uint64_t)step_cnt | ((uint64_t)n_sd << 32) | ((uint64_t)n_tp << 48);
        }
        if (lane < 16u) tabu[lane] = 0u;
        __builtin_amdgcn_wave_barrier();
    }

    if (lane == 0u) {
        slot->u64[0] = rng;
        slot->u64[2] = (uint64_t)ridx | ((uint64_t)cur_ks << 32);
        slot->u64[3] = (uint64_t)cur_kt | ((uint64_t)cur_E << 32);
        slot->u64[4] = (uint64_t)best_E | ((uint64_t)step_cnt << 32);
        slot->u64[5] = (uint64_t)no_imp | ((uint64_t)flags << 32);
        #pragma clang loop unroll(disable)
        for (uint32_t q = 0u; q < 4u; q++) {
            uint64_t tw = (uint64_t)tabu[q * 4u + 0u]
                        | ((uint64_t)tabu[q * 4u + 1u] << 16)
                        | ((uint64_t)tabu[q * 4u + 2u] << 32)
                        | ((uint64_t)tabu[q * 4u + 3u] << 48);
            slot->u64[32u + q] = tw;
        }
        slot->u64[36] = (uint64_t)meta36 | ((uint64_t)clone_cnt << 32);
        uint64_t slo = 0ULL, shi = 0ULL;
        ramsey_hash_ut26(ridx, &slot->u64[6], slo, shi);
        slot->u64[37] = slo;
        slot->u64[66] = defect_mask;

        // Vote into 4-bank elite ring for future batches (associative deterministic atomicMin!)
        uint64_t vote_key = ((uint64_t)best_E << 32) | (uint64_t)(uint32_t)warp_gid;
        __atomic_fetch_min(&hdr->win_key[b_vote][ridx], vote_key, __ATOMIC_RELAXED);

        out_ev  = (uint64_t)evals;
        out_ht  = (uint64_t)hits;
        out_xlo = slo ^ ((uint64_t)best_E << 32);
        out_xhi = sm64_mix(rng ^ warp_gid ^ shi);
        out_ma  = (uint64_t)(1000000u - (best_E > 1000000u ? 1000000u : best_E));
    }
}

// ----------------------------------------------------------------------------
// Kernel 1: r2_init_state
// ----------------------------------------------------------------------------

KERNEL void r2_init_state(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats
) {
    uint32_t lid = __builtin_amdgcn_workitem_id_x();
    uint32_t wgid = __builtin_amdgcn_workgroup_id_x();
    uint64_t cfg_err = validate_cfg_and_const(const_buf, cfg);
    if (cfg_err != 0ULL) {
        if (wgid == 0u && lid == 0u) {
            __atomic_fetch_max(&stats->error_code, cfg_err, __ATOMIC_RELAXED);
        }
        return;
    }
    if (lid >= cfg->block_threads) return;

    const R5RamseyConstBuf* cb = reinterpret_cast<const R5RamseyConstBuf*>(const_buf);
    R5ArenaHeader* hdr = reinterpret_cast<R5ArenaHeader*>(state_arena);
    R5ArenaSlot* slots = reinterpret_cast<R5ArenaSlot*>(state_arena + ARENA_HEADER_BYTES);

    // Initialize 4-bank elite ring header once from seed_idx=0 of each target
    if (wgid == 0u && lid == 0u) {
        #pragma clang loop unroll(disable)
        for (uint32_t b = 0u; b < 4u; b++) {
            #pragma clang loop unroll(disable)
            for (uint32_t r = 0u; r < R5_N_TARGETS; r++) {
                hdr->win_key[b][r] = 0xFFFFFFFFFFFFFFFFULL;
                const R5RamseySeed* sd0 = &cb->seeds[r][0];
                R5EliteSnap* sn = &hdr->snap[b][r];
                #pragma clang loop unroll(disable)
                for (uint32_t k = 0u; k < R5_UT_WORDS; k++) sn->ut[k] = sd0->upper_tri[k];
                sn->ks = sd0->init_ks;
                sn->kt = sd0->init_kt;
                sn->E  = sd0->init_E;
                sn->valid = 1u;
                sn->pad[0] = 0ULL; sn->pad[1] = 0ULL; sn->pad[2] = 0ULL; sn->pad[3] = 0ULL;
            }
        }
    }

    uint32_t lane = lid & 31u;
    uint32_t warp_id = lid >> 5;
    uint32_t n_warps = cfg->block_threads >> 5;
    uint64_t warp_gid = (uint64_t)wgid * (uint64_t)n_warps + (uint64_t)warp_id;
    uint32_t ridx = sched_ramsey_ridx(wgid);

    R5ArenaSlot* slot = &slots[warp_gid];
    init_ramsey_warp(slot, cb, cfg->seed_u64, warp_gid, wgid, warp_id, ridx, lane);

    if (lane == 0u) {
        __atomic_fetch_add(&stats->evals_completed, 1ULL, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_lo, slot->u64[0], __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_hi, sm64_mix(slot->u64[2] ^ warp_gid), __ATOMIC_RELAXED);
    }
}

// ----------------------------------------------------------------------------
// Kernel 2: r2_step_batch (`16 waves/SIMD`, VGPR <= 96, ZERO Spills)
// ----------------------------------------------------------------------------

KERNEL __attribute__((amdgpu_waves_per_eu(16))) void r2_step_batch(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records
) {
    uint32_t lid = __builtin_amdgcn_workitem_id_x();
    uint32_t wgid = __builtin_amdgcn_workgroup_id_x();
    uint64_t cfg_err = validate_cfg_and_const(const_buf, cfg);
    if (cfg_err != 0ULL) {
        if (wgid == 0u && lid == 0u) {
            __atomic_fetch_max(&stats->error_code, cfg_err, __ATOMIC_RELAXED);
        }
        return;
    }
    if (lid >= cfg->block_threads) return;

    uint32_t lane = lid & 31u;
    uint32_t warp_id = lid >> 5;
    uint32_t n_warps = cfg->block_threads >> 5;
    uint64_t warp_gid = (uint64_t)wgid * (uint64_t)n_warps + (uint64_t)warp_id;

    const R5RamseyConstBuf* cb = reinterpret_cast<const R5RamseyConstBuf*>(const_buf);
    R5ArenaHeader* hdr = reinterpret_cast<R5ArenaHeader*>(state_arena);
    R5ArenaSlot* slots = reinterpret_cast<R5ArenaSlot*>(state_arena + ARENA_HEADER_BYTES);

    // 4-Bank Clear Phase: thread (0,0) clears `win_key[b_clr][0..5]` (idle bank!)
    if (wgid == 0u && lid == 0u) {
        uint32_t b_clr = (uint32_t)((cfg->batch_seq + 3ULL) & 3ULL);
        #pragma clang loop unroll(disable)
        for (uint32_t r = 0u; r < R5_N_TARGETS; r++) {
            hdr->win_key[b_clr][r] = 0xFFFFFFFFFFFFFFFFULL;
        }
    }

    uint64_t w_ev = 0ULL, w_ht = 0ULL, w_xlo = 0ULL, w_xhi = 0ULL, w_ma = 0ULL;
    uint32_t ridx = sched_ramsey_ridx(wgid);
    step_ramsey_warp(
        hdr, &slots[warp_gid], cb, cfg, stats, out_records,
        warp_gid, warp_id, ridx, lane, w_ev, w_ht, w_xlo, w_xhi, w_ma
    );

    // All warps done with `g_lds.a` -> barrier before writing aliased `g_lds.warp_red`!
    __builtin_amdgcn_s_barrier();
    if (lane == 0u) {
        g_lds.warp_red[warp_id][0] = w_ev;
        g_lds.warp_red[warp_id][1] = w_ht;
        g_lds.warp_red[warp_id][2] = w_xlo;
        g_lds.warp_red[warp_id][3] = w_xhi;
        g_lds.warp_red[warp_id][4] = w_ma;
        g_lds.warp_red[warp_id][5] = 0ULL;
        g_lds.warp_red[warp_id][6] = 0ULL;
    }
    __builtin_amdgcn_s_barrier();

    if (lid == 0u) {
        uint64_t ev = 0ULL, ht = 0ULL, xlo = 0ULL, xhi = 0ULL, ma = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t w = 0u; w < n_warps; w++) {
            ev  += g_lds.warp_red[w][0];
            ht  += g_lds.warp_red[w][1];
            xlo ^= g_lds.warp_red[w][2];
            xhi ^= g_lds.warp_red[w][3];
            if (g_lds.warp_red[w][4] > ma) ma = g_lds.warp_red[w][4];
        }
        __atomic_fetch_add(&stats->evals_completed, ev, __ATOMIC_RELAXED);
        __atomic_fetch_add(&stats->hits_total, ht, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_lo, xlo, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_hi, xhi, __ATOMIC_RELAXED);
        __atomic_fetch_max(&stats->metric_a, ma, __ATOMIC_RELAXED);
    }
}
