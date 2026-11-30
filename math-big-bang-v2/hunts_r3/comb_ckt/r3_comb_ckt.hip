// ============================================================================
// Round-4 Slot-2 Native Pure-Silicon GPU Harvester (`hunts_r3/comb_ckt`)
//   Sub-Track A (`kind_id = 1`, Even Blocks, 50%):
//     Open Classical Small Ramsey Number Lower Bounds (Radziszowski Rev. 18):
//       90% Wide-Gap Focus: R(4,7)>=50 (40%), R(4,6)>=37 (25%),
//       R(3,10)>=41 (12.5%), R(3,11)>=48 (12.5%); plus R(4,5)>=25 cal (5%),
//       R(5,5)>=44 (5%).
//       Round-4 Upgrades:
//         * 512-byte persistent warp slots with `best_ut[19]` + untouched
//           batch-1 seed baseline emit BEFORE hot SA (ZERO seed regression!).
//         * Unified 32-lane steepest-32 parallel evaluation across ALL 6
//           targets (including R(3,10) & R(3,11)!) + O(1) triangle-preserving
//           filtering/penalties for s=3.
//         * Exact 32-lane vertex-shared 2-edge swaps (delete (u,v) + add (u,w))
//           + symmetry-guided circulant & 2-block-circulant orbit flips.
//   Sub-Track B (`kind_id = 2`, Odd Blocks, 50%):
//     Cryptographic S-Box & Hard Boolean Function Circuit Minimization:
//       ALL 9/9 targets seeded with verified 0-error SLPs + batch-1 baselines:
//       * cidx=0, sub=0: AES 8x8 Linear Layers U(8->22), D(13->6), B(18->8)
//         True expanded-basis BP / RNBP / A1 / A2 with exact 64-bit `rep[ti]`,
//         bloom-accelerated exact d=0/1/2 checks, and 32-lane exhaustive pair scan.
//       * cidx=0, sub=1: AES 8x8 Full 113-Gate 32-lane persistent local-rewrite
//         + XOR tree re-association (all 32 lanes active, multi-batch persistent,
//         self-contained <=40-diff record packing!).
//       * cidx=1, sub=0..3: SKINNY-4 (13G/4A), PRESENT (18G/4A), PRINCE (24G/5A),
//         GF16-INV (20G/5A) with 32-lane steepest-descent + 2-gate peephole.
//       * cidx=2, sub=0..3: GF64-INV (71G/21A), EXACT_3_6 (15G/4A),
//         TH_3_6 (19G/5A), MOD3_0_6 (21G/5A) with ALL 32 lanes active!
//
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO FP/BF16, ZERO v_div, ZERO scratch spills,
// VGPR <= 96, LDS <= 32,768 B, 100% bit-exact deterministic CPU replay!
// ============================================================================

#include "../../hunts_r2/native/r2_abi.h"

#define DEV static inline __attribute__((device))
#define DEV_INLINE static inline __attribute__((device, always_inline))
#define SHARED __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(64, 256)))

// ----------------------------------------------------------------------------
// Constant Buffer Layout (`14,272 B` exact, version 2, matches build_const)
// ----------------------------------------------------------------------------

static constexpr uint64_t R3_COMB_CONST_MAGIC       = 0x5233434F4D424301ULL;
static constexpr uint32_t R3_COMB_CONST_VERSION     = 2u;
static constexpr uint64_t R3_COMB_CONST_TOTAL_BYTES = 14272ULL;

static constexpr uint32_t R3_HUNT_ID_COMB           = 3u;
static constexpr uint32_t R3_KIND_RAMSEY            = 1u;
static constexpr uint32_t R3_KIND_SBOX              = 2u;

static constexpr uint32_t OP_XOR                    = 0u;
static constexpr uint32_t OP_AND                    = 1u;
static constexpr uint32_t OP_XNOR                   = 2u;

static constexpr uint32_t MAX_WARPS_PER_BLK         = 8u;
static constexpr uint32_t MAX_EMIT_PER_BATCH        = 64u;
static constexpr uint32_t ARENA_SLOT_BYTES          = 512u;

static constexpr uint64_t ERR_BAD_MAGIC             = 1ULL;
static constexpr uint64_t ERR_BAD_HUNT_ID           = 2ULL;
static constexpr uint64_t ERR_BAD_ARENA             = 3ULL;
static constexpr uint64_t ERR_BAD_CONST             = 4ULL;
static constexpr uint64_t ERR_BAD_BLOCK             = 5ULL;

struct R3CombConstHeader {
    uint64_t magic;
    uint32_t version;
    uint32_t n_ramsey_targets;
    uint32_t n_ramsey_seeds;
    uint32_t n_temp_levels;
    uint32_t n_aes_gates;
    uint32_t n_aes_ands;
    uint32_t n_sbox4_targets;
    uint32_t n_sbox6_targets;
    uint64_t total_bytes;
    uint64_t reserved[2];
};

struct R3RamseyTarget {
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

struct R3RamseySeed {
    uint64_t upper_tri[19];
    uint32_t init_ks;
    uint32_t init_kt;
    uint32_t init_E;
    uint32_t seed_kind;
    uint64_t reserved[3];
};

struct R3AesConst {
    uint64_t target_tt[8][4];
    uint16_t seed_gates[128];
    uint8_t  seed_out_wires[8];
    uint8_t  seed_n_gates;
    uint8_t  seed_n_and;
    uint8_t  u_n_gates;
    uint8_t  d_n_gates;
    uint8_t  b_n_gates;
    uint8_t  pad_a[3];
    uint32_t u_targets[22];
    uint32_t d_targets[6];
    uint32_t b_targets[8];
    uint32_t pad_b[2];
    uint32_t reserved[86];
};

struct R3Sbox4Target {
    uint32_t sub_id;
    uint32_t n_in;
    uint32_t n_out;
    uint32_t has_seed;
    uint32_t seed_n_gates;
    uint32_t seed_n_and;
    uint32_t record_and;
    uint32_t record_gates;
    uint16_t target_tt[4];
    uint8_t  seed_out_wires[4];
    uint8_t  pad_o[4];
    uint16_t seed_gates[24];
};

struct R3Sbox6Target {
    uint32_t sub_id;
    uint32_t n_in;
    uint32_t n_out;
    uint32_t has_seed;
    uint32_t seed_n_gates;
    uint32_t seed_n_and;
    uint32_t record_and;
    uint32_t record_gates;
    uint64_t target_tt[6];
    uint8_t  seed_out_wires[8];
    uint16_t seed_gates[80];
    uint64_t reserved[5];
};

struct R3CombConstBuf {
    R3CombConstHeader hdr;
    uint16_t          exp_lut[16][64];
    R3RamseyTarget    ramsey_targets[6];
    R3RamseySeed      ramsey_seeds[6][8];
    R3AesConst        aes;
    R3Sbox4Target     sbox4[4];
    R3Sbox6Target     sbox6[4];
};

static_assert(sizeof(R3CombConstHeader) == 64u, "R3CombConstHeader must be 64 B");
static_assert(sizeof(R3RamseyTarget) == 64u, "R3RamseyTarget must be 64 B");
static_assert(sizeof(R3RamseySeed) == 192u, "R3RamseySeed must be 192 B");
static_assert(sizeof(R3AesConst) == 1024u, "R3AesConst must be 1024 B");
static_assert(sizeof(R3Sbox4Target) == 96u, "R3Sbox4Target must be 96 B");
static_assert(sizeof(R3Sbox6Target) == 288u, "R3Sbox6Target must be 288 B");
static_assert(sizeof(R3CombConstBuf) == R3_COMB_CONST_TOTAL_BYTES, "R3CombConstBuf size mismatch");

// ----------------------------------------------------------------------------
// Persistent 512-Byte Warp Arena Slot (1 slot per Wave32 warp; 8 MiB @ 2048 blk)
// ----------------------------------------------------------------------------

struct alignas(64) R3ArenaSlot {
    uint64_t u64[64];
};

static_assert(sizeof(R3ArenaSlot) == ARENA_SLOT_BYTES, "R3ArenaSlot must be 512 B");

// ----------------------------------------------------------------------------
// Shared LDS Union (`16,192 B <= 16,384 B` -> 16 waves/SIMD, ZERO Spills!)
// ----------------------------------------------------------------------------

struct R3LdsRamsey {
    uint64_t adj[MAX_WARPS_PER_BLK][50];
    uint64_t stk[MAX_WARPS_PER_BLK][6][32];
    uint16_t tabu[MAX_WARPS_PER_BLK][16];
};

struct R3LdsSboxLin {
    uint32_t base[MAX_WARPS_PER_BLK][64];
    uint16_t gates[MAX_WARPS_PER_BLK][48];
    uint8_t  dist[MAX_WARPS_PER_BLK][32];
    uint64_t rep[MAX_WARPS_PER_BLK][24];
    uint64_t bloom[MAX_WARPS_PER_BLK][8];
};

struct R3LdsSbox {
    union {
        uint64_t wbuf[MAX_WARPS_PER_BLK][6][32]; // 12,288 B unified 32-lane scratchpad
        uint64_t wires1[MAX_WARPS_PER_BLK][128]; //  8,192 B exact 64-bit chunk wire eval
        R3LdsSboxLin lin;                        //  5,120 B exact BP/RNBP/A1/A2 linear state
    } scratch;
    uint16_t gates[MAX_WARPS_PER_BLK][128];
    uint8_t  out_w[MAX_WARPS_PER_BLK][8];
};

struct R3BlockLds {
    union {
        R3LdsRamsey a;
        R3LdsSbox   b;
    } u;
    uint64_t warp_red[MAX_WARPS_PER_BLK][7]; // evals, hits, xlo, xhi, met_a, met_b, err
};

static_assert(sizeof(R3BlockLds) <= 16384u, "R3BlockLds must fit in 16 KiB LDS for 16 waves/SIMD");

static SHARED R3BlockLds g_lds;

// ----------------------------------------------------------------------------
// Pure-Integer PRNG, Zero-Division Modulo & Wave32 Shuffle Helpers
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

// Return bit index of the k-th set bit (0-indexed) in nonzero 64-bit mask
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

DEV uint32_t claim_out_slot(uint64_t* counter_ptr, uint32_t max_out, uint32_t is_priority) {
    uint32_t soft = is_priority ? MAX_EMIT_PER_BATCH : 16u;
    uint32_t cap = (max_out < soft) ? max_out : soft;
    uint64_t cur = __atomic_load_n(counter_ptr, __ATOMIC_RELAXED);
    while (cur < (uint64_t)cap) {
        uint64_t desired = cur + 1ULL;
        if (__atomic_compare_exchange_n(counter_ptr, &cur, desired, true, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
            return (uint32_t)cur;
        }
    }
    return max_out;
}

DEV uint64_t validate_cfg_and_const(const uint8_t* const_buf, const R2DispatchConfig* cfg) {
    if (cfg == nullptr || cfg->abi_magic != R2_ABI_MAGIC) return ERR_BAD_MAGIC;
    if (cfg->hunt_id != R3_HUNT_ID_COMB) return ERR_BAD_HUNT_ID;
    if (cfg->block_threads < 32u || cfg->block_threads > 256u || (cfg->block_threads & 31u) != 0u) return ERR_BAD_BLOCK;
    uint64_t total_warps = (uint64_t)cfg->grid_blocks * (uint64_t)(cfg->block_threads >> 5);
    if (total_warps == 0ULL || cfg->arena_bytes < total_warps * (uint64_t)ARENA_SLOT_BYTES) return ERR_BAD_ARENA;
    if (const_buf == nullptr || cfg->const_bytes != R3_COMB_CONST_TOTAL_BYTES) return ERR_BAD_CONST;
    const R3CombConstHeader* h = reinterpret_cast<const R3CombConstHeader*>(const_buf);
    if (h->magic != R3_COMB_CONST_MAGIC || h->version != R3_COMB_CONST_VERSION || h->total_bytes != R3_COMB_CONST_TOTAL_BYTES) {
        return ERR_BAD_CONST;
    }
    return 0ULL;
}

// Round-4 Wide-Gap Ramsey Schedule (period 40):
//   First 6 even blocks (wg_a=0..5) hit ALL 6 targets 0..5.
//   Exact 40-slot distribution:
//     R(4,7)>=50 [ridx=4]: 16/40 = 40.0%
//     R(4,6)>=37 [ridx=1]: 10/40 = 25.0%
//     R(3,10)>=41 [ridx=3]: 5/40 = 12.5%
//     R(3,11)>=48 [ridx=5]: 5/40 = 12.5%
//     R(4,5)>=25 [ridx=0]:  2/40 =  5.0%
//     R(5,5)>=44 [ridx=2]:  2/40 =  5.0%
DEV uint32_t sched_ramsey_ridx(uint32_t wg_a) {
    uint32_t m = mod_u32_small(wg_a, 40u);
    if (m < 6u) return m;
    if (m == 38u) return 0u;
    if (m == 39u) return 2u;
    // Remaining 32 slots (m = 6..37): 15x(4), 9x(1), 4x(3), 4x(5)
    uint32_t k = m - 6u; // 0..31
    if (k < 15u) return 4u;
    if (k < 24u) return 1u;
    if (k < 28u) return 3u;
    return 5u;
}

// Round-4 S-Box Schedule:
//   First 10 odd blocks (wg_b=0..9) cover ALL 10 modes (including ALL 9/9 S-Box targets!):
//     0:(0,0) AES-Lin, 1:(0,1) AES-Full, 2..5:(1,0..3) SBox4, 6..9:(2,0..3) SBox6
//   For wg_b >= 10, period-16 cycle: 5x(0,0), 3x(0,1), 4x(1,0..3), 4x(2,0..3)
DEV void sched_sbox_target(uint32_t wg_b, uint32_t& cidx, uint32_t& sub_id) {
    if (wg_b < 10u) {
        if (wg_b == 0u)      { cidx = 0u; sub_id = 0u; }
        else if (wg_b == 1u) { cidx = 0u; sub_id = 1u; }
        else if (wg_b < 6u)  { cidx = 1u; sub_id = wg_b - 2u; }
        else                 { cidx = 2u; sub_id = wg_b - 6u; }
        return;
    }
    uint32_t m = (wg_b - 10u) & 15u;
    if (m < 5u)      { cidx = 0u; sub_id = 0u; }
    else if (m < 8u) { cidx = 0u; sub_id = 1u; }
    else if (m < 12u){ cidx = 1u; sub_id = m - 8u; }
    else             { cidx = 2u; sub_id = m - 12u; }
}

// ============================================================================
// SUB-TRACK A (`kind_id = 1`): Ramsey Bitmask Clique-Delta & Packing Helpers
// ============================================================================

DEV void ramsey_unpack_to_lds(const uint64_t* ut19, uint32_t n, uint32_t lane, uint64_t* adj) {
    if (lane < 50u) adj[lane] = 0ULL;
    if (lane + 32u < 50u) adj[lane + 32u] = 0ULL;
    __builtin_amdgcn_wave_barrier();
    if (lane == 0u) {
        uint32_t bit_idx = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < n; i++) {
            uint64_t row_i = adj[i];
            #pragma clang loop unroll(disable)
            for (uint32_t j = i + 1u; j < n; j++) {
                uint64_t w = ut19[bit_idx >> 6];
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

DEV void ramsey_pack_from_lds(const uint64_t* adj, uint32_t n, uint64_t* ut19) {
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 19u; k++) ut19[k] = 0ULL;
    uint32_t bit_idx = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n; i++) {
        uint64_t row_i = adj[i];
        #pragma clang loop unroll(disable)
        for (uint32_t j = i + 1u; j < n; j++) {
            if ((row_i >> j) & 1ULL) {
                ut19[bit_idx >> 6] |= (1ULL << (bit_idx & 63u));
            }
            bit_idx += 1u;
        }
    }
}

DEV void ramsey_hash_ut(uint32_t ridx, const uint64_t* ut19, uint64_t& slo, uint64_t& shi) {
    uint64_t h0 = 0x52414D5345593031ULL ^ ((uint64_t)ridx << 48);
    uint64_t h1 = 0x9E3779B97F4A7C15ULL ^ ((uint64_t)ridx * 0xBF58476D1CE4E5B9ULL);
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 19u; k++) {
        h0 = sm64_mix(h0 ^ ut19[k] ^ ((uint64_t)k << 56));
        h1 = sm64_mix(h1 + ut19[k] + 0x517CC1B727220A95ULL);
    }
    slo = h0;
    shi = h1;
}

DEV uint64_t get_nbr_mask(const uint64_t* adj, uint32_t v, uint64_t mask_n, uint32_t is_comp) {
    uint64_t a = adj[v];
    return is_comp ? ((~a) & mask_n & ~(1ULL << v)) : a;
}

// Unified exact zero-spill bitmask clique counter for rem in {1..9}
// using per-lane LDS stack `stk_warp[0..5][lane]` (base case cur_rem == 3 -> rem<=8 fits sp<=5;
// for rem == 9, peels one outer vertex into rem == 8 so stk[6][32] fits in 16 KiB LDS!).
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

// Capped exact DFS counter for orbit-flip evaluation (`rem in {2..6}`, deterministic per-lane budget!)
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

// 32-lane parallel capped exact full-graph K_k counter for orbit flips (`k <= 7` strictly!)
// Returns 0xFFFFFFFFu if any lane hits the deterministic 8192-iter or `max_cnt` abort cap.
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

// Toggle a cyclic/circulant OR 2-block-circulant orbit on lane 0 (involution: calling twice restores exact graph!)
DEV void toggle_ramsey_orbit_lane0(uint64_t* adj, uint32_t n, uint32_t orb_type, uint32_t d) {
    if (orb_type == 0u) {
        // Circulant orbit: edges (i, (i + d) % n)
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
            // 2-block-circulant intra-block 0
            uint32_t lim = (2u * d == m) ? d : m;
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < lim; i++) {
                uint32_t j = i + d;
                if (j >= m) j -= m;
                adj[i] ^= (1ULL << j);
                adj[j] ^= (1ULL << i);
            }
        } else if (orb_type == 2u) {
            // 2-block-circulant intra-block 1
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
            // 2-block-circulant cross-block orbit: (i, m + ((i + d) % m))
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

DEV void emit_ramsey_record(
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t work_id,
    const R3RamseyTarget* tgt,
    uint32_t cur_ks,
    uint32_t cur_kt,
    uint32_t cur_E,
    uint32_t step_cnt,
    uint32_t seed_idx,
    uint32_t temp_idx,
    uint64_t init_rng,
    uint64_t cur_rng,
    const uint64_t* adj
) {
    if (out_records == nullptr || cfg->max_out_records == 0u) return;
    uint32_t is_prio = (cur_E == 0u || cfg->batch_seq == 1ULL) ? 1u : 0u;
    uint32_t os = claim_out_slot(&stats->records_emitted, cfg->max_out_records, is_prio);
    if (os >= cfg->max_out_records) return;

    R2CandidateRecord* r = &out_records[os];
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 19u; k++) r->payload_u64[4u + k] = 0ULL;
    uint32_t n = tgt->n;
    uint32_t bit_idx = 0u;
    uint32_t edge_cnt = 0u;
    uint32_t min_deg = 255u;
    uint32_t max_deg = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n; i++) {
        uint64_t row_i = adj[i];
        uint32_t di = (uint32_t)__builtin_popcountll(row_i);
        if (di < min_deg) min_deg = di;
        if (di > max_deg) max_deg = di;
        #pragma clang loop unroll(disable)
        for (uint32_t j = i + 1u; j < n; j++) {
            if ((row_i >> j) & 1ULL) {
                r->payload_u64[4u + (bit_idx >> 6)] |= (1ULL << (bit_idx & 63u));
                edge_cnt += 1u;
            }
            bit_idx += 1u;
        }
    }
    uint64_t slo = 0ULL, shi = 0ULL;
    ramsey_hash_ut(tgt->ridx, &r->payload_u64[4], slo, shi);

    r->seed_u64 = cfg->seed_u64;
    r->batch_seq = cfg->batch_seq;
    r->work_id = work_id;
    r->hunt_id = R3_HUNT_ID_COMB;
    r->kind_id = R3_KIND_RAMSEY;
    uint32_t clamped_E = (cur_E > 1000000u) ? 1000000u : cur_E;
    r->score_q16 = (int64_t)((uint64_t)(1000000u - clamped_E) << 16);
    r->secondary_metric = (int64_t)cur_E;
    r->sig_lo = slo;
    r->sig_hi = shi;
    r->payload_u64[0] = (uint64_t)tgt->ridx
                      | ((uint64_t)tgt->n << 8)
                      | ((uint64_t)tgt->s << 16)
                      | ((uint64_t)tgt->t << 24)
                      | ((uint64_t)(cur_ks & 0xFFFFu) << 32)
                      | ((uint64_t)(cur_kt & 0xFFFFu) << 48);
    r->payload_u64[1] = (uint64_t)step_cnt
                      | ((uint64_t)(seed_idx & 0xFFFFu) << 32)
                      | ((uint64_t)(temp_idx & 0xFFu) << 48)
                      | ((uint64_t)(tgt->w_s & 0xFu) << 56)
                      | ((uint64_t)(tgt->w_t & 0xFu) << 60);
    r->payload_u64[2] = init_rng;
    r->payload_u64[3] = cur_rng;
    r->payload_u64[23] = (uint64_t)cur_E
                       | ((uint64_t)(edge_cnt & 0xFFFFu) << 32)
                       | ((uint64_t)(min_deg & 0xFFu) << 48)
                       | ((uint64_t)(max_deg & 0xFFu) << 56);
}

DEV void init_ramsey_warp(
    R3ArenaSlot* slot,
    const R3CombConstBuf* cb,
    uint64_t seed_u64,
    uint64_t warp_gid,
    uint32_t wg_a,
    uint32_t warp_id,
    uint32_t ridx,
    uint32_t lane
) {
    if (lane != 0u) return;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 64u; k++) slot->u64[k] = 0ULL;

    uint64_t rng = sm64_mix(seed_u64 ^ 0x52414D335F494E49ULL ^ (warp_gid * 0x9E3779B97F4A7C15ULL));
    uint64_t d0 = sm64_next(rng);
    uint64_t d1 = sm64_next(rng);
    uint32_t is_base = (wg_a < 6u && warp_id == 0u) ? 1u : 0u;
    // Designated baseline warp starts at seed_idx=0 (exact min_seed_E!)
    uint32_t seed_idx = is_base ? 0u : (uint32_t)(d0 & 7ULL);
    uint32_t temp_idx = (uint32_t)((warp_gid ^ (d1 >> 16)) & 15ULL);
    uint32_t walker_mode = (warp_id >= 6u) ? 1u : 0u; // 25% orbit-flip + polish warps
    const R3RamseySeed* sd = &cb->ramsey_seeds[ridx][seed_idx];

    slot->u64[0] = rng;
    slot->u64[1] = rng;
    slot->u64[2] = (uint64_t)ridx | ((uint64_t)sd->init_ks << 32);
    slot->u64[3] = (uint64_t)sd->init_kt | ((uint64_t)sd->init_E << 32);
    slot->u64[4] = (uint64_t)sd->init_E | (0ULL << 32); // best_E, step_cnt=0
    uint32_t flags = (seed_idx & 0xFFu)
                   | ((temp_idx & 0xFu) << 8)
                   | ((walker_mode & 0x3u) << 12)
                   | ((is_base & 1u) << 16); // bit 16 = need_base_emit
    slot->u64[5] = 0ULL | ((uint64_t)flags << 32);
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 19u; k++) {
        slot->u64[6u + k] = sd->upper_tri[k];
        slot->u64[32u + k] = sd->upper_tri[k]; // Persistent best_ut!
    }
    slot->u64[29] = (0ULL) | (0xFFFFULL << 16); // tabu_head=0, last_emit_E=0xFFFF
    uint64_t slo = 0ULL, shi = 0ULL;
    ramsey_hash_ut(ridx, &slot->u64[6], slo, shi);
    slot->u64[30] = slo;
    slot->u64[31] = (uint64_t)sd->init_ks | ((uint64_t)sd->init_kt << 32); // best_ks, best_kt
    slot->u64[51] = 0ULL | ((uint64_t)seed_idx << 32) | ((uint64_t)temp_idx << 48); // best_step, best_seed, best_temp
}

DEV void step_ramsey_warp(
    R3ArenaSlot* slot,
    const R3CombConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint32_t wid_p = pin_u32(warp_id);
    uint32_t ridx = (uint32_t)(slot->u64[2] & 0xFFFFFFFFULL);
    const R3RamseyTarget* tgt = &cb->ramsey_targets[ridx];
    uint32_t n = tgt->n;
    uint64_t mask_n = tgt->mask_n;

    uint64_t* adj = g_lds.u.a.adj[wid_p];
    uint16_t* tabu = g_lds.u.a.tabu[wid_p];
    uint64_t (*stk)[32] = g_lds.u.a.stk[wid_p];

    ramsey_unpack_to_lds(&slot->u64[6], n, lane, adj);
    if (lane < 16u) {
        uint64_t tw = slot->u64[25u + (lane >> 2)];
        tabu[lane] = (uint16_t)((tw >> ((lane & 3u) << 4)) & 0xFFFFu);
    }
    __builtin_amdgcn_wave_barrier();

    uint64_t rng = slot->u64[0];
    uint32_t cur_ks = (uint32_t)(slot->u64[2] >> 32);
    uint32_t cur_kt = (uint32_t)(slot->u64[3] & 0xFFFFFFFFULL);
    uint32_t cur_E  = (uint32_t)(slot->u64[3] >> 32);
    uint32_t best_E = (uint32_t)(slot->u64[4] & 0xFFFFFFFFULL);
    uint32_t step_cnt = (uint32_t)(slot->u64[4] >> 32);
    uint32_t no_imp = (uint32_t)(slot->u64[5] & 0xFFFFFFFFULL);
    uint32_t flags = (uint32_t)(slot->u64[5] >> 32);
    uint32_t meta29 = (uint32_t)(slot->u64[29] & 0xFFFFFFFFULL); // lo16=tabu_head, hi16=last_emit_E

    uint32_t evals = 0u;
    uint32_t hits = 0u;
    uint32_t emit_bits = 0u; // bit0=do_emit, bit1=hit_zero

    uint32_t n_steps = cfg->inner_iters * tgt->steps_per_iter;
    // Fix Batch-1 Heat-Before-Emit Bug: designated baseline warps (1 per ridx=0..5)
    // emit exact untouched min_seed_E graph cleanly BEFORE any hot SA runs!
    if (cfg->batch_seq == 1ULL && ((flags >> 16) & 1u) == 1u) {
        flags &= ~(1u << 16);
        emit_bits = 1u;
        n_steps = 0u;
    }

    #pragma clang loop unroll(disable)
    for (uint32_t st = 0u; st < n_steps; st++) {
        uint64_t step_draw = sm64_next(rng);
        uint32_t accept = 0u;
        uint32_t temp_idx = (flags >> 8) & 15u;
        uint32_t walker_mode = (flags >> 12) & 3u;
        uint32_t move_mode = 0u;

        // Gate orbit-flip (`move_mode = 2`, firing at step_cnt & 31 == 15) and 2-edge swap
        // (`move_mode = 1`) strictly to `tgt->t <= 7u` so R(3,10)/R(3,11) never trigger
        // unbounded high-t complement DFS and stay blazingly fast on 32-lane single flips!
        if (tgt->t <= 7u && walker_mode == 1u && (step_cnt & 31u) == 15u) {
            move_mode = 2u;
        } else if (tgt->t <= 7u && (step_cnt & 3u) == 3u) {
            move_mode = 1u;
        }

        if (move_mode == 2u) {
            // Symmetry-guided circulant / 2-block-circulant orbit flip (or 2-orbit swap!)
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
            // Exact 32-lane vertex-shared 2-edge swap: delete edge (u, v) + add non-edge (u, w)
            // Sequential phase evaluation keeps live VGPRs minimal!
            uint64_t ld = sm64_mix(step_draw ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x52414D5357415032ULL);
            uint32_t u = mod_u32_small((uint32_t)(ld & 0xFFFFULL), n);
            uint64_t au = adj[u];
            uint64_t non_u = (~au) & mask_n & ~(1ULL << u);
            uint32_t du = (uint32_t)__builtin_popcountll(au);
            uint32_t nu_cnt = (uint32_t)__builtin_popcountll(non_u);

            uint32_t uvw_pack = 0u;
            int32_t  delta_ks = 0, delta_kt = 0, dE = 1000000;
            uint64_t cand_key = 0xFFFFFFFFFFFFFFFFULL;

            if (du > 0u && nu_cnt > 0u) {
                uint32_t v = nth_set_bit64(au, mod_u32_small((uint32_t)((ld >> 16) & 0xFFFFULL), du));
                uint32_t w = nth_set_bit64(non_u, mod_u32_small((uint32_t)((ld >> 32) & 0xFFFFULL), nu_cnt));
                uvw_pack = (u & 0xFFu) | ((v & 0xFFu) << 8) | ((w & 0xFFu) << 16);
                uint32_t dv = (uint32_t)__builtin_popcountll(adj[v]);
                uint32_t dw = (uint32_t)__builtin_popcountll(adj[w]);
                if (dv > tgt->d_min && dw < tgt->d_max) {
                    uint64_t au2 = au ^ (1ULL << v);
                    uint32_t dks1 = 0u, dks2 = 0u;
                    if (tgt->s == 3u) {
                        dks1 = (uint32_t)__builtin_popcountll(au & adj[v]);
                        dks2 = (uint32_t)__builtin_popcountll(au2 & adj[w]);
                    } else {
                        dks1 = count_k_lds(adj, au & adj[v], tgt->s - 2u, mask_n, 0u, lane, stk);
                        dks2 = count_k_lds(adj, au2 & adj[w], tgt->s - 2u, mask_n, 0u, lane, stk);
                    }
                    delta_ks = (int32_t)dks2 - (int32_t)dks1;
                    uint32_t tri_forbid = (tgt->s == 3u && cur_ks == 0u && delta_ks > 0 && (step_cnt & 15u) != 15u) ? 1u : 0u;
                    if (!tri_forbid) {
                        uint32_t dkt1 = count_k_lds(adj, (~(au | adj[v])) & mask_n & ~(1ULL << u) & ~(1ULL << v), tgt->t - 2u, mask_n, 1u, lane, stk);
                        uint32_t dkt2 = count_k_lds(adj, (~(au2 | adj[w])) & mask_n & ~(1ULL << u) & ~(1ULL << w), tgt->t - 2u, mask_n, 1u, lane, stk);
                        delta_kt = (int32_t)dkt1 - (int32_t)dkt2;
                        dE = (int32_t)tgt->w_s * delta_ks + (int32_t)tgt->w_t * delta_kt;
                        uint32_t pen = (tgt->s == 3u && cur_ks <= 8u && delta_ks > 0) ? (32u * (uint32_t)delta_ks) : 0u;
                        uint32_t biased = (uint32_t)(dE + 1048576) + pen;
                        cand_key = ((uint64_t)biased << 32) | ((uint64_t)(sm64_mix(ld) >> 32) & 0xFFFFFFFFULL);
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
                    uint32_t th = meta29 & 0xFFFFu;
                    if (lane == 0u) {
                        adj[wu] ^= (1ULL << wv) | (1ULL << ww);
                        adj[wv] ^= (1ULL << wu);
                        adj[ww] ^= (1ULL << wu);
                        uint32_t a1 = (wu < wv) ? wu : wv;
                        uint32_t b1 = (wu < wv) ? wv : wu;
                        tabu[th & 15u] = (uint16_t)((a1 & 0xFFu) | ((b1 & 0xFFu) << 8));
                    }
                    __builtin_amdgcn_wave_barrier();
                    meta29 = (meta29 & 0xFFFF0000u) | ((th + 1u) & 0xFFFFu);
                    cur_ks = (uint32_t)((int32_t)cur_ks + wdks);
                    cur_kt = (uint32_t)((int32_t)cur_kt + wdkt);
                    cur_E = tgt->w_s * cur_ks + tgt->w_t * cur_kt;
                }
            }
        } else {
            // Unified 32-lane steepest-32 single-edge flip (ALL 6 targets including R(3,10) & R(3,11)!)
            uint64_t ld = sm64_mix(step_draw ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x52414D4C414E4531ULL);
            uint32_t u = 0u, v = 1u, has_e = 0u, deg_ok = 0u, dks = 0u;
            uint32_t max_draw = (tgt->s == 3u && cur_ks == 0u) ? 3u : 1u;
            uint64_t pd = ld;
            #pragma clang loop unroll(disable)
            for (uint32_t tr = 0u; tr < max_draw; tr++) {
                uint32_t cu = mod_u32_small((uint32_t)(pd & 0xFFFFULL), n);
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
            int32_t  dE = 1000000;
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
                        dks = count_k_lds(adj, adj[u] & adj[v], tgt->s - 2u, mask_n, 0u, lane, stk);
                    }
                    dkt = count_k_lds(adj, (~(adj[u] | adj[v])) & mask_n & ~(1ULL << u) & ~(1ULL << v), tgt->t - 2u, mask_n, 1u, lane, stk);
                    dE = has_e ? ((int32_t)(tgt->w_t * dkt) - (int32_t)(tgt->w_s * dks))
                               : ((int32_t)(tgt->w_s * dks) - (int32_t)(tgt->w_t * dkt));
                    uint32_t new_E = (uint32_t)((int32_t)cur_E + dE);
                    uint32_t pen = (is_tabu && new_E >= best_E) ? 64u : 0u;
                    if (tgt->s == 3u && cur_ks <= 8u && !has_e && dks > 0u) pen += 32u * dks;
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
                    uint32_t th = meta29 & 0xFFFFu;
                    if (lane == 0u) {
                        adj[wu] ^= (1ULL << wv);
                        adj[wv] ^= (1ULL << wu);
                        tabu[th & 15u] = (uint16_t)(uvhe & 0xFFFFu);
                    }
                    __builtin_amdgcn_wave_barrier();
                    meta29 = (meta29 & 0xFFFF0000u) | ((th + 1u) & 0xFFFFu);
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
            if (cur_E < best_E || cur_E == 0u) {
                uint32_t strictly_new = (cur_E < best_E) ? 1u : 0u;
                if (strictly_new) {
                    best_E = cur_E;
                    no_imp = 0u;
                }
                if (lane == 0u) {
                    ramsey_pack_from_lds(adj, n, &slot->u64[32]);
                    slot->u64[31] = (uint64_t)cur_ks | ((uint64_t)cur_kt << 32);
                    slot->u64[51] = (uint64_t)step_cnt
                                  | ((uint64_t)(flags & 0xFFu) << 32)
                                  | ((uint64_t)((flags >> 8) & 15u) << 48);
                }
                __builtin_amdgcn_wave_barrier();
                uint32_t last_e = (meta29 >> 16) & 0xFFFFu;
                uint32_t cadence_ok = (last_e == 0xFFFFu || cur_E <= 32u || cur_E + 8u <= last_e) ? 1u : 0u;
                if (cur_E == 0u || (strictly_new && cur_E <= tgt->emit_thresh_E && cadence_ok)) {
                    hits += 1u;
                    emit_bits |= 1u;
                    meta29 = (meta29 & 0xFFFFu) | ((cur_E & 0xFFFFu) << 16);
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

        // Restart current trajectory if stuck for 2048 steps (preserving persistent best_ut & best_E!)
        if (no_imp >= 2048u) {
            uint32_t n_rs = (((flags >> 20) & 0xFFFu) + 1u) & 0xFFFu;
            uint32_t n_sd = ((flags & 0xFFu) + 1u + (uint32_t)(sm64_next(rng) & 7ULL)) & 7u;
            uint32_t n_tp = (((flags >> 8) & 15u) + 1u) & 15u;
            flags = (flags & 0x000FF000u) | n_sd | (n_tp << 8) | (n_rs << 20);
            if (lane == 0u) slot->u64[1] = rng;
            const R3RamseySeed* sd = &cb->ramsey_seeds[ridx][n_sd];
            cur_ks = sd->init_ks;
            cur_kt = sd->init_kt;
            cur_E  = sd->init_E;
            no_imp = 0u;
            ramsey_unpack_to_lds(sd->upper_tri, n, lane, adj);
            if (lane < 16u) tabu[lane] = 0u;
            __builtin_amdgcn_wave_barrier();
        }
    }

    // Save active working graph to slot->u64[6..24] FIRST
    if (lane == 0u) {
        ramsey_pack_from_lds(adj, n, &slot->u64[6]);
    }
    __builtin_amdgcn_wave_barrier();

    // ALWAYS emit from persistent `best_ut` (`slot->u64[32..50]`) — NEVER heated cur_adj!
    if (emit_bits & 1u) {
        ramsey_unpack_to_lds(&slot->u64[32], n, lane, adj);
        if (lane == 0u) {
            uint32_t bks = (uint32_t)(slot->u64[31] & 0xFFFFFFFFULL);
            uint32_t bkt = (uint32_t)(slot->u64[31] >> 32);
            uint32_t bstep = (uint32_t)(slot->u64[51] & 0xFFFFFFFFULL);
            uint32_t bseed = (uint32_t)((slot->u64[51] >> 32) & 0xFFFFULL);
            uint32_t btemp = (uint32_t)((slot->u64[51] >> 48) & 0xFFFFULL);
            emit_ramsey_record(cfg, stats, out_records, warp_gid, tgt, bks, bkt, best_E, bstep, bseed, btemp, slot->u64[1], rng, adj);
        }
        __builtin_amdgcn_wave_barrier();
    }

    if (emit_bits & 2u) {
        uint32_t n_rs = (((flags >> 20) & 0xFFFu) + 1u) & 0xFFFu;
        uint32_t n_sd = ((flags & 0xFFu) + 1u + (uint32_t)(sm64_next(rng) & 3ULL)) & 7u;
        uint32_t n_tp = (((flags >> 8) & 15u) + 3u) & 15u;
        flags = (flags & 0x000FF000u) | n_sd | (n_tp << 8) | (n_rs << 20);
        const R3RamseySeed* sd = &cb->ramsey_seeds[ridx][n_sd];
        cur_ks = sd->init_ks;
        cur_kt = sd->init_kt;
        cur_E  = sd->init_E;
        best_E = sd->init_E;
        meta29 = (meta29 & 0xFFFFu) | (0xFFFFu << 16);
        no_imp = 0u;
        if (lane == 0u) {
            slot->u64[1] = rng;
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < 19u; k++) {
                slot->u64[6u + k] = sd->upper_tri[k];
                slot->u64[32u + k] = sd->upper_tri[k];
            }
            slot->u64[31] = (uint64_t)sd->init_ks | ((uint64_t)sd->init_kt << 32);
            slot->u64[51] = (uint64_t)step_cnt | ((uint64_t)n_sd << 32) | ((uint64_t)n_tp << 48);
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
            slot->u64[25u + q] = tw;
        }
        slot->u64[29] = (uint64_t)meta29;
        uint64_t slo = 0ULL, shi = 0ULL;
        ramsey_hash_ut(ridx, &slot->u64[6], slo, shi);
        slot->u64[30] = slo;

        g_lds.warp_red[wid_p][0] = (uint64_t)evals;
        g_lds.warp_red[wid_p][1] = (uint64_t)hits;
        g_lds.warp_red[wid_p][2] = slo ^ ((uint64_t)best_E << 32);
        g_lds.warp_red[wid_p][3] = sm64_mix(rng ^ warp_gid ^ shi);
        g_lds.warp_red[wid_p][4] = (uint64_t)(1000000u - (best_E > 1000000u ? 1000000u : best_E));
        g_lds.warp_red[wid_p][5] = 0ULL;
        g_lds.warp_red[wid_p][6] = 0ULL;
    }
}

// ============================================================================
// SUB-TRACK B (`kind_id = 2`): Cryptographic S-Box Bit-Sliced SLP Minimizers
// ============================================================================

DEV uint64_t input_slice64(uint32_t var_idx, uint32_t chunk_id) {
    if (var_idx == 0u) return 0xAAAAAAAAAAAAAAAAULL;
    if (var_idx == 1u) return 0xCCCCCCCCCCCCCCCCULL;
    if (var_idx == 2u) return 0xF0F0F0F0F0F0F0F0ULL;
    if (var_idx == 3u) return 0xFF00FF00FF00FF00ULL;
    if (var_idx == 4u) return 0xFFFF0000FFFF0000ULL;
    if (var_idx == 5u) return 0xFFFFFFFF00000000ULL;
    if (var_idx == 6u) return (chunk_id & 1u) ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
    return (chunk_id & 2u) ? 0xFFFFFFFFFFFFFFFFULL : 0ULL;
}

DEV uint16_t pack_gate16(uint32_t op, uint32_t u, uint32_t v) {
    return (uint16_t)((op & 3u) | ((u & 127u) << 2) | ((v & 127u) << 9));
}

DEV uint32_t eval_slp_chunk64_lds(
    uint32_t n_in,
    uint32_t n_gates,
    uint32_t n_out,
    uint32_t chunk_id,
    const uint16_t* gates,
    const uint8_t* out_w,
    uint64_t* wires,
    const uint64_t* target_tt_stride4,
    uint32_t stride4
) {
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n_in; i++) {
        wires[i] = input_slice64(i, chunk_id);
    }
    #pragma clang loop unroll(disable)
    for (uint32_t g = 0u; g < n_gates; g++) {
        uint32_t pk = (uint32_t)gates[g];
        uint32_t op = pk & 3u;
        uint32_t u = (pk >> 2) & 127u;
        uint32_t v = (pk >> 9) & 127u;
        uint64_t a = wires[u];
        uint64_t b = wires[v];
        uint64_t r = (op == OP_AND) ? (a & b) : ((op == OP_XNOR) ? ~(a ^ b) : (a ^ b));
        wires[n_in + g] = r;
    }
    uint32_t err = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t o = 0u; o < n_out; o++) {
        uint64_t got = wires[(uint32_t)out_w[o]];
        uint64_t exp = stride4 ? target_tt_stride4[o * 4u + chunk_id] : target_tt_stride4[o];
        err += (uint32_t)__builtin_popcountll(got ^ exp);
    }
    return err;
}

DEV void count_live_slp(
    uint32_t n_in,
    uint32_t n_gates,
    uint32_t n_out,
    const uint16_t* gates,
    const uint8_t* out_w,
    uint32_t& live_gates,
    uint32_t& live_ands
) {
    uint64_t lo = 0ULL;
    uint64_t hi = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t o = 0u; o < n_out; o++) {
        uint32_t w = (uint32_t)out_w[o];
        if (w >= n_in) {
            uint32_t g = w - n_in;
            if (g < 64u) lo |= (1ULL << g);
            else if (g < 128u) hi |= (1ULL << (g - 64u));
        }
    }
    uint32_t lg = 0u, la = 0u;
    #pragma clang loop unroll(disable)
    for (int32_t g = (int32_t)n_gates - 1; g >= 0; g--) {
        uint32_t ug = (uint32_t)g;
        uint32_t is_l = (ug < 64u) ? (uint32_t)((lo >> ug) & 1ULL) : (uint32_t)((hi >> (ug - 64u)) & 1ULL);
        if (is_l) {
            lg += 1u;
            uint32_t pk = (uint32_t)gates[ug];
            if ((pk & 3u) == OP_AND) la += 1u;
            uint32_t u = (pk >> 2) & 127u;
            uint32_t v = (pk >> 9) & 127u;
            if (u >= n_in) {
                uint32_t gu = u - n_in;
                if (gu < 64u) lo |= (1ULL << gu); else hi |= (1ULL << (gu - 64u));
            }
            if (v >= n_in) {
                uint32_t gv = v - n_in;
                if (gv < 64u) lo |= (1ULL << gv); else hi |= (1ULL << (gv - 64u));
            }
        }
    }
    live_gates = lg;
    live_ands = la;
}

DEV void emit_sbox_record(
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t work_id,
    uint32_t cidx,
    uint32_t sub_id,
    uint32_t mode_tag,
    uint32_t n_in,
    uint32_t n_out,
    uint32_t n_gates,
    uint32_t live_gates,
    uint32_t live_ands,
    uint32_t err_cnt,
    uint64_t traj_seed,
    uint32_t step_idx,
    const uint8_t* out_w,
    const uint16_t* gates_src,
    uint32_t pack_gates_cnt
) {
    if (out_records == nullptr || cfg->max_out_records == 0u) return;
    uint32_t os = claim_out_slot(&stats->records_emitted, cfg->max_out_records, 1u);
    if (os >= cfg->max_out_records) return;

    R2CandidateRecord* r = &out_records[os];
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < R2_PAYLOAD_U64_COUNT; k++) r->payload_u64[k] = 0ULL;

    r->payload_u64[0] = (uint64_t)cidx
                      | ((uint64_t)sub_id << 8)
                      | ((uint64_t)mode_tag << 16)
                      | ((uint64_t)n_in << 24)
                      | ((uint64_t)n_out << 32)
                      | ((uint64_t)(n_gates & 0xFFu) << 40)
                      | ((uint64_t)(live_gates & 0xFFu) << 48)
                      | ((uint64_t)(live_ands & 0xFFu) << 56);
    r->payload_u64[1] = (uint64_t)err_cnt | ((uint64_t)step_idx << 32);
    r->payload_u64[2] = traj_seed;
    uint64_t owp = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t o = 0u; o < 8u; o++) {
        owp |= ((uint64_t)out_w[o] << (o << 3));
    }
    r->payload_u64[3] = owp;

    if (gates_src != nullptr) {
        uint32_t capped = (pack_gates_cnt > 80u) ? 80u : pack_gates_cnt;
        #pragma clang loop unroll(disable)
        for (uint32_t g = 0u; g < capped; g++) {
            r->payload_u64[4u + (g >> 2)] |= ((uint64_t)gates_src[g] << ((g & 3u) << 4));
        }
    }

    uint64_t slo = sm64_mix(r->payload_u64[0] ^ r->payload_u64[2] ^ r->payload_u64[3]);
    uint64_t shi = sm64_mix(r->payload_u64[1] ^ 0x53424F5852333031ULL);
    #pragma clang loop unroll(disable)
    for (uint32_t k = 4u; k < 24u; k++) {
        slo = sm64_mix(slo ^ r->payload_u64[k]);
        shi = sm64_mix(shi + r->payload_u64[k] + 0x9E3779B97F4A7C15ULL);
    }

    uint32_t sc_raw = (err_cnt == 0u) ? (16777216u - (live_ands << 12) - live_gates)
                                      : ((err_cnt < 1024u) ? (1024u - err_cnt) : 0u);
    r->seed_u64 = cfg->seed_u64;
    r->batch_seq = cfg->batch_seq;
    r->work_id = work_id;
    r->hunt_id = R3_HUNT_ID_COMB;
    r->kind_id = R3_KIND_SBOX;
    r->score_q16 = (int64_t)((uint64_t)sc_raw << 8);
    r->secondary_metric = ((int64_t)live_ands << 16) | (int64_t)live_gates;
    r->sig_lo = slo;
    r->sig_hi = shi;
}

// Self-contained AES full-circuit record emitter:
//   mode_tag == 0 -> untouched baseline (0 diffs)
//   mode_tag == 4 -> up to 40 exact `(g_idx:8 | pk:16)` diffs vs `cb->aes.seed_gates` packed in payload_u64[4..23]!
DEV void emit_aes_full_record(
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t work_id,
    uint32_t mode_tag,
    uint32_t ng,
    uint32_t lg,
    uint32_t la,
    uint64_t traj_seed,
    const uint8_t* out_w,
    const uint16_t* cur_gates,
    const uint16_t* seed_gates
) {
    if (out_records == nullptr || cfg->max_out_records == 0u) return;
    uint32_t os = claim_out_slot(&stats->records_emitted, cfg->max_out_records, 1u);
    if (os >= cfg->max_out_records) return;

    R2CandidateRecord* r = &out_records[os];
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < R2_PAYLOAD_U64_COUNT; k++) r->payload_u64[k] = 0ULL;

    uint32_t diff_cnt = 0u;
    if (mode_tag == 4u) {
        #pragma clang loop unroll(disable)
        for (uint32_t g = 0u; g < ng; g++) {
            if (cur_gates[g] != seed_gates[g] && diff_cnt < 40u) {
                uint32_t ent = (g & 0xFFu) | ((uint32_t)cur_gates[g] << 8);
                r->payload_u64[4u + (diff_cnt >> 1)] |= ((uint64_t)ent << ((diff_cnt & 1u) << 5));
                diff_cnt += 1u;
            }
        }
    }

    r->payload_u64[0] = 0ULL
                      | (1ULL << 8)
                      | ((uint64_t)mode_tag << 16)
                      | (8ULL << 24)
                      | (8ULL << 32)
                      | ((uint64_t)(ng & 0xFFu) << 40)
                      | ((uint64_t)(lg & 0xFFu) << 48)
                      | ((uint64_t)(la & 0xFFu) << 56);
    r->payload_u64[1] = 0ULL | ((uint64_t)diff_cnt << 32);
    r->payload_u64[2] = traj_seed;
    uint64_t owp = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t o = 0u; o < 8u; o++) owp |= ((uint64_t)out_w[o] << (o << 3));
    r->payload_u64[3] = owp;

    uint64_t slo = sm64_mix(r->payload_u64[0] ^ r->payload_u64[2] ^ r->payload_u64[3]);
    uint64_t shi = sm64_mix(r->payload_u64[1] ^ 0x53424F5852333031ULL);
    #pragma clang loop unroll(disable)
    for (uint32_t k = 4u; k < 24u; k++) {
        slo = sm64_mix(slo ^ r->payload_u64[k]);
        shi = sm64_mix(shi + r->payload_u64[k] + 0x9E3779B97F4A7C15ULL);
    }

    uint32_t sc_raw = 16777216u - (la << 12) - lg;
    r->seed_u64 = cfg->seed_u64;
    r->batch_seq = cfg->batch_seq;
    r->work_id = work_id;
    r->hunt_id = R3_HUNT_ID_COMB;
    r->kind_id = R3_KIND_SBOX;
    r->score_q16 = (int64_t)((uint64_t)sc_raw << 8);
    r->secondary_metric = ((int64_t)la << 16) | (int64_t)lg;
    r->sig_lo = slo;
    r->sig_hi = shi;
}

// Bank-conflict-free 16-bit gate-wire helpers on `wbuf[0..5][32]` (24 gate wires = 6 u64/lane!)
// Inputs 0..3 (or 0..5) are computed directly without consuming wbuf slots!
DEV uint32_t get_w16_s4(uint32_t idx, uint32_t lane, const uint64_t (*wbuf)[32]) {
    if (idx == 0u) return 0xAAAAu;
    if (idx == 1u) return 0xCCCCu;
    if (idx == 2u) return 0xF0F0u;
    if (idx == 3u) return 0xFF00u;
    uint32_t k = idx - 4u;
    return (uint32_t)((wbuf[k >> 2][lane] >> ((k & 3u) << 4)) & 0xFFFFULL);
}

DEV uint32_t get_w16_s6(uint32_t idx, uint32_t pass, uint32_t lane, const uint64_t (*wbuf)[32]) {
    if (idx == 0u) return 0xAAAAu;
    if (idx == 1u) return 0xCCCCu;
    if (idx == 2u) return 0xF0F0u;
    if (idx == 3u) return 0xFF00u;
    if (idx == 4u) return (pass & 1u) ? 0xFFFFu : 0u;
    if (idx == 5u) return (pass & 2u) ? 0xFFFFu : 0u;
    uint32_t k = idx - 6u;
    return (uint32_t)((wbuf[k >> 2][lane] >> ((k & 3u) << 4)) & 0xFFFFULL);
}

DEV void set_w16_gate(uint32_t g, uint32_t val, uint32_t lane, uint64_t (*wbuf)[32]) {
    uint32_t q = g >> 2;
    uint32_t sh = (g & 3u) << 4;
    if ((g & 3u) == 0u) {
        wbuf[q][lane] = (uint64_t)(val & 0xFFFFu);
    } else {
        uint64_t cur = wbuf[q][lane] & ~(0xFFFFULL << sh);
        wbuf[q][lane] = cur | ((uint64_t)(val & 0xFFFFu) << sh);
    }
}

// Bank-conflict-free 2-bit wire helpers on `wbuf[0..3][32]` (32 wires/u64 -> ALL 128 wires in 4 u64/lane!)
DEV uint32_t get_w2_buf(uint32_t idx, uint32_t lane, const uint64_t (*wbuf)[32]) {
    return (uint32_t)((wbuf[idx >> 5][lane] >> ((idx & 31u) << 1)) & 3ULL);
}

DEV void set_w2_buf(uint32_t idx, uint32_t val, uint32_t lane, uint64_t (*wbuf)[32]) {
    uint32_t q = idx >> 5;
    uint32_t sh = (idx & 31u) << 1;
    uint64_t cur = wbuf[q][lane] & ~(3ULL << sh);
    wbuf[q][lane] = cur | ((uint64_t)(val & 3u) << sh);
}

// Extract 2-bit pair of target_tt at 2 inputs per pass (4 passes = 8 diverse inputs!)
// AES 8 inputs: {0x00, 0x5A}, {0xA5, 0xFF}, {0x1B, 0x63}, {0xA7, 0xEC}
// S6  8 inputs: {0x00, 0x15}, {0x2A, 0x3F}, {0x07, 0x1A}, {0x25, 0x38}
DEV uint32_t extract_tt2_aes(const uint64_t* tt_row4, uint32_t pass) {
    if (pass == 0u) return (uint32_t)((tt_row4[0] >> 0u) & 1ULL) | ((uint32_t)((tt_row4[1] >> 26u) & 1ULL) << 1);
    if (pass == 1u) return (uint32_t)((tt_row4[2] >> 37u) & 1ULL) | ((uint32_t)((tt_row4[3] >> 63u) & 1ULL) << 1);
    if (pass == 2u) return (uint32_t)((tt_row4[0] >> 27u) & 1ULL) | ((uint32_t)((tt_row4[1] >> 35u) & 1ULL) << 1);
    return (uint32_t)((tt_row4[2] >> 39u) & 1ULL) | ((uint32_t)((tt_row4[3] >> 44u) & 1ULL) << 1);
}

DEV uint32_t extract_tt2_s6(uint64_t tt64, uint32_t pass) {
    if (pass == 0u) return (uint32_t)((tt64 >> 0u) & 1ULL) | ((uint32_t)((tt64 >> 21u) & 1ULL) << 1);
    if (pass == 1u) return (uint32_t)((tt64 >> 42u) & 1ULL) | ((uint32_t)((tt64 >> 63u) & 1ULL) << 1);
    if (pass == 2u) return (uint32_t)((tt64 >> 7u) & 1ULL) | ((uint32_t)((tt64 >> 26u) & 1ULL) << 1);
    return (uint32_t)((tt64 >> 37u) & 1ULL) | ((uint32_t)((tt64 >> 56u) & 1ULL) << 1);
}

DEV uint64_t pack_in2_pair(uint32_t x0, uint32_t x1, uint32_t n_in) {
    uint64_t v = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n_in; i++) {
        uint64_t bits = (uint64_t)(((x0 >> i) & 1u) | (((x1 >> i) & 1u) << 1));
        v |= bits << (i << 1);
    }
    return v;
}

DEV void init_sbox_warp(
    R3ArenaSlot* slot,
    const R3CombConstBuf* cb,
    uint64_t seed_u64,
    uint64_t warp_gid,
    uint32_t wg_b,
    uint32_t warp_id,
    uint32_t cidx,
    uint32_t sub_id,
    uint32_t lane
) {
    if (lane != 0u) return;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 64u; k++) slot->u64[k] = 0ULL;

    uint64_t rng = sm64_mix(seed_u64 ^ 0x53424F585F494E49ULL ^ (warp_gid * 0x9E3779B97F4A7C15ULL));
    uint32_t temp_idx = (uint32_t)((warp_gid ^ (sm64_next(rng) >> 16)) & 15ULL);
    uint32_t is_base = (wg_b >= 1u && wg_b <= 9u && warp_id == 0u) ? 1u : 0u;

    slot->u64[0] = rng;
    slot->u64[1] = sm64_mix(rng ^ 0xA5A5A5A55A5A5A5AULL);
    slot->u64[2] = (uint64_t)cidx | ((uint64_t)sub_id << 32);

    if (cidx == 0u && sub_id == 0u) {
        // AES Linear Layers U(23), D(16), B(29)
        slot->u64[27] = (uint64_t)cb->aes.u_n_gates
                      | ((uint64_t)cb->aes.d_n_gates << 16)
                      | ((uint64_t)cb->aes.b_n_gates << 32);
        slot->u64[5] = ((uint64_t)(temp_idx & 15u) << 40);
    } else if (cidx == 0u && sub_id == 1u) {
        // AES Full 113-gate persistent rewrite! Store all 113 gates in slot->u64[7..38]!
        uint32_t ng = (uint32_t)cb->aes.seed_n_gates;
        uint32_t na = (uint32_t)cb->aes.seed_n_and;
        uint32_t best_m = (na << 8) | ng;
        uint64_t owp = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t o = 0u; o < 8u; o++) owp |= ((uint64_t)cb->aes.seed_out_wires[o] << (o << 3));
        slot->u64[6] = owp;
        #pragma clang loop unroll(disable)
        for (uint32_t g = 0u; g < ng; g++) {
            slot->u64[7u + (g >> 2)] |= ((uint64_t)cb->aes.seed_gates[g] << ((g & 3u) << 4));
        }
        slot->u64[3] = 0ULL | ((uint64_t)na << 32);
        slot->u64[4] = (uint64_t)ng | ((uint64_t)best_m << 32);
        uint32_t flags = (is_base & 1u) | ((temp_idx & 15u) << 8);
        slot->u64[5] = ((uint64_t)flags << 32);
    } else if (cidx == 1u) {
        // ALL 4 4-bit S-Boxes seeded with verified 0-error SLPs! (24 gate slots)
        const R3Sbox4Target* t4 = &cb->sbox4[sub_id];
        uint32_t ng = 24u;
        uint32_t sng = t4->seed_n_gates;
        uint32_t sna = t4->seed_n_and;
        #pragma clang loop unroll(disable)
        for (uint32_t g = 0u; g < ng; g++) {
            uint16_t pk = (g < sng) ? t4->seed_gates[g] : pack_gate16(OP_XOR, 0u, 1u);
            slot->u64[7u + (g >> 2)] |= ((uint64_t)pk << ((g & 3u) << 4));
            slot->u64[32u + (g >> 2)] |= ((uint64_t)pk << ((g & 3u) << 4));
        }
        uint64_t owp = (uint64_t)t4->seed_out_wires[0]
                     | ((uint64_t)t4->seed_out_wires[1] << 8)
                     | ((uint64_t)t4->seed_out_wires[2] << 16)
                     | ((uint64_t)t4->seed_out_wires[3] << 24);
        slot->u64[6] = owp;
        slot->u64[38] = owp; // best_out_w
        uint32_t best_m = (sna << 8) | sng;
        slot->u64[3] = 0ULL | ((uint64_t)sna << 32);
        slot->u64[4] = (uint64_t)sng | ((uint64_t)best_m << 32);
        uint32_t flags = (is_base & 1u) | ((temp_idx & 15u) << 8);
        slot->u64[5] = ((uint64_t)flags << 32);
        slot->u64[0] = rng;
    } else {
        // ALL 4 6-bit targets seeded with verified 0-error SLPs!
        const R3Sbox6Target* t6 = &cb->sbox6[sub_id];
        uint32_t sng = t6->seed_n_gates;
        uint32_t ng = (sub_id == 0u) ? sng : 24u;
        uint32_t sna = t6->seed_n_and;
        #pragma clang loop unroll(disable)
        for (uint32_t g = 0u; g < ng; g++) {
            uint16_t pk = (g < sng) ? t6->seed_gates[g] : pack_gate16(OP_XOR, 0u, 1u);
            slot->u64[7u + (g >> 2)] |= ((uint64_t)pk << ((g & 3u) << 4));
        }
        uint64_t owp = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t o = 0u; o < 6u; o++) owp |= ((uint64_t)t6->seed_out_wires[o] << (o << 3));
        slot->u64[6] = owp;
        uint32_t best_m = (sna << 8) | sng;
        slot->u64[3] = 0ULL | ((uint64_t)sna << 32);
        slot->u64[4] = (uint64_t)sng | ((uint64_t)best_m << 32);
        uint32_t flags = (is_base & 1u) | ((temp_idx & 15u) << 8);
        slot->u64[5] = ((uint64_t)flags << 32);
        slot->u64[0] = rng;
    }
}

// ----------------------------------------------------------------------------
// Bloom-Accelerated Basis Membership Helpers for Real BP/RNBP/A1/A2 Linear Opt
// ----------------------------------------------------------------------------

DEV uint32_t lin_bloom_hash(uint32_t val) {
    return (val ^ (val >> 9)) & 511u;
}

DEV void lin_bloom_add(uint64_t* bloom8, uint32_t val) {
    uint32_t h = lin_bloom_hash(val);
    bloom8[h >> 6] |= (1ULL << (h & 63u));
}

DEV uint32_t lin_in_base(const uint32_t* base, const uint64_t* bloom8, uint32_t nb, uint32_t val) {
    uint32_t h = lin_bloom_hash(val);
    if (((bloom8[h >> 6] >> (h & 63u)) & 1ULL) == 0ULL) return 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < nb; k++) {
        if (base[k] == val) return 1u;
    }
    return 0u;
}

DEV uint32_t lin_find_base(const uint32_t* base, const uint64_t* bloom8, uint32_t nb, uint32_t val) {
    uint32_t h = lin_bloom_hash(val);
    if (((bloom8[h >> 6] >> (h & 63u)) & 1ULL) == 0ULL) return 255u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < nb; k++) {
        if (base[k] == val) return k;
    }
    return 255u;
}

// Exact O(nb) bloom-accelerated check: does `val == base[a] ^ base[b]` for some 0 <= a < b < nb?
DEV uint32_t lin_in_base_xor2(const uint32_t* base, const uint64_t* bloom8, uint32_t nb, uint32_t val) {
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < nb; k++) {
        uint32_t need = val ^ base[k];
        uint32_t h = lin_bloom_hash(need);
        if (((bloom8[h >> 6] >> (h & 63u)) & 1ULL) != 0ULL) {
            #pragma clang loop unroll(disable)
            for (uint32_t m = k + 1u; m < nb; m++) {
                if (base[m] == need) return 1u;
            }
        }
    }
    return 0u;
}

// Sub-mode 0A: REAL Boyar-Peralta / RNBP / Paar / A1-A2 Linear Cancellation Minimizer!
// Uses exact 64-bit `rep[ti]` basis-mask tracking + bloom exact d=0/1/2 checks +
// 32-lane exhaustive pair scanning over ALL (i, j) pairs!
DEV void step_aes_linear_warp(
    R3ArenaSlot* slot,
    const R3CombConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint32_t wid_p = pin_u32(warp_id);
    uint64_t rng = slot->u64[0];
    uint32_t step_cnt = (uint32_t)(slot->u64[5] & 0xFFFFFFFFULL);
    uint32_t flags = (uint32_t)(slot->u64[5] >> 32);
    uint32_t best_u = (uint32_t)(slot->u64[27] & 0xFFFFULL);
    uint32_t best_d = (uint32_t)((slot->u64[27] >> 16) & 0xFFFFULL);
    uint32_t best_b = (uint32_t)((slot->u64[27] >> 32) & 0xFFFFULL);

    uint32_t* base   = g_lds.u.b.scratch.lin.base[wid_p];
    uint16_t* lgates = g_lds.u.b.scratch.lin.gates[wid_p];
    uint8_t*  dist   = g_lds.u.b.scratch.lin.dist[wid_p];
    uint64_t* rep    = g_lds.u.b.scratch.lin.rep[wid_p];
    uint64_t* bloom  = g_lds.u.b.scratch.lin.bloom[wid_p];
    uint8_t*  out_w  = g_lds.u.b.out_w[wid_p];

    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint32_t n_trials = (cfg->inner_iters + 15u) >> 4;
    if (n_trials == 0u) n_trials = 1u;

    #pragma clang loop unroll(disable)
    for (uint32_t tr = 0u; tr < n_trials; tr++) {
        uint32_t layer = mod_u32_small(step_cnt + wid_p, 3u); // 0=U(8->22), 1=D(13->6), 2=B(18->8)
        uint32_t n_in  = (layer == 0u) ? 8u : ((layer == 1u) ? 13u : 18u);
        uint32_t n_tgt = (layer == 0u) ? 22u : ((layer == 1u) ? 6u : 8u);
        const uint32_t* tgts = (layer == 0u) ? cb->aes.u_targets
                             : ((layer == 1u) ? cb->aes.d_targets : cb->aes.b_targets);
        uint32_t cur_best = (layer == 0u) ? best_u : ((layer == 1u) ? best_d : best_b);
        uint32_t max_g = (cur_best < 44u) ? cur_best : 44u;
        uint32_t algo_mode = (uint32_t)((warp_gid + (uint64_t)step_cnt) & 3ULL);

        if (lane < 8u) bloom[lane] = 0ULL;
        __builtin_amdgcn_wave_barrier();
        if (lane == 0u) {
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < n_in; i++) {
                uint32_t bv = 1u << i;
                base[i] = bv;
                lin_bloom_add(bloom, bv);
            }
        }
        if (lane < n_tgt) {
            uint32_t tm = tgts[lane];
            uint32_t pc = (uint32_t)__builtin_popcount(tm);
            rep[lane] = (uint64_t)tm;
            dist[lane] = (uint8_t)((pc > 0u) ? (pc - 1u) : 0u);
        }
        __builtin_amdgcn_wave_barrier();

        uint32_t nb = n_in;
        uint32_t ng = 0u;
        uint64_t tr_rng = sm64_next(rng);
        uint32_t solved = 0u;

        #pragma clang loop unroll(disable)
        for (uint32_t iter = 0u; iter < 46u; iter++) {
            uint32_t any_rem = 0u;
            uint32_t d1_mask = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t ti = 0u; ti < n_tgt; ti++) {
                uint32_t d = (uint32_t)dist[ti];
                if (d > 0u) any_rem = 1u;
                if (d == 1u) d1_mask |= (1u << ti);
            }
            if (!any_rem) {
                solved = 1u;
                break;
            }
            if (ng >= max_g || nb >= 63u) break;

            uint32_t pick_u = 0u, pick_v = 1u;
            if (d1_mask != 0u) {
                // Instant O(1) d==1 extraction directly from exact 2-bit rep[ti]!
                // Randomized tie-break among multiple d==1 targets (RNBP!)
                uint32_t d1_cnt = (uint32_t)__builtin_popcount(d1_mask);
                uint32_t idx_sel = (d1_cnt > 1u)
                    ? mod_u32_small((uint32_t)(sm64_mix(tr_rng ^ ((uint64_t)iter << 40)) & 0xFFFFULL), d1_cnt)
                    : 0u;
                uint32_t d1_ti = nth_set_bit64((uint64_t)d1_mask, idx_sel);
                uint64_t rm = rep[d1_ti];
                pick_u = (uint32_t)__builtin_ctzll(rm);
                pick_v = (uint32_t)__builtin_ctzll(rm & (rm - 1ULL));
            } else {
                // 32-lane EXHAUSTIVE parallel pair scan over ALL 0 <= i < j < nb!
                uint64_t lane_best_k = 0xFFFFFFFFFFFFFFFFULL;
                uint32_t pair_idx = 0u;
                uint32_t pairs_tested = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t i = 0u; i < nb; i++) {
                    uint32_t bi = base[i];
                    uint64_t bit_i = 1ULL << i;
                    #pragma clang loop unroll(disable)
                    for (uint32_t j = i + 1u; j < nb; j++) {
                        if ((pair_idx & 31u) == lane) {
                            pairs_tested += 1u;
                            uint32_t w = bi ^ base[j];
                            if (w != 0u && !lin_in_base(base, bloom, nb, w)) {
                                uint64_t pm = bit_i | (1ULL << j);
                                uint32_t s1 = 0u;
                                uint32_t s2 = 0u;
                                uint32_t n_d1 = 0u;
                                uint32_t sh_cnt = 0u;
                                #pragma clang loop unroll(disable)
                                for (uint32_t ti = 0u; ti < n_tgt; ti++) {
                                    uint32_t d0 = (uint32_t)dist[ti];
                                    if (d0 == 0u) continue;
                                    uint32_t d1 = d0;
                                    if ((rep[ti] & pm) == pm) {
                                        d1 = d0 - 1u;
                                        sh_cnt += 1u;
                                    }
                                    uint32_t rem = tgts[ti] ^ w;
                                    if (rem == 0u) {
                                        d1 = 0u;
                                    } else if (lin_in_base(base, bloom, nb, rem)) {
                                        d1 = 1u;
                                    } else if (d1 >= 3u && nb <= 34u && lin_in_base_xor2(base, bloom, nb, rem)) {
                                        d1 = 2u;
                                    }
                                    if (d1 >= 4u) {
                                        uint32_t pc = (uint32_t)__builtin_popcount(rem);
                                        if (pc < d1) d1 = pc;
                                    }
                                    if (d1 == 1u) n_d1 += 1u;
                                    s1 += d1;
                                    s2 += d1 * d1;
                                }
                                uint32_t tie = (uint32_t)(sm64_mix(tr_rng ^ ((uint64_t)iter << 40) ^ ((uint64_t)i << 16) ^ (uint64_t)j) & 0x3FFULL);
                                uint32_t s2_cl = (s2 > 4095u) ? 4095u : s2;
                                uint32_t score = 0u;
                                if (algo_mode == 0u) {
                                    // Classic BP + randomized exact ties
                                    score = (s1 << 22) | ((4095u - s2_cl) << 10) | tie;
                                } else if (algo_mode == 1u) {
                                    // RNBP: randomized tie-break over ALL min-s1 pairs!
                                    score = (s1 << 22) | (tie << 12) | (4095u - s2_cl);
                                } else if (algo_mode == 2u) {
                                    // A1: BP + bonus for creating d=1 hits
                                    uint32_t m2 = s2 + (n_d1 << 3);
                                    if (m2 > 4095u) m2 = 4095u;
                                    score = (s1 << 22) | ((4095u - m2) << 10) | tie;
                                } else {
                                    // A2: cancellation / Paar shared-pair bonus
                                    uint32_t m2 = s2 + (n_d1 * 6u) + (sh_cnt << 2);
                                    if (m2 > 4095u) m2 = 4095u;
                                    score = (s1 << 22) | ((4095u - m2) << 10) | tie;
                                }
                                uint64_t ck = ((uint64_t)score << 32) | ((uint64_t)i << 16) | (uint64_t)j;
                                if (ck < lane_best_k) lane_best_k = ck;
                            }
                        }
                        pair_idx += 1u;
                    }
                }
                evals += (uint64_t)w32_sum_u32(pairs_tested, lane);
                uint64_t mk = 0ULL;
                uint32_t wl = 0u;
                w32_argmin_u64(lane_best_k, lane, mk, wl);
                if (mk == 0xFFFFFFFFFFFFFFFFULL) break;
                pick_u = (uint32_t)((mk >> 16) & 0xFFFFULL);
                pick_v = (uint32_t)(mk & 0xFFFFULL);
            }

            uint32_t new_w = base[pick_u] ^ base[pick_v];
            uint32_t new_idx = nb;
            uint64_t pm = (1ULL << pick_u) | (1ULL << pick_v);
            if (lane == 0u) {
                base[new_idx] = new_w;
                lin_bloom_add(bloom, new_w);
                lgates[ng] = pack_gate16(OP_XOR, pick_u, pick_v);
            }
            nb += 1u;
            ng += 1u;
            __builtin_amdgcn_wave_barrier();

            // Parallel exact update of `rep[ti]` AND `dist[ti]` preserving XOR-sum invariant!
            if (lane < n_tgt) {
                uint32_t d0 = (uint32_t)dist[lane];
                if (d0 > 0u) {
                    uint32_t tv = tgts[lane];
                    if (tv == new_w) {
                        dist[lane] = 0u;
                        rep[lane] = 1ULL << new_idx;
                    } else {
                        uint64_t cur_r = rep[lane];
                        if ((cur_r & pm) == pm) {
                            cur_r = (cur_r ^ pm) | (1ULL << new_idx);
                            d0 = (uint32_t)__builtin_popcountll(cur_r) - 1u;
                        }
                        uint32_t rem = tv ^ new_w;
                        uint32_t k1 = lin_find_base(base, bloom, new_idx, rem);
                        if (k1 != 255u) {
                            d0 = 1u;
                            cur_r = (1ULL << new_idx) | (1ULL << k1);
                        } else if (d0 > 2u) {
                            uint32_t found2 = 0u;
                            #pragma clang loop unroll(disable)
                            for (uint32_t ka = 0u; ka < new_idx; ka++) {
                                uint32_t kb = lin_find_base(base, bloom, new_idx, rem ^ base[ka]);
                                if (kb != 255u && kb > ka) {
                                    d0 = 2u;
                                    cur_r = (1ULL << new_idx) | (1ULL << ka) | (1ULL << kb);
                                    found2 = 1u;
                                    break;
                                }
                            }
                            if (!found2 && d0 > 3u) {
                                uint32_t pc = (uint32_t)__builtin_popcount(rem);
                                if (pc < d0) {
                                    d0 = pc;
                                    cur_r = (1ULL << new_idx) | (uint64_t)rem;
                                }
                            }
                        }
                        rep[lane] = cur_r;
                        dist[lane] = (uint8_t)d0;
                    }
                }
            }
            __builtin_amdgcn_wave_barrier();
        }

        step_cnt += 1u;
        if (solved && ng < cur_best) {
            if (layer == 0u) best_u = ng;
            else if (layer == 1u) best_d = ng;
            else best_b = ng;
            hits += 1ULL;
            if (lane == 0u) {
                #pragma clang loop unroll(disable)
                for (uint32_t o = 0u; o < 8u; o++) out_w[o] = 0u;
                emit_sbox_record(
                    cfg, stats, out_records, warp_gid,
                    0u, 0u, 10u + layer, n_in, n_tgt, ng, ng, 0u, 0u,
                    tr_rng, step_cnt, out_w, lgates, ng
                );
            }
        }
    }

    if (lane == 0u) {
        slot->u64[0] = rng;
        slot->u64[5] = (uint64_t)step_cnt | ((uint64_t)flags << 32);
        slot->u64[27] = (uint64_t)best_u | ((uint64_t)best_d << 16) | ((uint64_t)best_b << 32);
        g_lds.warp_red[wid_p][0] = evals;
        g_lds.warp_red[wid_p][1] = hits;
        g_lds.warp_red[wid_p][2] = sm64_mix(slot->u64[27] ^ (uint64_t)step_cnt);
        g_lds.warp_red[wid_p][3] = sm64_mix(rng ^ warp_gid);
        uint32_t est_tot = best_u + 9u + best_d + 18u + 18u + best_b;
        g_lds.warp_red[wid_p][4] = (uint64_t)(256u - (est_tot > 255u ? 255u : est_tot));
        g_lds.warp_red[wid_p][5] = 0ULL;
        g_lds.warp_red[wid_p][6] = 0ULL;
    }
}

// Fast 2-input pair evaluation helper (used by ALL 32 lanes in AES Full & GF64-INV, 4 passes = 8 inputs!)
DEV uint32_t eval_slp_pair2_lane(
    uint32_t n_in,
    uint32_t ng,
    uint32_t n_out,
    const uint16_t* gates,
    const uint8_t* out_w,
    uint32_t g1, uint32_t pk1,
    uint32_t g2, uint32_t pk2,
    const uint64_t* target_tt_stride,
    uint32_t is_aes,
    uint32_t pass,
    uint32_t lane,
    uint64_t (*wbuf)[32]
) {
    uint32_t x0 = 0u, x1 = 0u;
    if (is_aes) {
        if (pass == 0u)      { x0 = 0x00u; x1 = 0x5Au; }
        else if (pass == 1u) { x0 = 0xA5u; x1 = 0xFFu; }
        else if (pass == 2u) { x0 = 0x1Bu; x1 = 0x63u; }
        else                 { x0 = 0xA7u; x1 = 0xECu; }
    } else {
        if (pass == 0u)      { x0 = 0x00u; x1 = 0x15u; }
        else if (pass == 1u) { x0 = 0x2Au; x1 = 0x3Fu; }
        else if (pass == 2u) { x0 = 0x07u; x1 = 0x1Au; }
        else                 { x0 = 0x25u; x1 = 0x38u; }
    }
    wbuf[0][lane] = pack_in2_pair(x0, x1, n_in);
    wbuf[1][lane] = 0ULL;
    wbuf[2][lane] = 0ULL;
    wbuf[3][lane] = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t g = 0u; g < ng; g++) {
        uint32_t pk = (g == g1) ? pk1 : ((g == g2) ? pk2 : (uint32_t)gates[g]);
        uint32_t op = pk & 3u;
        uint32_t u = (pk >> 2) & 127u;
        uint32_t v = (pk >> 9) & 127u;
        uint32_t a = get_w2_buf(u, lane, wbuf);
        uint32_t b = get_w2_buf(v, lane, wbuf);
        uint32_t r = (op == OP_AND) ? (a & b) : ((op == OP_XNOR) ? ((~(a ^ b)) & 3u) : (a ^ b));
        set_w2_buf(n_in + g, r, lane, wbuf);
    }
    uint32_t err = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t o = 0u; o < n_out; o++) {
        uint32_t got = get_w2_buf((uint32_t)out_w[o], lane, wbuf);
        uint32_t exp = is_aes ? extract_tt2_aes(&target_tt_stride[o * 4u], pass)
                              : extract_tt2_s6(target_tt_stride[o], pass);
        if (got != exp) err += 1u;
    }
    return err;
}

// Sub-mode 0B: AES Full 113-Gate 32-Lane Persistent Local-Rewrite & XOR-Tree Re-Association!
// ALL 32 lanes evaluate 32 parallel candidate rewrites per step; improved/neutral circuits
// persist across batches in `slot->u64[7..38]`!
DEV void step_aes_full_warp(
    R3ArenaSlot* slot,
    const R3CombConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint32_t wid_p = pin_u32(warp_id);
    uint64_t rng = slot->u64[0];
    uint32_t cur_m = ((uint32_t)(slot->u64[3] >> 32) << 8) | (uint32_t)(slot->u64[4] & 0xFFULL);
    uint32_t best_m = (uint32_t)(slot->u64[4] >> 32);
    uint32_t step_cnt = (uint32_t)(slot->u64[5] & 0xFFFFFFFFULL);
    uint32_t flags = (uint32_t)(slot->u64[5] >> 32);
    uint32_t need_base = flags & 1u;

    uint32_t ng = (uint32_t)cb->aes.seed_n_gates;
    uint16_t* gates = g_lds.u.b.gates[wid_p];
    uint8_t*  out_w = g_lds.u.b.out_w[wid_p];
    uint64_t (*wbuf)[32] = g_lds.u.b.scratch.wbuf[wid_p];

    // Load persistent multi-batch AES circuit from arena `slot->u64[7..38]` across all 32 lanes!
    #pragma clang loop unroll(disable)
    for (uint32_t g = lane; g < ng; g += 32u) {
        uint64_t gw = slot->u64[7u + (g >> 2)];
        gates[g] = (uint16_t)((gw >> ((g & 3u) << 4)) & 0xFFFFu);
    }
    if (lane < 8u) {
        out_w[lane] = (uint8_t)((slot->u64[6] >> (lane << 3)) & 0xFFu);
    }
    __builtin_amdgcn_wave_barrier();

    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint32_t do_emit = 0u;
    uint32_t emit_mode = 0u;
    uint32_t emit_lg = (uint32_t)cb->aes.seed_n_gates;
    uint32_t emit_la = (uint32_t)cb->aes.seed_n_and;

    uint32_t ep_steps = cfg->inner_iters >> 2;
    if (ep_steps == 0u) ep_steps = 1u;
    if (ep_steps > 16u) ep_steps = 16u;

    // Clean untouched batch-1 baseline emission BEFORE any rewrites!
    if (cfg->batch_seq == 1ULL && need_base == 1u) {
        need_base = 0u;
        do_emit = 1u;
        emit_mode = 0u;
        ep_steps = 0u;
        hits += 1ULL;
    }

    #pragma clang loop unroll(disable)
    for (uint32_t es = 0u; es < ep_steps; es++) {
        uint64_t sd = sm64_next(rng);
        uint64_t ld = sm64_mix(sd ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x41455346554C4C34ULL);

        // Each of 32 lanes proposes a distinct 1-gate or 2-gate XOR-reassociation rewrite!
        uint32_t g1 = mod_u32_small((uint32_t)(ld & 0xFFFFULL), ng);
        uint32_t g2 = 255u;
        uint32_t old1 = (uint32_t)gates[g1];
        uint32_t op = old1 & 3u;
        uint32_t u = (old1 >> 2) & 127u;
        uint32_t v = (old1 >> 9) & 127u;
        uint32_t avail = 8u + g1;
        uint32_t mk = (uint32_t)((ld >> 16) & 3ULL);
        uint32_t pk1 = old1;
        uint32_t pk2 = 0u;

        if (mk == 0u && op != OP_AND) {
            // Exact 2-gate XOR/XNOR tree re-association: (cu ^ cv) ^ other -> (cu ^ other) ^ cv!
            uint32_t ch = (u >= 8u && ((uint32_t)gates[u - 8u] & 3u) != OP_AND) ? u
                        : ((v >= 8u && ((uint32_t)gates[v - 8u] & 3u) != OP_AND) ? v : 0u);
            uint32_t other = (ch == u) ? v : u;
            if (ch >= 8u && other < ch) {
                uint32_t cg = ch - 8u;
                uint32_t oldc = (uint32_t)gates[cg];
                uint32_t cop = oldc & 3u;
                uint32_t cu = (oldc >> 2) & 127u;
                uint32_t cv = (oldc >> 9) & 127u;
                uint32_t a1 = ((ld >> 24) & 1ULL) ? cu : cv;
                uint32_t b1 = other;
                uint32_t c1 = ((ld >> 24) & 1ULL) ? cv : cu;
                if (a1 != b1 && c1 != ch) {
                    if (a1 > b1) { uint32_t t = a1; a1 = b1; b1 = t; }
                    uint32_t r_u = (ch < c1) ? ch : c1;
                    uint32_t r_v = (ch < c1) ? c1 : ch;
                    g2 = cg;
                    pk2 = (uint32_t)pack_gate16(cop, a1, b1);
                    pk1 = (uint32_t)pack_gate16(op, r_u, r_v);
                }
            }
        }
        if (pk1 == old1) {
            uint32_t nu = u, nv = v, nop = op;
            if (mk == 1u) {
                nop = (op == OP_AND) ? (((ld >> 24) & 1ULL) ? OP_XNOR : OP_XOR)
                                     : mod_u32_small((uint32_t)((ld >> 24) & 0xFFULL), 3u);
            } else if (mk == 2u) {
                nu = mod_u32_small((uint32_t)((ld >> 24) & 0xFFFFULL), avail);
                if (nu == nv) nu = (nu + 1u < avail) ? (nu + 1u) : 0u;
            } else {
                if (u >= 8u && ((ld >> 20) & 1ULL)) {
                    uint32_t pu = (uint32_t)gates[u - 8u];
                    nu = ((ld >> 24) & 1ULL) ? ((pu >> 2) & 127u) : ((pu >> 9) & 127u);
                    if (nu == nv) nu = (nu + 1u < avail) ? (nu + 1u) : 0u;
                } else {
                    nv = mod_u32_small((uint32_t)((ld >> 24) & 0xFFFFULL), avail);
                    if (nv == nu) nv = (nv + 1u < avail) ? (nv + 1u) : 0u;
                }
            }
            if (nu > nv) { uint32_t t = nu; nu = nv; nv = t; }
            pk1 = (uint32_t)pack_gate16(nop, nu, nv);
        }

        // All 32 lanes screen their candidate in parallel on 4x2 = 8 diverse inputs!
        uint32_t pass2 = 0u;
        if (pk1 != old1 || g2 != 255u) {
            pass2 = 1u;
            #pragma clang loop unroll(disable)
            for (uint32_t ps = 0u; ps < 4u; ps++) {
                uint32_t ep = eval_slp_pair2_lane(
                    8u, ng, 8u, gates, out_w,
                    g1, pk1, g2, pk2, &cb->aes.target_tt[0][0], 1u, ps, lane, wbuf
                );
                if (ep != 0u) { pass2 = 0u; break; }
            }
        }
        evals += 32ULL;

        uint32_t pmask = (uint32_t)__builtin_amdgcn_ballot_w32(pass2 != 0u);
        uint32_t accepted_any = 0u;
        uint32_t tries = 0u;
        #pragma clang loop unroll(disable)
        while (pmask != 0u && !accepted_any && tries < 4u) {
            uint32_t wl = (uint32_t)__builtin_ctz(pmask);
            pmask &= pmask - 1u;
            tries += 1u;

            uint32_t wg1 = w32_bcast_u32(g1, wl);
            uint32_t wpk1 = w32_bcast_u32(pk1, wl);
            uint32_t wg2 = w32_bcast_u32(g2, wl);
            uint32_t wpk2 = w32_bcast_u32(pk2, wl);
            uint16_t sv1 = gates[wg1];
            uint16_t sv2 = (wg2 < ng) ? gates[wg2] : 0u;

            if (lane == 0u) {
                gates[wg1] = (uint16_t)wpk1;
                if (wg2 < ng) gates[wg2] = (uint16_t)wpk2;
            }
            __builtin_amdgcn_wave_barrier();

            // Exact 256/256 verification across all 4 chunks in `wires1[wid_p]` (fits 16 KiB LDS!)
            uint32_t err256 = 0u;
            if (lane == 0u) {
                #pragma clang loop unroll(disable)
                for (uint32_t ch = 0u; ch < 4u; ch++) {
                    err256 += eval_slp_chunk64_lds(8u, ng, 8u, ch, gates, out_w, g_lds.u.b.scratch.wires1[wid_p], &cb->aes.target_tt[0][0], 1u);
                }
            }
            err256 = w32_bcast_u32(err256, 0u);
            evals += 4ULL;

            uint32_t keep = 0u;
            uint32_t lg = ng, la = 32u;
            if (err256 == 0u) {
                uint32_t dcnt = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t gi = 0u; gi < ng; gi++) {
                    if (gates[gi] != cb->aes.seed_gates[gi]) dcnt += 1u;
                }
                count_live_slp(8u, ng, 8u, gates, out_w, lg, la);
                uint32_t met = (la << 8) | lg;
                if (dcnt <= 40u && met <= cur_m) {
                    keep = 1u;
                    cur_m = met;
                    accepted_any = 1u;
                    if (met < best_m) {
                        best_m = met;
                        hits += 1ULL;
                        do_emit = 1u;
                        emit_mode = 4u;
                        emit_lg = lg;
                        emit_la = la;
                    }
                }
            }
            if (!keep) {
                if (lane == 0u) {
                    gates[wg1] = sv1;
                    if (wg2 < ng) gates[wg2] = sv2;
                }
                __builtin_amdgcn_wave_barrier();
            }
        }
        step_cnt += 1u;
        if (do_emit) break;
    }

    if (do_emit && lane == 0u) {
        emit_aes_full_record(
            cfg, stats, out_records, warp_gid,
            emit_mode, ng, emit_lg, emit_la, rng, out_w, gates, cb->aes.seed_gates
        );
    }

    // Persist multi-batch AES circuit back to arena `slot->u64[7..38]`!
    if (lane == 0u) {
        slot->u64[0] = rng;
        slot->u64[3] = 0ULL | ((uint64_t)((cur_m >> 8) & 0xFFu) << 32);
        slot->u64[4] = (uint64_t)(cur_m & 0xFFu) | ((uint64_t)best_m << 32);
        uint32_t nflags = (need_base & 1u) | (flags & ~1u);
        slot->u64[5] = (uint64_t)step_cnt | ((uint64_t)nflags << 32);
        uint32_t nq = (ng + 3u) >> 2;
        #pragma clang loop unroll(disable)
        for (uint32_t q = 0u; q < nq; q++) {
            uint64_t gw = 0ULL;
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < 4u; k++) {
                uint32_t gi = q * 4u + k;
                if (gi < ng) gw |= ((uint64_t)gates[gi] << (k << 4));
            }
            slot->u64[7u + q] = gw;
        }
        g_lds.warp_red[wid_p][0] = evals;
        g_lds.warp_red[wid_p][1] = hits;
        g_lds.warp_red[wid_p][2] = sm64_mix(slot->u64[7] ^ (uint64_t)best_m);
        g_lds.warp_red[wid_p][3] = sm64_mix(rng ^ warp_gid);
        g_lds.warp_red[wid_p][4] = (uint64_t)(65535u - (best_m & 0xFFFFu));
        g_lds.warp_red[wid_p][5] = 0ULL;
        g_lds.warp_red[wid_p][6] = 0ULL;
    }
}

// Sub-mode 1: 4-Bit Cryptographic S-Boxes (`SKINNY-4`, `PRESENT`, `PRINCE`, `GF16-INV`)
// ALL 4 seeded + untouched batch-1 baseline + 32-lane steepest-descent + 2-gate peephole!
DEV_INLINE void step_sbox4_warp(
    R3ArenaSlot* slot,
    const R3CombConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint32_t wid_p = pin_u32(warp_id);
    uint32_t sub_id = (uint32_t)(slot->u64[2] >> 32);
    const R3Sbox4Target* t4 = &cb->sbox4[sub_id];
    uint32_t ng = 24u;
    uint16_t* gates = g_lds.u.b.gates[wid_p];
    uint8_t*  out_w = g_lds.u.b.out_w[wid_p];
    uint64_t (*wbuf)[32] = g_lds.u.b.scratch.wbuf[wid_p];

    if (lane < ng) {
        uint64_t gw = slot->u64[7u + (lane >> 2)];
        gates[lane] = (uint16_t)((gw >> ((lane & 3u) << 4)) & 0xFFFFu);
    }
    if (lane < 8u) {
        out_w[lane] = (uint8_t)((slot->u64[6] >> (lane << 3)) & 0xFFu);
    }
    __builtin_amdgcn_wave_barrier();

    uint64_t rng = slot->u64[0];
    uint32_t cur_err = (uint32_t)(slot->u64[3] & 0xFFFFFFFFULL);
    uint32_t best_m = (uint32_t)(slot->u64[4] >> 32);
    uint32_t step_cnt = (uint32_t)(slot->u64[5] & 0xFFFFFFFFULL);
    uint32_t flags = (uint32_t)(slot->u64[5] >> 32);
    uint32_t need_base = flags & 1u;
    uint32_t temp_idx = (flags >> 8) & 15u;
    uint32_t no_imp = (flags >> 20) & 0xFFFu;
    uint32_t cur_E = (cur_err << 10) + (((best_m >> 8) & 0xFFu) << 6) + (best_m & 0xFFu);

    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint32_t do_emit = 0u;
    uint32_t emit_lg = t4->seed_n_gates;
    uint32_t emit_la = t4->seed_n_and;
    uint32_t emit_step = step_cnt;
    uint32_t n_steps = cfg->inner_iters * 4u;

    if (cfg->batch_seq == 1ULL && need_base == 1u) {
        need_base = 0u;
        do_emit = 1u;
        n_steps = 0u;
        hits += 1ULL;
    }

    #pragma clang loop unroll(disable)
    for (uint32_t st = 0u; st < n_steps; st++) {
        uint64_t sd = sm64_next(rng);
        uint64_t ld = sm64_mix(sd ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x5342344C414E4531ULL);

        // Lanes 0..15: single-gate/output mutation; Lanes 16..31: coupled 2-gate peephole rewrite!
        uint32_t w1 = 255u, v1 = 0u, w2 = 255u, v2 = 0u;
        if (lane < 16u) {
            w1 = mod_u32_small((uint32_t)(ld & 0xFFFFULL), ng + 4u);
            if (w1 < ng) {
                uint32_t avail = 4u + w1;
                uint32_t u = mod_u32_small((uint32_t)((ld >> 16) & 0xFFFFULL), avail);
                uint32_t vr = mod_u32_small((uint32_t)((ld >> 32) & 0xFFFFULL), avail - 1u);
                uint32_t v = (vr >= u) ? (vr + 1u) : vr;
                if (u > v) { uint32_t t = u; u = v; v = t; }
                uint32_t op = mod_u32_small((uint32_t)((ld >> 48) & 0xFFULL), 3u);
                v1 = (uint32_t)pack_gate16(op, u, v);
            } else {
                v1 = mod_u32_small((uint32_t)((ld >> 16) & 0xFFFFULL), 4u + ng);
            }
        } else {
            // Coupled 2-gate local peephole (XOR re-association OR coupled (g1, g2) rewrite!)
            uint32_t g1 = mod_u32_small((uint32_t)(ld & 0xFFFFULL), ng);
            uint32_t old1 = (uint32_t)gates[g1];
            uint32_t op1 = old1 & 3u;
            uint32_t u1 = (old1 >> 2) & 127u;
            uint32_t vv1 = (old1 >> 9) & 127u;
            uint32_t did_reassoc = 0u;
            if (op1 != OP_AND && ((ld >> 16) & 1ULL)) {
                uint32_t ch = (u1 >= 4u && ((uint32_t)gates[u1 - 4u] & 3u) != OP_AND) ? u1
                            : ((vv1 >= 4u && ((uint32_t)gates[vv1 - 4u] & 3u) != OP_AND) ? vv1 : 0u);
                uint32_t other = (ch == u1) ? vv1 : u1;
                if (ch >= 4u && other < ch) {
                    uint32_t cg = ch - 4u;
                    uint32_t oc = (uint32_t)gates[cg];
                    uint32_t cu = (oc >> 2) & 127u;
                    uint32_t cv = (oc >> 9) & 127u;
                    uint32_t a = ((ld >> 20) & 1ULL) ? cu : cv;
                    uint32_t c = ((ld >> 20) & 1ULL) ? cv : cu;
                    if (a != other && c != ch) {
                        uint32_t na = (a < other) ? a : other;
                        uint32_t nb = (a < other) ? other : a;
                        uint32_t ru = (ch < c) ? ch : c;
                        uint32_t rv = (ch < c) ? c : ch;
                        w1 = cg; v1 = (uint32_t)pack_gate16(oc & 3u, na, nb);
                        w2 = g1; v2 = (uint32_t)pack_gate16(op1, ru, rv);
                        did_reassoc = 1u;
                    }
                }
            }
            if (!did_reassoc) {
                uint64_t ld2 = sm64_mix(ld ^ 0x50454550484F4C45ULL);
                w1 = g1;
                uint32_t av1 = 4u + w1;
                uint32_t a1 = mod_u32_small((uint32_t)((ld >> 24) & 0xFFFFULL), av1);
                uint32_t b1r = mod_u32_small((uint32_t)((ld >> 40) & 0xFFFFULL), av1 - 1u);
                uint32_t b1 = (b1r >= a1) ? (b1r + 1u) : b1r;
                if (a1 > b1) { uint32_t t = a1; a1 = b1; b1 = t; }
                v1 = (uint32_t)pack_gate16(mod_u32_small((uint32_t)((ld >> 56) & 0xFFULL), 3u), a1, b1);

                uint32_t rem_g = ng - w1;
                w2 = w1 + mod_u32_small((uint32_t)(ld2 & 0xFFFFULL), rem_g + 4u);
                if (w2 == w1) w2 = ng + (uint32_t)((ld2 >> 16) & 3ULL);
                if (w2 < ng) {
                    uint32_t av2 = 4u + w2;
                    uint32_t a2 = mod_u32_small((uint32_t)((ld2 >> 16) & 0xFFFFULL), av2);
                    uint32_t b2r = mod_u32_small((uint32_t)((ld2 >> 32) & 0xFFFFULL), av2 - 1u);
                    uint32_t b2 = (b2r >= a2) ? (b2r + 1u) : b2r;
                    if (a2 > b2) { uint32_t t = a2; a2 = b2; b2 = t; }
                    v2 = (uint32_t)pack_gate16(mod_u32_small((uint32_t)((ld2 >> 48) & 0xFFULL), 3u), a2, b2);
                } else {
                    v2 = mod_u32_small((uint32_t)((ld2 >> 24) & 0xFFFFULL), 4u + ng);
                }
            }
        }

        // Evaluate all 24 gates in bank-conflict-free LDS `wbuf[0..5][32]` (inputs 0..3 inline!)
        uint32_t and_mask = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t g = 0u; g < ng; g++) {
            uint32_t pk = (g == w1) ? v1 : ((g == w2) ? v2 : (uint32_t)gates[g]);
            uint32_t op = pk & 3u;
            uint32_t u = (pk >> 2) & 127u;
            uint32_t v = (pk >> 9) & 127u;
            uint32_t a = get_w16_s4(u, lane, wbuf);
            uint32_t b = get_w16_s4(v, lane, wbuf);
            uint32_t r = (op == OP_AND) ? (a & b) : ((op == OP_XNOR) ? ((~(a ^ b)) & 0xFFFFu) : (a ^ b));
            if (op == OP_AND) and_mask |= (1u << g);
            set_w16_gate(g, r, lane, wbuf);
        }

        uint32_t e = 0u;
        uint32_t live = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t o = 0u; o < 4u; o++) {
            uint32_t ow = (w1 == ng + o) ? v1 : ((w2 == ng + o) ? v2 : (uint32_t)out_w[o]);
            uint32_t tv = (uint32_t)t4->target_tt[o];
            e += (uint32_t)__builtin_popcount((get_w16_s4(ow, lane, wbuf) ^ tv) & 0xFFFFu);
            if (ow >= 4u) live |= (1u << (ow - 4u));
        }
        #pragma clang loop unroll(disable)
        for (int32_t g = (int32_t)ng - 1; g >= 0; g--) {
            if ((live >> (uint32_t)g) & 1u) {
                uint32_t pk = ((uint32_t)g == w1) ? v1 : (((uint32_t)g == w2) ? v2 : (uint32_t)gates[g]);
                uint32_t u = (pk >> 2) & 127u;
                uint32_t v = (pk >> 9) & 127u;
                if (u >= 4u) live |= (1u << (u - 4u));
                if (v >= 4u) live |= (1u << (v - 4u));
            }
        }
        uint32_t lg = (uint32_t)__builtin_popcount(live);
        uint32_t la = (uint32_t)__builtin_popcount(live & and_mask);
        uint32_t cand_E = (e << 10) + (la << 6) + lg;
        uint64_t key = ((uint64_t)cand_E << 32) | ((uint64_t)(ld >> 32) & 0xFFFFFFFFULL);

        uint64_t mk = 0ULL;
        uint32_t wl = 0u;
        w32_argmin_u64(key, lane, mk, wl);
        evals += 32ULL;

        uint32_t win_E = (uint32_t)(mk >> 32);
        uint32_t ww1 = w32_bcast_u32(w1, wl);
        uint32_t wv1 = w32_bcast_u32(v1, wl);
        uint32_t ww2 = w32_bcast_u32(w2, wl);
        uint32_t wv2 = w32_bcast_u32(v2, wl);
        uint32_t win_err = w32_bcast_u32(e, wl);
        uint32_t win_la = w32_bcast_u32(la, wl);
        uint32_t win_lg = w32_bcast_u32(lg, wl);

        uint32_t accept = 0u;
        if (win_E <= cur_E) {
            accept = 1u;
        } else {
            uint32_t dE = (win_E - cur_E) >> 8;
            if (dE == 0u) dE = 1u;
            if (dE > 63u) dE = 63u;
            uint32_t thr = (uint32_t)cb->exp_lut[temp_idx][dE];
            if ((uint32_t)((sd >> 48) & 0xFFFFULL) < thr) accept = 1u;
        }
        step_cnt += 1u;

        if (accept) {
            if (lane == 0u) {
                if (ww1 < ng) gates[ww1] = (uint16_t)wv1;
                else if (ww1 < ng + 4u) out_w[ww1 - ng] = (uint8_t)wv1;
                if (ww2 < ng) gates[ww2] = (uint16_t)wv2;
                else if (ww2 < ng + 4u) out_w[ww2 - ng] = (uint8_t)wv2;
            }
            __builtin_amdgcn_wave_barrier();
            cur_E = win_E;
            cur_err = win_err;
            uint32_t met = (win_err << 16) | (win_la << 8) | win_lg;
            if (met < best_m) {
                best_m = met;
                no_imp = 0u;
                if (win_err == 0u) {
                    hits += 1ULL;
                    do_emit = 1u;
                    emit_lg = win_lg;
                    emit_la = win_la;
                    emit_step = step_cnt;
                    if (lane == 0u) {
                        #pragma clang loop unroll(disable)
                        for (uint32_t q = 0u; q < 6u; q++) {
                            slot->u64[32u + q] = (uint64_t)gates[q * 4u + 0u]
                                               | ((uint64_t)gates[q * 4u + 1u] << 16)
                                               | ((uint64_t)gates[q * 4u + 2u] << 32)
                                               | ((uint64_t)gates[q * 4u + 3u] << 48);
                        }
                        slot->u64[38] = (uint64_t)out_w[0] | ((uint64_t)out_w[1] << 8)
                                      | ((uint64_t)out_w[2] << 16) | ((uint64_t)out_w[3] << 24);
                    }
                    __builtin_amdgcn_wave_barrier();
                    break;
                }
            } else {
                no_imp += 1u;
            }
        } else {
            no_imp += 1u;
        }

        if (no_imp >= 1024u) {
            no_imp = 0u;
            temp_idx = (temp_idx + 1u) & 15u;
            // Restart from best-seen 0-error circuit (with 1-gate escape on odd warps)
            if (lane < ng) {
                uint64_t gw = slot->u64[32u + (lane >> 2)];
                gates[lane] = (uint16_t)((gw >> ((lane & 3u) << 4)) & 0xFFFFu);
            }
            if (lane < 4u) {
                out_w[lane] = (uint8_t)((slot->u64[38] >> (lane << 3)) & 0xFFu);
            }
            __builtin_amdgcn_wave_barrier();
            cur_err = 0u;
            cur_E = (((best_m >> 8) & 0xFFu) << 6) + (best_m & 0xFFu);
        }
    }

    if (do_emit && lane == 0u) {
        emit_sbox_record(
            cfg, stats, out_records, warp_gid,
            1u, sub_id, 2u, 4u, 4u, ng, emit_lg, emit_la, 0u,
            rng, emit_step, out_w, gates, ng
        );
    }

    if (lane == 0u) {
        slot->u64[0] = rng;
        slot->u64[3] = (uint64_t)cur_err | ((uint64_t)((best_m >> 8) & 0xFFu) << 32);
        slot->u64[4] = (uint64_t)(best_m & 0xFFu) | ((uint64_t)best_m << 32);
        uint32_t nflags = (need_base & 1u) | ((temp_idx & 15u) << 8) | ((no_imp & 0xFFFu) << 20);
        slot->u64[5] = (uint64_t)step_cnt | ((uint64_t)nflags << 32);
        slot->u64[6] = (uint64_t)out_w[0] | ((uint64_t)out_w[1] << 8)
                     | ((uint64_t)out_w[2] << 16) | ((uint64_t)out_w[3] << 24);
        #pragma clang loop unroll(disable)
        for (uint32_t q = 0u; q < 6u; q++) {
            slot->u64[7u + q] = (uint64_t)gates[q * 4u + 0u]
                              | ((uint64_t)gates[q * 4u + 1u] << 16)
                              | ((uint64_t)gates[q * 4u + 2u] << 32)
                              | ((uint64_t)gates[q * 4u + 3u] << 48);
        }
        g_lds.warp_red[wid_p][0] = evals;
        g_lds.warp_red[wid_p][1] = hits;
        g_lds.warp_red[wid_p][2] = sm64_mix((uint64_t)best_m ^ slot->u64[6] ^ slot->u64[7]);
        g_lds.warp_red[wid_p][3] = sm64_mix(rng ^ warp_gid);
        g_lds.warp_red[wid_p][4] = (uint64_t)(65535u - ((best_m >> 16) > 63u ? 65535u : ((best_m >> 16) << 8)));
        g_lds.warp_red[wid_p][5] = 0ULL;
        g_lds.warp_red[wid_p][6] = 0ULL;
    }
}

// Sub-mode 2: 6-Bit `GF64-INV` (71G/21A) & Hard Symmetrics (`EXACT_3_6`, `TH_3_6`, `MOD3_0_6`)
// ALL 4 seeded + untouched batch-1 baseline + ALL 32 LANES ACTIVE (ZERO idle lanes!)
DEV_INLINE void step_sbox6_warp(
    R3ArenaSlot* slot,
    const R3CombConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint32_t wid_p = pin_u32(warp_id);
    uint32_t sub_id = (uint32_t)(slot->u64[2] >> 32);
    const R3Sbox6Target* t6 = &cb->sbox6[sub_id];
    uint32_t n_in = 6u;
    uint32_t n_out = t6->n_out;
    uint32_t is_gf64 = (sub_id == 0u) ? 1u : 0u;
    uint32_t ng = is_gf64 ? t6->seed_n_gates : 24u;

    uint16_t* gates = g_lds.u.b.gates[wid_p];
    uint8_t*  out_w = g_lds.u.b.out_w[wid_p];
    uint64_t (*wbuf)[32] = g_lds.u.b.scratch.wbuf[wid_p];

    #pragma clang loop unroll(disable)
    for (uint32_t g = lane; g < ng; g += 32u) {
        uint64_t gw = slot->u64[7u + (g >> 2)];
        gates[g] = (uint16_t)((gw >> ((g & 3u) << 4)) & 0xFFFFu);
    }
    if (lane < 8u) {
        out_w[lane] = (uint8_t)((slot->u64[6] >> (lane << 3)) & 0xFFu);
    }
    __builtin_amdgcn_wave_barrier();

    uint64_t rng = slot->u64[0];
    uint32_t cur_err = (uint32_t)(slot->u64[3] & 0xFFFFFFFFULL);
    uint32_t cur_m = ((uint32_t)(slot->u64[3] >> 32) << 8) | (uint32_t)(slot->u64[4] & 0xFFULL);
    uint32_t best_m = (uint32_t)(slot->u64[4] >> 32);
    uint32_t step_cnt = (uint32_t)(slot->u64[5] & 0xFFFFFFFFULL);
    uint32_t flags = (uint32_t)(slot->u64[5] >> 32);
    uint32_t need_base = flags & 1u;
    uint32_t temp_idx = (flags >> 8) & 15u;
    uint32_t no_imp = (flags >> 20) & 0xFFFu;
    uint32_t cur_E = (cur_err << 10) + (((best_m >> 8) & 0xFFu) << 6) + (best_m & 0xFFu);

    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint32_t do_emit = 0u;
    uint32_t emit_lg = t6->seed_n_gates;
    uint32_t emit_la = t6->seed_n_and;
    uint32_t gf64_steps = cfg->inner_iters >> 2;
    if (gf64_steps == 0u) gf64_steps = 1u;
    if (gf64_steps > 16u) gf64_steps = 16u;
    uint32_t n_steps = is_gf64 ? gf64_steps : (cfg->inner_iters * 2u);

    if (cfg->batch_seq == 1ULL && need_base == 1u) {
        need_base = 0u;
        do_emit = 1u;
        n_steps = 0u;
        hits += 1ULL;
    }

    if (is_gf64) {
        // GF(2^6) inversion (71G/21A): ALL 32 lanes screen 32 parallel rewrites + exact 64/64 verify!
        #pragma clang loop unroll(disable)
        for (uint32_t st = 0u; st < n_steps; st++) {
            uint64_t sd = sm64_next(rng);
            uint64_t ld = sm64_mix(sd ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x474636344C414E45ULL);

            uint32_t g1 = mod_u32_small((uint32_t)(ld & 0xFFFFULL), ng);
            uint32_t g2 = 255u;
            uint32_t old1 = (uint32_t)gates[g1];
            uint32_t op = old1 & 3u;
            uint32_t u = (old1 >> 2) & 127u;
            uint32_t v = (old1 >> 9) & 127u;
            uint32_t avail = n_in + g1;
            uint32_t mk = (uint32_t)((ld >> 16) & 3ULL);
            uint32_t pk1 = old1;
            uint32_t pk2 = 0u;

            if (mk == 0u && op != OP_AND) {
                uint32_t ch = (u >= n_in && ((uint32_t)gates[u - n_in] & 3u) != OP_AND) ? u
                            : ((v >= n_in && ((uint32_t)gates[v - n_in] & 3u) != OP_AND) ? v : 0u);
                uint32_t other = (ch == u) ? v : u;
                if (ch >= n_in && other < ch) {
                    uint32_t cg = ch - n_in;
                    uint32_t oc = (uint32_t)gates[cg];
                    uint32_t cu = (oc >> 2) & 127u;
                    uint32_t cv = (oc >> 9) & 127u;
                    uint32_t a1 = ((ld >> 24) & 1ULL) ? cu : cv;
                    uint32_t c1 = ((ld >> 24) & 1ULL) ? cv : cu;
                    if (a1 != other && c1 != ch) {
                        uint32_t na = (a1 < other) ? a1 : other;
                        uint32_t nb = (a1 < other) ? other : a1;
                        uint32_t ru = (ch < c1) ? ch : c1;
                        uint32_t rv = (ch < c1) ? c1 : ch;
                        g2 = cg;
                        pk2 = (uint32_t)pack_gate16(oc & 3u, na, nb);
                        pk1 = (uint32_t)pack_gate16(op, ru, rv);
                    }
                }
            }
            if (pk1 == old1) {
                uint32_t nu = u, nv = v, nop = op;
                if (mk == 1u) {
                    nop = (op == OP_AND) ? (((ld >> 24) & 1ULL) ? OP_XNOR : OP_XOR)
                                         : mod_u32_small((uint32_t)((ld >> 24) & 0xFFULL), 3u);
                } else if (mk == 2u) {
                    nu = mod_u32_small((uint32_t)((ld >> 24) & 0xFFFFULL), avail);
                    if (nu == nv) nu = (nu + 1u < avail) ? (nu + 1u) : 0u;
                } else {
                    nv = mod_u32_small((uint32_t)((ld >> 24) & 0xFFFFULL), avail);
                    if (nv == nu) nv = (nv + 1u < avail) ? (nv + 1u) : 0u;
                }
                if (nu > nv) { uint32_t t = nu; nu = nv; nv = t; }
                pk1 = (uint32_t)pack_gate16(nop, nu, nv);
            }

            uint32_t pass2 = 0u;
            if (pk1 != old1 || g2 != 255u) {
                pass2 = 1u;
                #pragma clang loop unroll(disable)
                for (uint32_t ps = 0u; ps < 4u; ps++) {
                    uint32_t ep = eval_slp_pair2_lane(
                        n_in, ng, n_out, gates, out_w,
                        g1, pk1, g2, pk2, t6->target_tt, 0u, ps, lane, wbuf
                    );
                    if (ep != 0u) { pass2 = 0u; break; }
                }
            }
            evals += 32ULL;

            uint32_t pmask = (uint32_t)__builtin_amdgcn_ballot_w32(pass2 != 0u);
            uint32_t accepted_any = 0u;
            uint32_t tries = 0u;
            #pragma clang loop unroll(disable)
            while (pmask != 0u && !accepted_any && tries < 4u) {
                uint32_t wl = (uint32_t)__builtin_ctz(pmask);
                pmask &= pmask - 1u;
                tries += 1u;

                uint32_t wg1 = w32_bcast_u32(g1, wl);
                uint32_t wpk1 = w32_bcast_u32(pk1, wl);
                uint32_t wg2 = w32_bcast_u32(g2, wl);
                uint32_t wpk2 = w32_bcast_u32(pk2, wl);
                uint16_t sv1 = gates[wg1];
                uint16_t sv2 = (wg2 < ng) ? gates[wg2] : 0u;
                if (lane == 0u) {
                    gates[wg1] = (uint16_t)wpk1;
                    if (wg2 < ng) gates[wg2] = (uint16_t)wpk2;
                }
                __builtin_amdgcn_wave_barrier();

                uint32_t err64 = 0u;
                if (lane == 0u) {
                    err64 = eval_slp_chunk64_lds(n_in, ng, n_out, 0u, gates, out_w, g_lds.u.b.scratch.wires1[wid_p], t6->target_tt, 0u);
                }
                err64 = w32_bcast_u32(err64, 0u);
                evals += 1ULL;

                uint32_t keep = 0u;
                if (err64 == 0u) {
                    uint32_t lg = 0u, la = 0u;
                    count_live_slp(n_in, ng, n_out, gates, out_w, lg, la);
                    uint32_t met = (la << 8) | lg;
                    if (met <= cur_m) {
                        keep = 1u;
                        cur_m = met;
                        accepted_any = 1u;
                        if (met < best_m) {
                            best_m = met;
                            hits += 1ULL;
                            do_emit = 1u;
                            emit_lg = lg;
                            emit_la = la;
                        }
                    }
                }
                if (!keep) {
                    if (lane == 0u) {
                        gates[wg1] = sv1;
                        if (wg2 < ng) gates[wg2] = sv2;
                    }
                    __builtin_amdgcn_wave_barrier();
                }
            }
            step_cnt += 1u;
            if (do_emit) break;
        }
    } else {
        // 6-bit Hard Symmetrics (`EXACT_3_6`, `TH_3_6`, `MOD3_0_6`):
        // ALL 32 lanes evaluate 32 parallel candidates across ALL 64/64 inputs (4 x 16-bit passes)!
        uint64_t tgt64 = t6->target_tt[0];
        #pragma clang loop unroll(disable)
        for (uint32_t st = 0u; st < n_steps; st++) {
            uint64_t sd = sm64_next(rng);
            uint64_t ld = sm64_mix(sd ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x53594D364C414E45ULL);

            uint32_t w1 = mod_u32_small((uint32_t)(ld & 0xFFFFULL), ng + 1u);
            uint32_t v1 = 0u;
            if (w1 < ng) {
                uint32_t avail = n_in + w1;
                uint32_t u = mod_u32_small((uint32_t)((ld >> 16) & 0xFFFFULL), avail);
                uint32_t vr = mod_u32_small((uint32_t)((ld >> 32) & 0xFFFFULL), avail - 1u);
                uint32_t v = (vr >= u) ? (vr + 1u) : vr;
                if (u > v) { uint32_t t = u; u = v; v = t; }
                uint32_t op = mod_u32_small((uint32_t)((ld >> 48) & 0xFFULL), 3u);
                v1 = (uint32_t)pack_gate16(op, u, v);
            } else {
                v1 = mod_u32_small((uint32_t)((ld >> 16) & 0xFFFFULL), n_in + ng);
            }

            uint32_t e = 0u;
            uint32_t and_mask = 0u;
            uint32_t ow = (w1 == ng) ? v1 : (uint32_t)out_w[0];
            #pragma clang loop unroll(disable)
            for (uint32_t p = 0u; p < 4u; p++) {
                // 16-input chunk p in 0..3: inputs 0..5 inline via get_w16_s6, 24 gates in wbuf[0..5]!
                #pragma clang loop unroll(disable)
                for (uint32_t g = 0u; g < ng; g++) {
                    uint32_t pk = (g == w1) ? v1 : (uint32_t)gates[g];
                    uint32_t op = pk & 3u;
                    uint32_t u = (pk >> 2) & 127u;
                    uint32_t v = (pk >> 9) & 127u;
                    uint32_t a = get_w16_s6(u, p, lane, wbuf);
                    uint32_t b = get_w16_s6(v, p, lane, wbuf);
                    uint32_t r = (op == OP_AND) ? (a & b) : ((op == OP_XNOR) ? ((~(a ^ b)) & 0xFFFFu) : (a ^ b));
                    if (p == 0u && op == OP_AND) and_mask |= (1u << g);
                    set_w16_gate(g, r, lane, wbuf);
                }
                uint32_t got16 = get_w16_s6(ow, p, lane, wbuf);
                uint32_t exp16 = (uint32_t)((tgt64 >> (p << 4)) & 0xFFFFULL);
                e += (uint32_t)__builtin_popcount((got16 ^ exp16) & 0xFFFFu);
            }

            uint32_t live = (ow >= n_in) ? (1u << (ow - n_in)) : 0u;
            #pragma clang loop unroll(disable)
            for (int32_t g = (int32_t)ng - 1; g >= 0; g--) {
                if ((live >> (uint32_t)g) & 1u) {
                    uint32_t pk = ((uint32_t)g == w1) ? v1 : (uint32_t)gates[g];
                    uint32_t u = (pk >> 2) & 127u;
                    uint32_t v = (pk >> 9) & 127u;
                    if (u >= n_in) live |= (1u << (u - n_in));
                    if (v >= n_in) live |= (1u << (v - n_in));
                }
            }
            uint32_t lg = (uint32_t)__builtin_popcount(live);
            uint32_t la = (uint32_t)__builtin_popcount(live & and_mask);
            uint32_t cand_E = (e << 10) + (la << 6) + lg;
            uint64_t key = ((uint64_t)cand_E << 32) | ((uint64_t)(ld >> 32) & 0xFFFFFFFFULL);

            uint64_t mk = 0ULL;
            uint32_t wl = 0u;
            w32_argmin_u64(key, lane, mk, wl);
            evals += 32ULL;

            uint32_t win_E = (uint32_t)(mk >> 32);
            uint32_t ww1 = w32_bcast_u32(w1, wl);
            uint32_t wv1 = w32_bcast_u32(v1, wl);
            uint32_t win_err = w32_bcast_u32(e, wl);
            uint32_t win_la = w32_bcast_u32(la, wl);
            uint32_t win_lg = w32_bcast_u32(lg, wl);

            uint32_t accept = 0u;
            if (win_E <= cur_E) {
                accept = 1u;
            } else {
                uint32_t dE = (win_E - cur_E) >> 8;
                if (dE == 0u) dE = 1u;
                if (dE > 63u) dE = 63u;
                uint32_t thr = (uint32_t)cb->exp_lut[temp_idx][dE];
                if ((uint32_t)((sd >> 48) & 0xFFFFULL) < thr) accept = 1u;
            }
            step_cnt += 1u;

            if (accept) {
                if (lane == 0u) {
                    if (ww1 < ng) gates[ww1] = (uint16_t)wv1;
                    else out_w[0] = (uint8_t)wv1;
                }
                __builtin_amdgcn_wave_barrier();
                cur_E = win_E;
                cur_err = win_err;
                uint32_t met = (win_err << 16) | (win_la << 8) | win_lg;
                if (met < best_m) {
                    best_m = met;
                    no_imp = 0u;
                    if (win_err == 0u) {
                        hits += 1ULL;
                        do_emit = 1u;
                        emit_lg = win_lg;
                        emit_la = win_la;
                        break;
                    }
                } else {
                    no_imp += 1u;
                }
            } else {
                no_imp += 1u;
            }

            if (no_imp >= 1024u) {
                no_imp = 0u;
                temp_idx = (temp_idx + 1u) & 15u;
                if (lane < ng) {
                    gates[lane] = (lane < t6->seed_n_gates) ? t6->seed_gates[lane] : pack_gate16(OP_XOR, 0u, 1u);
                }
                if (lane == 0u) out_w[0] = t6->seed_out_wires[0];
                __builtin_amdgcn_wave_barrier();
                cur_err = 0u;
                cur_E = (t6->seed_n_and << 6) + t6->seed_n_gates;
            }
        }
    }

    if (do_emit && lane == 0u) {
        emit_sbox_record(
            cfg, stats, out_records, warp_gid,
            2u, sub_id, 3u, n_in, n_out, ng, emit_lg, emit_la, 0u,
            rng, step_cnt, out_w, gates, ng
        );
    }

    if (lane == 0u) {
        slot->u64[0] = rng;
        uint32_t save_la = is_gf64 ? ((cur_m >> 8) & 0xFFu) : ((best_m >> 8) & 0xFFu);
        uint32_t save_lg = is_gf64 ? (cur_m & 0xFFu) : (best_m & 0xFFu);
        slot->u64[3] = (uint64_t)cur_err | ((uint64_t)save_la << 32);
        slot->u64[4] = (uint64_t)save_lg | ((uint64_t)best_m << 32);
        uint32_t nflags = (need_base & 1u) | ((temp_idx & 15u) << 8) | ((no_imp & 0xFFFu) << 20);
        slot->u64[5] = (uint64_t)step_cnt | ((uint64_t)nflags << 32);
        uint64_t owp = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t o = 0u; o < 8u; o++) owp |= ((uint64_t)out_w[o] << (o << 3));
        slot->u64[6] = owp;
        uint32_t n_q = (ng + 3u) >> 2;
        #pragma clang loop unroll(disable)
        for (uint32_t q = 0u; q < n_q; q++) {
            uint64_t gw = 0ULL;
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < 4u; k++) {
                uint32_t gi = q * 4u + k;
                if (gi < ng) gw |= ((uint64_t)gates[gi] << (k << 4));
            }
            slot->u64[7u + q] = gw;
        }
        g_lds.warp_red[wid_p][0] = evals;
        g_lds.warp_red[wid_p][1] = hits;
        g_lds.warp_red[wid_p][2] = sm64_mix((uint64_t)best_m ^ owp ^ slot->u64[7]);
        g_lds.warp_red[wid_p][3] = sm64_mix(rng ^ warp_gid);
        g_lds.warp_red[wid_p][4] = (uint64_t)(65535u - (best_m & 0xFFFFu));
        g_lds.warp_red[wid_p][5] = 0ULL;
        g_lds.warp_red[wid_p][6] = 0ULL;
    }
}

// ============================================================================
// Block-Level Reduction Helper
// ============================================================================

DEV void reduce_warps_to_stats(uint32_t lid, uint32_t n_warps, R2BatchStats* stats) {
    __builtin_amdgcn_s_barrier();
    if (lid == 0u) {
        uint64_t ev = 0ULL, ht = 0ULL, xlo = 0ULL, xhi = 0ULL, ma = 0ULL, mb = 0ULL, er = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t w = 0u; w < n_warps; w++) {
            ev  += g_lds.warp_red[w][0];
            ht  += g_lds.warp_red[w][1];
            xlo ^= g_lds.warp_red[w][2];
            xhi ^= g_lds.warp_red[w][3];
            if (g_lds.warp_red[w][4] > ma) ma = g_lds.warp_red[w][4];
            mb  += g_lds.warp_red[w][5];
            if (g_lds.warp_red[w][6] > er) er = g_lds.warp_red[w][6];
        }
        __atomic_fetch_add(&stats->evals_completed, ev, __ATOMIC_RELAXED);
        __atomic_fetch_add(&stats->hits_total, ht, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_lo, xlo, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_hi, xhi, __ATOMIC_RELAXED);
        __atomic_fetch_max(&stats->metric_a, ma, __ATOMIC_RELAXED);
        __atomic_fetch_add(&stats->metric_b, mb, __ATOMIC_RELAXED);
        if (er != 0ULL) __atomic_fetch_max(&stats->error_code, er, __ATOMIC_RELAXED);
    }
}

// ============================================================================
// Kernel 1: r2_init_state — Initialize All Active Persistent 512-B Warp Slots
// ============================================================================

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

    uint32_t lane = lid & 31u;
    uint32_t warp_id = lid >> 5;
    uint32_t n_warps = cfg->block_threads >> 5;
    uint64_t warp_gid = (uint64_t)wgid * (uint64_t)n_warps + (uint64_t)warp_id;

    const R3CombConstBuf* cb = reinterpret_cast<const R3CombConstBuf*>(const_buf);
    R3ArenaSlot* arena = reinterpret_cast<R3ArenaSlot*>(state_arena);
    R3ArenaSlot* slot = &arena[warp_gid];

    if ((wgid & 1u) == 0u) {
        uint32_t wg_a = wgid >> 1;
        uint32_t ridx = sched_ramsey_ridx(wg_a);
        init_ramsey_warp(slot, cb, cfg->seed_u64, warp_gid, wg_a, warp_id, ridx, lane);
    } else {
        uint32_t wg_b = wgid >> 1;
        uint32_t cidx = 0u, sub_id = 0u;
        sched_sbox_target(wg_b, cidx, sub_id);
        init_sbox_warp(slot, cb, cfg->seed_u64, warp_gid, wg_b, warp_id, cidx, sub_id, lane);
    }

    if (lane == 0u) {
        __atomic_fetch_add(&stats->evals_completed, 1ULL, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_lo, slot->u64[0], __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_hi, sm64_mix(slot->u64[2] ^ warp_gid), __ATOMIC_RELAXED);
    }
}

// ============================================================================
// Kernel 2: r2_step_batch — Persistent Dual-Track High-Duty-Cycle Harvester
// ============================================================================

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

    if (lane == 0u) {
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < 7u; k++) g_lds.warp_red[warp_id][k] = 0ULL;
    }

    const R3CombConstBuf* cb = reinterpret_cast<const R3CombConstBuf*>(const_buf);
    R3ArenaSlot* arena = reinterpret_cast<R3ArenaSlot*>(state_arena);
    R3ArenaSlot* slot = &arena[warp_gid];

    if ((wgid & 1u) == 0u) {
        step_ramsey_warp(slot, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
    } else {
        uint32_t cidx = (uint32_t)(slot->u64[2] & 0xFFFFFFFFULL);
        uint32_t sub_id = (uint32_t)(slot->u64[2] >> 32);
        if (cidx == 0u && sub_id == 0u) {
            step_aes_linear_warp(slot, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
        } else if (cidx == 0u && sub_id == 1u) {
            step_aes_full_warp(slot, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
        } else if (cidx == 1u) {
            step_sbox4_warp(slot, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
        } else {
            step_sbox6_warp(slot, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
        }
    }

    reduce_warps_to_stats(lid, n_warps, stats);
}
