// ============================================================================
// Round-4 Slot-2 90%-Duty-Cycle Pure-Silicon Native Discovery Engine
// (`hunts_r3/silicon_native/r3_silicon_native.hip`, `hunt_id = 3`, Slot 2)
//
// ROUND-4 UPGRADES (Open ETP n>=5, Open bool7 MC Frontier, Hard Crypto/ISA BV):
//   * kind_id = 1 (wgid mod 20 in 0..6,  35% of WGs):
//       Adversarial Equational Theory Conjecture & Minimal Separating Model
//       Engine. Screens ALL 16 order-2 magmas, `order3_bank[128]`, AND
//       `order4_bank[128]` (curated non-isomorphic order-4 magmas) on-device
//       in Wave32 parallel BEFORE Phase 2 (`6` n=3 + `10` n=4 + `6` n=5 +
//       `4` n=6 + `3` n=7 + `3` n=8 HC lanes), seeded with curated
//       `etp_law_pool[64]` so GPU actively hunts genuine sharp n >= 5..8
//       separations & deep >= 6-step universal magma theorems!
//   * kind_id = 2 (wgid mod 20 in 7..13, 35% of WGs):
//       Dual Boolean-Hypercube Exact Minimum-Circuit & Multiplicative
//       Complexity Pareto Engine:
//         - m20 in {7, 8}  (10% GPU): bool6 (n=6, 64-bit, s <= 14 gates)
//         - m20 in {9..13} (25% GPU): bool7 (n=7, 128-bit lo/hi, s <= 16 gates,
//           2-pass 64-bit LDS evaluation, register 7-stage Mobius ANF,
//           Wave32 128-point integer FWHT & Wiener-Khinchin AC!)
//   * kind_id = 3 (wgid mod 20 in 14..19, 30% of WGs):
//       Hard Cryptographic / ISA Bit-Slice Circuit Minimization (`s = 2..12`
//       ops over `{+, -, *, ^, &, |, ~, <<, >>, clmul_lo}`, inputs `{x,y,0,1}`,
//       W in {8, 16, 32, 64}, in_width in {4, 8, 64}): 6 hard crypto/ISA targets
//       (`aes_xtime8`, `popcount8`, `gf16_mul`, `sat_add_u8`, `ctz4`,
//       `sbox4_present_bit0`) + 2 regression guards (`branchless_avg_floor_u64`,
//       `morton_interleave_4`).
//
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32, frozen R2_ABI_V1).
// Hard ISA Gates: 0 FP/BF16, 0 v_div, 0 scratch/spills, VGPR <= 96,
// LDS <= 32,768 B (actual 31,168 B), 100% bit-exact deterministic CPU replay!
// ============================================================================

#include "../../hunts_r2/native/r2_abi.h"

#define DEV static inline __attribute__((device))
#define SHARED __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(64, 256)))

// ----------------------------------------------------------------------------
// Constants & Error Codes
// ----------------------------------------------------------------------------

static constexpr uint64_t R3_NATIVE_CONST_MAGIC       = 0x52334E4154495601ULL;
static constexpr uint32_t R3_NATIVE_CONST_VERSION     = 3u;
static constexpr uint64_t R3_NATIVE_CONST_TOTAL_BYTES = 8192ULL;
static constexpr uint32_t R3_N_ORDER3_BANK            = 128u;
static constexpr uint32_t R3_N_ORDER4_BANK            = 128u;
static constexpr uint32_t R3_N_ETP_LAW_POOL           = 64u;
static constexpr uint32_t R3_N_BV_TARGETS             = 8u;
static constexpr uint32_t R3_MAX_BV_INSTS             = 12u;
static constexpr uint32_t R3_MAX_BOOL6_GATES          = 14u;
static constexpr uint32_t R3_MAX_BOOL7_GATES          = 16u;

static constexpr uint32_t R3_HUNT_ID_NATIVE           = 3u;
static constexpr uint32_t R3_KIND_EQ_THEORY           = 1u;
static constexpr uint32_t R3_KIND_BOOL6_PARETO        = 2u;
static constexpr uint32_t R3_KIND_BV_SUPEROPT         = 3u;

static constexpr uint64_t R3_ARENA_INIT_MAGIC_HI      = 0x52334E4100000000ULL;
static constexpr uint32_t MAX_WARPS_PER_BLK           = 8u;
static constexpr uint32_t MAX_EMIT_PER_BATCH          = 40u;

static constexpr uint64_t ERR_BAD_MAGIC               = 1ULL;
static constexpr uint64_t ERR_BAD_HUNT_ID             = 2ULL;
static constexpr uint64_t ERR_BAD_ARENA               = 3ULL;
static constexpr uint64_t ERR_BAD_CONST               = 4ULL;
static constexpr uint64_t ERR_BAD_BLOCK               = 5ULL;

// ----------------------------------------------------------------------------
// Constant Buffer Layout (`8,192 B` exact, matches build_const_r3_native.py v3)
// ----------------------------------------------------------------------------

struct R3NativeConstHeader {
    uint64_t magic;
    uint32_t version;
    uint32_t n_tree_shapes;
    uint32_t n_bv_vecs;
    uint32_t n_var_subs;
    uint64_t total_bytes;
    uint64_t reserved[4];                 // [0]=128(o3), [1]=8(bv), [2]=128(o4), [3]=64(etp)
};

struct R3NativeConstBuf {
    R3NativeConstHeader hdr;                    //    0..  63 (  64 B)
    uint32_t tree_shapes[32];                   //   64.. 191 ( 128 B)
    uint32_t mirror_idx[32];                    //  192.. 319 ( 128 B)
    uint32_t shape_off[8];                      //  320.. 351 (  32 B)
    uint32_t shape_cnt[8];                      //  352.. 383 (  32 B)
    uint64_t anf_deg_mask[8];                   //  384.. 447 (  64 B)
    uint64_t bool6_var_tt[8];                   //  448.. 511 (  64 B)
    uint64_t bv_vecs[64][3];                    //  512..2047 (1536 B)
    uint8_t  var_sub_27[32][4];                 // 2048..2175 ( 128 B)
    uint32_t order3_bank[R3_N_ORDER3_BANK];     // 2176..2687 ( 512 B)
    uint64_t bv_target_out[R3_N_BV_TARGETS][64];// 2688..6783 (4096 B)
    uint64_t bv_target_meta[R3_N_BV_TARGETS][4];// 6784..7039 ( 256 B) [width, out_mask, in_mask, n_vars]
    uint32_t order4_bank[R3_N_ORDER4_BANK];     // 7040..7551 ( 512 B)
    uint64_t etp_law_pool[R3_N_ETP_LAW_POOL];   // 7552..8063 ( 512 B)
    uint64_t reserved_pad[16];                  // 8064..8191 ( 128 B)
};

static_assert(sizeof(R3NativeConstHeader) == 64u, "R3NativeConstHeader must be 64 B");
static_assert(sizeof(R3NativeConstBuf) == R3_NATIVE_CONST_TOTAL_BYTES, "R3NativeConstBuf must be 8192 B");

// ----------------------------------------------------------------------------
// Persistent 4,096-Byte Per-Warp Arena Slot (Zero Cross-Warp Races!)
// ----------------------------------------------------------------------------

struct R3Track1State {
    uint32_t archive_tbl[96][8];          // 3072 B: 96 adversarial finite magmas (n=4..8)
    uint32_t archive_cur[8];              //   32 B: per-order round-robin cursors [wn - 4u]
    uint64_t eq_pool[32];                 //  256 B: persistent pool of non-degenerate laws
    uint64_t pad1[20];                    //  160 B
};

struct R3Track2State {
    uint16_t pareto_s[2][5][13];          //  260 B: best (s, mc, ac) per (bal, deg-2, NL-16)
    uint16_t pareto_mc[2][5][13];         //  260 B: best (mc, s, ac) per (bal, deg-2, NL-16)
    uint16_t pad_p[4];                    //    8 B
    uint64_t pop_gates[64][4];            // 2048 B: 64-circuit persistent population (bool6)
    uint64_t pop_tt[64];                  //  512 B: cached truth tables
    uint64_t pad2[54];                    //  432 B
};

struct R3Track2B7State {
    uint16_t pareto_s[2][5][17];          //  340 B: best (s, mc, ac) per (bal, deg-3, NL-40)
    uint16_t pareto_mc[2][5][17];         //  340 B: best (mc, s, ac) per (bal, deg-3, NL-40)
    uint64_t pop_gates[48][4];            // 1536 B: 48-circuit persistent population (s <= 16)
    uint64_t pop_meta[48];                //  384 B: packed (ng, nl, deg, mc, bal, wt)
    uint64_t pop_tt[48][2];               //  768 B: cached 128-bit truth tables (lo, hi)
    uint64_t pad_b7[19];                  //  152 B
};

struct R3BvPopEntry {
    uint64_t w0;                          // insts 0..4 (0..59) | len (60..63, 1..12)
    uint64_t w1;                          // insts 5..9 (0..59) | tgt_id (60..63)
    uint64_t w2;                          // insts 10..11 (0..23) | carry(24) | vm(25..26) | fit_key(32..63)
};

struct R3Track3State {
    R3BvPopEntry pop[128];                // 3072 B: [0..63]=elite pool, [64..127]=diverse pool
    uint32_t     best_exact_s;            //    4 B: smallest 64/64 exact live gate count (init 0xFFFFFFFF)
    uint32_t     best_err_bits;           //    4 B: lowest fast-16 Hamming error
    uint32_t     tgt_id;                  //    4 B: assigned fixed hard target in 0..7
    uint32_t     pad_u32;                 //    4 B
    uint64_t     best_w0;                 //    8 B
    uint64_t     best_w1;                 //    8 B
    uint64_t     best_w2;                 //    8 B
    uint64_t     pad3[51];                //  408 B
};

struct alignas(64) R3NativeWarpSlot {
    uint64_t rng_state;                   // u64[0]
    uint64_t init_magic_kind;             // u64[1]
    uint64_t step_counter;                // u64[2]
    uint64_t emit_count;                  // u64[3]
    uint64_t aux_a;                       // u64[4]
    uint64_t aux_b;                       // u64[5]
    uint64_t seen_cursor;                 // u64[6]
    uint64_t best_score;                  // u64[7]
    uint64_t seen_sigs[64];               // u64[8..71] (512 B)
    union {
        R3Track1State   t1;
        R3Track2State   t2;
        R3Track2B7State t2b7;
        R3Track3State   t3;
        uint64_t        raw[440];
    } u;                                  // 3520 B
};

static_assert(sizeof(R3Track1State) == 3520u, "R3Track1State must be 3520 B");
static_assert(sizeof(R3Track2State) == 3520u, "R3Track2State must be 3520 B");
static_assert(sizeof(R3Track2B7State) == 3520u, "R3Track2B7State must be 3520 B");
static_assert(sizeof(R3Track3State) == 3520u, "R3Track3State must be 3520 B");
static_assert(sizeof(R3NativeWarpSlot) == 4096u, "R3NativeWarpSlot must be 4096 B");

// ----------------------------------------------------------------------------
// Shared LDS Union (`31,168 B <= 32,768 B`, ZERO Register Spills, VGPR <= 96!)
// ----------------------------------------------------------------------------

struct R3LdsEq {
    uint32_t cand_tbl[MAX_WARPS_PER_BLK][32][8]; //  8,192 B
};

struct R3LdsBool {
    uint64_t wires[MAX_WARPS_PER_BLK][32][15];   // 30,720 B (bool6 s<=14 AND bool7 2-pass s<=16!)
};

struct R3LdsBv {
    uint64_t wires[MAX_WARPS_PER_BLK][32][12];   // 24,576 B (zero VGPR wire array!)
};

struct R3BlockLds {
    union {
        R3LdsEq   eq;
        R3LdsBool bl;
        R3LdsBv   bv;
    } u;
    uint64_t warp_red[MAX_WARPS_PER_BLK][7];     //    448 B
};

static_assert(sizeof(R3BlockLds) == 31168u, "R3BlockLds must be 31168 B");
static_assert(sizeof(R3BlockLds) <= 32768u, "R3BlockLds must fit in 32 KiB");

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

DEV uint32_t w32_bcast_u32(uint32_t val, uint32_t src_lane) {
    return (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(src_lane << 2), (int32_t)val);
}

DEV uint64_t w32_bcast_u64(uint64_t val, uint32_t src_lane) {
    uint32_t lo = w32_bcast_u32((uint32_t)(val & 0xFFFFFFFFULL), src_lane);
    uint32_t hi = w32_bcast_u32((uint32_t)(val >> 32), src_lane);
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

DEV uint32_t w32_sum_u32(uint32_t val, uint32_t lane) {
    #pragma clang loop unroll(disable)
    for (uint32_t d = 16u; d > 0u; d >>= 1) {
        val += (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ d) << 2), (int32_t)val);
    }
    return val;
}

DEV int32_t w32_max_i32(int32_t val, uint32_t lane) {
    #pragma clang loop unroll(disable)
    for (uint32_t d = 16u; d > 0u; d >>= 1) {
        int32_t peer = __builtin_amdgcn_ds_bpermute((int32_t)((lane ^ d) << 2), val);
        if (peer > val) val = peer;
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

DEV uint32_t wgid_to_kind(uint32_t wgid) {
    uint32_t m20 = mod_u32_small(wgid, 20u);
    if (m20 < 7u) return R3_KIND_EQ_THEORY;
    if (m20 < 14u) return R3_KIND_BOOL6_PARETO;
    return R3_KIND_BV_SUPEROPT;
}

DEV bool wgid_is_bool7(uint32_t wgid) {
    uint32_t m20 = mod_u32_small(wgid, 20u);
    return (m20 >= 9u && m20 < 14u);
}

DEV bool check_and_mark_seen(R3NativeWarpSlot* slot, uint64_t sig) {
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 64u; i++) {
        if (slot->seen_sigs[i] == sig) return false;
    }
    uint32_t idx = (uint32_t)(slot->seen_cursor & 63ULL);
    slot->seen_sigs[idx] = sig;
    slot->seen_cursor += 1ULL;
    return true;
}

DEV uint32_t track_soft_cap(const R2DispatchConfig* cfg, uint32_t kind) {
    uint64_t total_warps = (uint64_t)cfg->grid_blocks * (uint64_t)(cfg->block_threads >> 5);
    uint32_t cap = cfg->max_out_records;
    if ((uint64_t)cap >= total_warps) {
        return (cap > MAX_EMIT_PER_BATCH) ? MAX_EMIT_PER_BATCH : cap;
    }
    if (cap > 16u) cap = 16u;
    if (kind == R3_KIND_BOOL6_PARETO) {
        uint32_t c2 = cap >> 1;
        return (c2 > 0u) ? c2 : 1u;
    }
    if (kind == R3_KIND_EQ_THEORY) {
        uint32_t c1 = (cap * 3u) >> 2;
        return (c1 > 0u) ? c1 : 1u;
    }
    return cap;
}

DEV uint32_t claim_out_slot(uint64_t* counter_ptr, uint32_t max_out, uint32_t soft_cap) {
    uint32_t cap = (max_out < soft_cap) ? max_out : soft_cap;
    if (cap > MAX_EMIT_PER_BATCH) cap = MAX_EMIT_PER_BATCH;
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
    if (cfg->hunt_id != R3_HUNT_ID_NATIVE) return ERR_BAD_HUNT_ID;
    if (cfg->block_threads < 32u || cfg->block_threads > 256u || (cfg->block_threads & 31u) != 0u) return ERR_BAD_BLOCK;
    uint64_t total_warps = (uint64_t)cfg->grid_blocks * (uint64_t)(cfg->block_threads >> 5);
    if (total_warps == 0ULL || cfg->arena_bytes < total_warps * 4096ULL) return ERR_BAD_ARENA;
    if (const_buf == nullptr || cfg->const_bytes != R3_NATIVE_CONST_TOTAL_BYTES) return ERR_BAD_CONST;
    const R3NativeConstHeader* h = reinterpret_cast<const R3NativeConstHeader*>(const_buf);
    if (h->magic != R3_NATIVE_CONST_MAGIC || h->version != R3_NATIVE_CONST_VERSION || h->total_bytes != R3_NATIVE_CONST_TOTAL_BYTES
        || h->reserved[0] != (uint64_t)R3_N_ORDER3_BANK || h->reserved[1] != (uint64_t)R3_N_BV_TARGETS
        || h->reserved[2] != (uint64_t)R3_N_ORDER4_BANK || h->reserved[3] != (uint64_t)R3_N_ETP_LAW_POOL) {
        return ERR_BAD_CONST;
    }
    return 0ULL;
}

// ============================================================================
// SUB-TRACK 1 (`kind_id = 1`): Open ETP Magma Laws & Sharp n >= 5..8 Engine
//   + Order-2 (16) + Order-3 Bank (128) + Order-4 Bank (128) + 32 HC Lanes
// ============================================================================

DEV uint32_t archive_slot_order(uint32_t idx) {
    if (idx < 16u) return 4u;
    if (idx < 32u) return 5u;
    if (idx < 52u) return 6u;
    if (idx < 72u) return 7u;
    return 8u;
}

DEV uint32_t order_archive_base(uint32_t n) {
    if (n == 4u) return 0u;
    if (n == 5u) return 16u;
    if (n == 6u) return 32u;
    if (n == 7u) return 52u;
    return 72u;
}

DEV uint32_t order_archive_len(uint32_t n) {
    if (n == 4u) return 16u;
    if (n == 5u) return 16u;
    if (n == 6u) return 20u;
    if (n == 7u) return 20u;
    return 24u;
}

DEV void var_norm_pair(uint32_t& lhs, uint32_t& rhs) {
    uint32_t map0 = 3u, map1 = 3u, map2 = 3u;
    uint32_t nxt = 0u;

    uint32_t len_l = (lhs >> 22) & 15u;
    uint32_t nl = lhs & 0x1FC00000u;
    uint32_t vm_l = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < len_l; i++) {
        uint32_t t = (lhs >> (i << 1)) & 3u;
        if (t < 3u) {
            uint32_t m = (t == 0u) ? map0 : ((t == 1u) ? map1 : map2);
            if (m == 3u) {
                m = nxt;
                nxt += 1u;
                if (t == 0u) map0 = m; else if (t == 1u) map1 = m; else map2 = m;
            }
            t = m;
            vm_l |= (1u << t);
        }
        nl |= (t << (i << 1));
    }
    nl |= (vm_l << 29);

    uint32_t len_r = (rhs >> 22) & 15u;
    uint32_t nr = rhs & 0x1FC00000u;
    uint32_t vm_r = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < len_r; i++) {
        uint32_t t = (rhs >> (i << 1)) & 3u;
        if (t < 3u) {
            uint32_t m = (t == 0u) ? map0 : ((t == 1u) ? map1 : map2);
            if (m == 3u) {
                m = nxt;
                nxt += 1u;
                if (t == 0u) map0 = m; else if (t == 1u) map1 = m; else map2 = m;
            }
            t = m;
            vm_r |= (1u << t);
        }
        nr |= (t << (i << 1));
    }
    nr |= (vm_r << 29);

    lhs = nl;
    rhs = nr;
}

DEV uint64_t canon_eq(uint32_t lhs, uint32_t rhs) {
    uint32_t l1 = lhs, r1 = rhs;
    var_norm_pair(l1, r1);
    uint64_t e1 = (uint64_t)l1 | ((uint64_t)r1 << 32);

    uint32_t l2 = rhs, r2 = lhs;
    var_norm_pair(l2, r2);
    uint64_t e2 = (uint64_t)l2 | ((uint64_t)r2 << 32);

    return (e1 <= e2) ? e1 : e2;
}

DEV uint32_t mirror_term(uint32_t term, const R3NativeConstBuf* cb) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t skel = term & 0x1FC00000u;
    uint32_t vpack = 0u;
    uint32_t n_leaves = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok == 3u) {
            skel |= (3u << (i << 1));
        } else {
            vpack |= (tok << (n_leaves << 1));
            n_leaves += 1u;
        }
    }
    uint32_t s_idx = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 21u; k++) {
        if ((cb->tree_shapes[k] & 0x1FFFFFFFu) == skel) {
            s_idx = k;
        }
    }
    uint32_t ms = cb->tree_shapes[cb->mirror_idx[s_idx]];
    uint32_t out = ms & 0x1FC00000u;
    uint32_t vm = 0u;
    uint32_t li = n_leaves;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (ms >> (i << 1)) & 3u;
        if (tok == 3u) {
            out |= (3u << (i << 1));
        } else {
            li -= 1u;
            uint32_t v = (vpack >> (li << 1)) & 3u;
            out |= (v << (i << 1));
            vm |= (1u << v);
        }
    }
    out |= (vm << 29);
    return out;
}

DEV uint64_t mirror_eq(uint64_t eq, const R3NativeConstBuf* cb) {
    uint32_t l = (uint32_t)(eq & 0xFFFFFFFFULL);
    uint32_t r = (uint32_t)(eq >> 32);
    return canon_eq(mirror_term(l, cb), mirror_term(r, cb));
}

DEV uint32_t subst_term_vars(uint32_t term, uint32_t s0, uint32_t s1, uint32_t s2) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t out = term & 0x1FC00000u;
    uint32_t vm = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok < 3u) {
            tok = (tok == 0u) ? s0 : ((tok == 1u) ? s1 : s2);
            vm |= (1u << tok);
        }
        out |= (tok << (i << 1));
    }
    out |= (vm << 29);
    return out;
}

DEV bool is_var_specialization(uint64_t eq1, uint64_t eq2, const R3NativeConstBuf* cb) {
    uint32_t l1 = (uint32_t)(eq1 & 0xFFFFFFFFULL);
    uint32_t r1 = (uint32_t)(eq1 >> 32);
    #pragma clang loop unroll(disable)
    for (uint32_t s = 0u; s < 27u; s++) {
        uint32_t s0 = (uint32_t)cb->var_sub_27[s][0];
        uint32_t s1 = (uint32_t)cb->var_sub_27[s][1];
        uint32_t s2 = (uint32_t)cb->var_sub_27[s][2];
        uint32_t sl = subst_term_vars(l1, s0, s1, s2);
        uint32_t sr = subst_term_vars(r1, s0, s1, s2);
        if (canon_eq(sl, sr) == eq2) return true;
    }
    return false;
}

DEV uint32_t gen_random_term(uint64_t& rng, uint32_t k_ops, const R3NativeConstBuf* cb) {
    uint32_t off = cb->shape_off[k_ops];
    uint32_t cnt = cb->shape_cnt[k_ops];
    uint64_t r = sm64_next(rng);
    uint32_t sh = cb->tree_shapes[off + mod_u32_small((uint32_t)(r & 0xFFFFu), cnt)];
    uint32_t length = (sh >> 22) & 15u;
    uint32_t out = sh & 0x1FC00000u;
    uint32_t vm = 0u;
    uint64_t rv = sm64_next(rng);
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (sh >> (i << 1)) & 3u;
        if (tok == 3u) {
            out |= (3u << (i << 1));
        } else {
            uint32_t v = mod_u32_small((uint32_t)(rv & 0x1Fu), 3u);
            rv >>= 5;
            out |= (v << (i << 1));
            vm |= (1u << v);
        }
    }
    out |= (vm << 29);
    return out;
}

// Round-4: generate 2..5 op non-trivial equations (no 1-op trivial spam!)
DEV uint64_t gen_random_eq(uint64_t& rng, const R3NativeConstBuf* cb) {
    uint64_t r = sm64_next(rng);
    uint32_t b3 = (uint32_t)(r & 7ULL);
    uint32_t k_tot = (b3 == 0u) ? 2u : ((b3 <= 2u) ? 3u : ((b3 <= 5u) ? 4u : 5u));
    uint32_t k_l = mod_u32_small((uint32_t)((r >> 8) & 0xFFu), k_tot + 1u);
    uint32_t k_r = k_tot - k_l;
    uint32_t lhs = gen_random_term(rng, k_l, cb);
    uint32_t rhs = gen_random_term(rng, k_r, cb);
    return canon_eq(lhs, rhs);
}

DEV uint32_t eq_num_vars(uint64_t eq) {
    uint32_t vm = (uint32_t)(((eq >> 29) & 7ULL) | ((eq >> 61) & 7ULL));
    if (vm & 4u) return 3u;
    if (vm & 2u) return 2u;
    return 1u;
}

DEV uint32_t eq_total_ops(uint64_t eq) {
    return (uint32_t)(((eq >> 26) & 7ULL) + ((eq >> 58) & 7ULL));
}

DEV uint32_t eval_term_tbl(uint32_t term, const uint32_t* tbl, uint32_t x, uint32_t y, uint32_t z) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t stk = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok < 3u) {
            uint32_t v = (tok == 0u) ? x : ((tok == 1u) ? y : z);
            stk = (stk << 3) | v;
        } else {
            uint32_t b = stk & 7u;
            uint32_t a = (stk >> 3) & 7u;
            uint32_t c = (tbl[a] >> (b << 2)) & 7u;
            stk = ((stk >> 3) & ~7u) | c;
        }
    }
    return stk & 7u;
}

DEV bool is_nondeg_tbl(const uint32_t* tbl, uint32_t n) {
    uint32_t c0 = tbl[0] & 7u;
    uint32_t all_c = 1u, all_l = 1u, all_r = 1u;
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < n; a++) {
        uint32_t row = tbl[a];
        #pragma clang loop unroll(disable)
        for (uint32_t b = 0u; b < n; b++) {
            uint32_t v = (row >> (b << 2)) & 7u;
            if (v != c0) all_c = 0u;
            if (v != a)  all_l = 0u;
            if (v != b)  all_r = 0u;
        }
    }
    return (all_c == 0u) && (all_l == 0u) && (all_r == 0u);
}

// Wave32 parallel exhaustive order-2 magma screen (all 16 magmas across lanes 0..15)
DEV uint32_t eval_term_m2(uint32_t term, uint32_t m4, uint32_t x, uint32_t y, uint32_t z) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t stk = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok < 3u) {
            uint32_t v = (tok == 0u) ? x : ((tok == 1u) ? y : z);
            stk = (stk << 1) | v;
        } else {
            uint32_t b = stk & 1u;
            uint32_t a = (stk >> 1) & 1u;
            uint32_t c = (m4 >> ((a << 1) | b)) & 1u;
            stk = ((stk >> 1) & ~1u) | c;
        }
    }
    return stk & 1u;
}

DEV bool sep_exists_order2_wave(uint64_t l1, uint64_t l2, uint32_t lane) {
    uint32_t my_sep = 0u;
    if (lane < 16u) {
        uint32_t m4 = lane;
        uint32_t l1l = (uint32_t)(l1 & 0xFFFFFFFFULL), l1r = (uint32_t)(l1 >> 32);
        uint32_t l2l = (uint32_t)(l2 & 0xFFFFFFFFULL), l2r = (uint32_t)(l2 >> 32);
        bool s1 = true;
        #pragma clang loop unroll(disable)
        for (uint32_t xyz = 0u; xyz < 8u; xyz++) {
            uint32_t x = xyz & 1u, y = (xyz >> 1) & 1u, z = (xyz >> 2) & 1u;
            if (eval_term_m2(l1l, m4, x, y, z) != eval_term_m2(l1r, m4, x, y, z)) {
                s1 = false;
                break;
            }
        }
        if (s1) {
            #pragma clang loop unroll(disable)
            for (uint32_t xyz = 0u; xyz < 8u; xyz++) {
                uint32_t x = xyz & 1u, y = (xyz >> 1) & 1u, z = (xyz >> 2) & 1u;
                if (eval_term_m2(l2l, m4, x, y, z) != eval_term_m2(l2r, m4, x, y, z)) {
                    my_sep = 1u;
                    break;
                }
            }
        }
    }
    return w32_sum_u32(my_sep, lane) != 0u;
}

// Wave32 parallel dense order-3 magma bank screen (128 diverse non-iso magmas, 4 per lane)
DEV uint32_t eval_term_m3(uint32_t term, uint32_t m18, uint32_t x, uint32_t y, uint32_t z) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t stk = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok < 3u) {
            uint32_t v = (tok == 0u) ? x : ((tok == 1u) ? y : z);
            stk = (stk << 2) | v;
        } else {
            uint32_t b = stk & 3u;
            uint32_t a = (stk >> 2) & 3u;
            uint32_t c = (m18 >> ((a * 3u + b) << 1)) & 3u;
            stk = ((stk >> 2) & ~3u) | c;
        }
    }
    return stk & 3u;
}

DEV bool magma3_sat_eq(uint32_t m18, uint64_t eq) {
    uint32_t lhs = (uint32_t)(eq & 0xFFFFFFFFULL);
    uint32_t rhs = (uint32_t)(eq >> 32);
    uint32_t nv = eq_num_vars(eq);
    uint32_t ny = (nv >= 2u) ? 3u : 1u;
    uint32_t nz = (nv >= 3u) ? 3u : 1u;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < 3u; x++) {
        #pragma clang loop unroll(disable)
        for (uint32_t y = 0u; y < ny; y++) {
            #pragma clang loop unroll(disable)
            for (uint32_t z = 0u; z < nz; z++) {
                if (eval_term_m3(lhs, m18, x, y, z) != eval_term_m3(rhs, m18, x, y, z)) {
                    return false;
                }
            }
        }
    }
    return true;
}

DEV bool sep_exists_order3_fast(uint64_t l1, uint64_t l2, const R3NativeConstBuf* cb, uint32_t lane) {
    uint32_t my_sep = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t s = 0u; s < 4u; s++) {
        uint32_t m18 = cb->order3_bank[lane + s * 32u];
        if (magma3_sat_eq(m18, l1) && !magma3_sat_eq(m18, l2)) {
            my_sep = 1u;
            break;
        }
    }
    return w32_sum_u32(my_sep, lane) != 0u;
}

// Round-4: Wave32 parallel dense order-4 magma bank screen (128 diverse non-iso magmas, 4 per lane!)
DEV uint32_t eval_term_m4(uint32_t term, uint32_t m32, uint32_t x, uint32_t y, uint32_t z) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t stk = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok < 3u) {
            uint32_t v = (tok == 0u) ? x : ((tok == 1u) ? y : z);
            stk = (stk << 2) | v;
        } else {
            uint32_t b = stk & 3u;
            uint32_t a = (stk >> 2) & 3u;
            uint32_t c = (m32 >> (((a << 2) | b) << 1)) & 3u;
            stk = ((stk >> 2) & ~3u) | c;
        }
    }
    return stk & 3u;
}

DEV bool magma4_sat_eq(uint32_t m32, uint64_t eq) {
    uint32_t lhs = (uint32_t)(eq & 0xFFFFFFFFULL);
    uint32_t rhs = (uint32_t)(eq >> 32);
    uint32_t nv = eq_num_vars(eq);
    uint32_t ny = (nv >= 2u) ? 4u : 1u;
    uint32_t nz = (nv >= 3u) ? 4u : 1u;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < 4u; x++) {
        #pragma clang loop unroll(disable)
        for (uint32_t y = 0u; y < ny; y++) {
            #pragma clang loop unroll(disable)
            for (uint32_t z = 0u; z < nz; z++) {
                if (eval_term_m4(lhs, m32, x, y, z) != eval_term_m4(rhs, m32, x, y, z)) {
                    return false;
                }
            }
        }
    }
    return true;
}

DEV bool sep_exists_order4_fast(uint64_t l1, uint64_t l2, const R3NativeConstBuf* cb, uint32_t lane) {
    uint32_t my_sep = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t s = 0u; s < 4u; s++) {
        uint32_t m32 = cb->order4_bank[lane + s * 32u];
        if (magma4_sat_eq(m32, l1) && !magma4_sat_eq(m32, l2)) {
            my_sep = 1u;
            break;
        }
    }
    return w32_sum_u32(my_sep, lane) != 0u;
}

DEV void unpack_m18_to_tbl(uint32_t m18, uint32_t* dst) {
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < 8u; a++) dst[a] = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < 3u; a++) {
        uint32_t row = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t b = 0u; b < 3u; b++) {
            uint32_t v = (m18 >> ((a * 3u + b) << 1)) & 3u;
            row |= (v << (b << 2));
        }
        dst[a] = row;
    }
}

DEV void unpack_m32_to_tbl(uint32_t m32, uint32_t* dst) {
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < 8u; a++) dst[a] = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < 4u; a++) {
        uint32_t row = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t b = 0u; b < 4u; b++) {
            uint32_t v = (m32 >> (((a << 2) | b) << 1)) & 3u;
            row |= (v << (b << 2));
        }
        dst[a] = row;
    }
}

DEV bool magma_sat_eq(const uint32_t* tbl, uint32_t n, uint64_t eq, uint32_t& fx, uint32_t& fy, uint32_t& fz) {
    uint32_t lhs = (uint32_t)(eq & 0xFFFFFFFFULL);
    uint32_t rhs = (uint32_t)(eq >> 32);
    uint32_t nv = eq_num_vars(eq);
    uint32_t ny = (nv >= 2u) ? n : 1u;
    uint32_t nz = (nv >= 3u) ? n : 1u;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < n; x++) {
        #pragma clang loop unroll(disable)
        for (uint32_t y = 0u; y < ny; y++) {
            #pragma clang loop unroll(disable)
            for (uint32_t z = 0u; z < nz; z++) {
                if (eval_term_tbl(lhs, tbl, x, y, z) != eval_term_tbl(rhs, tbl, x, y, z)) {
                    fx = x; fy = y; fz = z;
                    return false;
                }
            }
        }
    }
    fx = 0u; fy = 0u; fz = 0u;
    return true;
}

DEV uint32_t count_eq_viol_capped(const uint32_t* tbl, uint32_t n, uint64_t eq, uint32_t cap) {
    uint32_t lhs = (uint32_t)(eq & 0xFFFFFFFFULL);
    uint32_t rhs = (uint32_t)(eq >> 32);
    uint32_t nv = eq_num_vars(eq);
    uint32_t ny = (nv >= 2u) ? n : 1u;
    uint32_t nz = (nv >= 3u) ? n : 1u;
    uint32_t err = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < n; x++) {
        #pragma clang loop unroll(disable)
        for (uint32_t y = 0u; y < ny; y++) {
            #pragma clang loop unroll(disable)
            for (uint32_t z = 0u; z < nz; z++) {
                if (eval_term_tbl(lhs, tbl, x, y, z) != eval_term_tbl(rhs, tbl, x, y, z)) {
                    err += 1u;
                    if (err >= cap) return err;
                }
            }
        }
    }
    return err;
}

DEV void gen_init_magma(uint32_t* dst, uint32_t n, uint32_t mode, uint64_t& rng) {
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < 8u; a++) dst[a] = 0u;

    if (mode == 3u) {
        uint64_t r = sm64_next(rng);
        uint32_t c0 = mod_u32_small((uint32_t)(r & 0xFFu), n);
        uint32_t c1 = mod_u32_small((uint32_t)((r >> 8) & 0xFFu), n);
        uint32_t c2 = mod_u32_small((uint32_t)((r >> 16) & 0xFFu), n);
        uint32_t c3 = mod_u32_small((uint32_t)((r >> 24) & 0xFFu), n);
        #pragma clang loop unroll(disable)
        for (uint32_t a = 0u; a < n; a++) {
            uint32_t row = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t b = 0u; b < n; b++) {
                uint32_t val = mod_u32_small(c0 + c1 * a + c2 * b + c3 * a * b, n);
                row |= (val << (b << 2));
            }
            dst[a] = row;
        }
    } else if (mode == 1u) {
        #pragma clang loop unroll(disable)
        for (uint32_t a = 0u; a < n; a++) {
            #pragma clang loop unroll(disable)
            for (uint32_t b = a; b < n; b++) {
                uint32_t v = mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), n);
                dst[a] |= (v << (b << 2));
                if (b != a) dst[b] |= (v << (a << 2));
            }
        }
    } else if (mode == 2u) {
        uint32_t diag_id = (uint32_t)(sm64_next(rng) & 1ULL);
        #pragma clang loop unroll(disable)
        for (uint32_t a = 0u; a < n; a++) {
            uint32_t row = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t b = 0u; b < n; b++) {
                uint32_t v = (a == b && diag_id != 0u) ? a : mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), n);
                row |= (v << (b << 2));
            }
            dst[a] = row;
        }
    } else {
        #pragma clang loop unroll(disable)
        for (uint32_t a = 0u; a < n; a++) {
            uint32_t row = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t b = 0u; b < n; b++) {
                uint32_t v = mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), n);
                row |= (v << (b << 2));
            }
            dst[a] = row;
        }
    }
    if (!is_nondeg_tbl(dst, n)) {
        uint32_t v0 = dst[0] & 7u;
        uint32_t nv = mod_u32_small(v0 + 1u, n);
        dst[0] = (dst[0] & ~15u) | nv;
        uint32_t v1 = (dst[0] >> 4) & 7u;
        uint32_t nv1 = mod_u32_small(v1 + 2u, n);
        dst[0] = (dst[0] & ~(15u << 4)) | (nv1 << 4);
    }
}

DEV void init_track1_warp(R3NativeWarpSlot* slot, const R3NativeConstBuf* cb, uint64_t seed_u64, uint64_t warp_gid, uint32_t lane) {
    uint64_t wrng = sm64_mix(seed_u64 ^ (warp_gid * 0x9E3779B97F4A7C15ULL) ^ 0x52344E4154310001ULL);
    if (lane == 0u) {
        slot->rng_state = wrng;
        slot->init_magic_kind = R3_ARENA_INIT_MAGIC_HI | (uint64_t)R3_KIND_EQ_THEORY;
        slot->step_counter = 0ULL;
        slot->emit_count = 0ULL;
        slot->aux_a = 0ULL;
        slot->aux_b = 0ULL;
        slot->seen_cursor = 0ULL;
        slot->best_score = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 64u; i++) slot->seen_sigs[i] = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 8u; i++) slot->u.t1.archive_cur[i] = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 20u; i++) slot->u.t1.pad1[i] = 0ULL;
    }
    uint64_t lrng = sm64_mix(wrng ^ ((uint64_t)(lane + 1u) * 0xBF58476D1CE4E5B9ULL));
    #pragma clang loop unroll(disable)
    for (uint32_t s = 0u; s < 3u; s++) {
        uint32_t idx = lane + s * 32u;
        uint32_t n = archive_slot_order(idx);
        gen_init_magma(slot->u.t1.archive_tbl[idx], n, idx & 3u, lrng);
    }
    // Round-4: seed half of eq_pool[32] from curated ETP-hard law pool, half fresh 2..5-op random!
    uint64_t eq = 0ULL;
    if (lane < 16u) {
        eq = cb->etp_law_pool[(uint32_t)((warp_gid * 7ULL + (uint64_t)lane) & 63ULL)];
    } else {
        eq = gen_random_eq(lrng, cb);
        if ((eq & 0xFFFFFFFFULL) == (eq >> 32)) {
            eq = gen_random_eq(lrng, cb);
        }
    }
    slot->u.t1.eq_pool[lane] = eq;
}

DEV void step_track1_warp(
    R3NativeWarpSlot* slot,
    const R3NativeConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint64_t rng = w32_bcast_u64(slot->rng_state, 0u);
    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint32_t emitted_here = 0u;
    uint64_t max_sc = slot->best_score;

    // 6 n=3 + 10 n=4 + 6 n=5 + 4 n=6 + 3 n=7 + 3 n=8 HC lanes!
    uint32_t n_atk = (lane < 6u) ? 3u : ((lane < 16u) ? 4u : ((lane < 22u) ? 5u : ((lane < 26u) ? 6u : ((lane < 29u) ? 7u : 8u))));

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < cfg->inner_iters; it++) {
        uint64_t l1 = 0ULL, l2 = 0ULL;
        uint32_t valid_pair = 0u;
        if (lane == 0u) {
            uint64_t r0 = sm64_next(rng);
            uint32_t m1 = (uint32_t)(r0 & 3ULL);
            uint32_t m2 = (uint32_t)((r0 >> 2) & 3ULL);
            l1 = (m1 == 0u) ? cb->etp_law_pool[(uint32_t)((r0 >> 8) & 63ULL)]
               : ((m1 <= 2u) ? slot->u.t1.eq_pool[(uint32_t)((r0 >> 8) & 31ULL)] : gen_random_eq(rng, cb));
            l2 = (m2 == 0u) ? cb->etp_law_pool[(uint32_t)((r0 >> 16) & 63ULL)]
               : ((m2 <= 2u) ? slot->u.t1.eq_pool[(uint32_t)((r0 >> 16) & 31ULL)] : gen_random_eq(rng, cb));
            uint32_t l1_l = (uint32_t)(l1 & 0xFFFFFFFFULL), l1_r = (uint32_t)(l1 >> 32);
            uint32_t l2_l = (uint32_t)(l2 & 0xFFFFFFFFULL), l2_r = (uint32_t)(l2 >> 32);
            if (l1 != 0ULL && l2 != 0ULL && l1 != l2 && l1_l != l1_r && l2_l != l2_r && eq_total_ops(l1) >= 2u) {
                if (l1 != mirror_eq(l2, cb) && !is_var_specialization(l1, l2, cb)) {
                    valid_pair = 1u;
                }
            }
        }
        valid_pair = w32_bcast_u32(valid_pair, 0u);
        evals += 1ULL;
        if (valid_pair == 0u) continue;
        l1 = w32_bcast_u64(l1, 0u);
        l2 = w32_bcast_u64(l2, 0u);

        // Phase 1: 96-Model Archive Sweep (3 models per lane, n in {4, 5, 6, 7, 8})
        uint32_t my_sat1_nd = 0u;
        uint32_t my_fail2 = 0u;
        uint32_t my_nd_idx = 0xFFu;
        uint32_t my_arch_idx = 0xFFu;
        uint32_t my_arch_fxyz = 0u;

        #pragma clang loop unroll(disable)
        for (uint32_t s = 0u; s < 3u; s++) {
            uint32_t idx = lane + s * 32u;
            uint32_t n = archive_slot_order(idx);
            const uint32_t* tbl = slot->u.t1.archive_tbl[idx];
            uint32_t fx1 = 0u, fy1 = 0u, fz1 = 0u;
            bool s1 = magma_sat_eq(tbl, n, l1, fx1, fy1, fz1);
            uint32_t fx2 = 0u, fy2 = 0u, fz2 = 0u;
            bool s2 = magma_sat_eq(tbl, n, l2, fx2, fy2, fz2);
            if (!s2) my_fail2 += 1u;
            if (s1) {
                if (is_nondeg_tbl(tbl, n)) {
                    my_sat1_nd += 1u;
                    if (my_nd_idx == 0xFFu) my_nd_idx = idx;
                }
                if (!s2 && my_arch_idx == 0xFFu) {
                    my_arch_idx = idx;
                    my_arch_fxyz = fx2 | (fy2 << 8) | (fz2 << 16);
                }
            }
        }
        evals += 96ULL;

        uint32_t tot_sat1_nd = w32_sum_u32(my_sat1_nd, lane);
        uint32_t tot_fail2 = w32_sum_u32(my_fail2, lane);

        if (lane == 0u && tot_sat1_nd >= 2u) {
            uint32_t pslot = (uint32_t)(slot->aux_a & 31ULL);
            slot->u.t1.eq_pool[pslot] = l1;
            slot->aux_a += 1ULL;
        }
        if (tot_sat1_nd == 0u || tot_fail2 == 0u) continue;

        uint64_t nd_key = (my_nd_idx != 0xFFu) ? (((uint64_t)my_nd_idx << 32) | (uint64_t)lane) : 0xFFFFFFFFFFFFFFFFULL;
        uint64_t win_nd_key = 0ULL;
        uint32_t win_nd_lane = 0u;
        w32_argmin_u64(nd_key, lane, win_nd_key, win_nd_lane);

        uint64_t arch_key = (my_arch_idx != 0xFFu) ? (((uint64_t)archive_slot_order(my_arch_idx) << 40) | ((uint64_t)my_arch_idx << 8) | (uint64_t)lane) : 0xFFFFFFFFFFFFFFFFULL;
        uint64_t win_arch_key = 0ULL;
        uint32_t win_arch_lane = 0u;
        w32_argmin_u64(arch_key, lane, win_arch_key, win_arch_lane);
        uint32_t arch_fxyz = w32_bcast_u32(my_arch_fxyz, win_arch_lane);

        uint32_t p1_nd_idx = (win_nd_key != 0xFFFFFFFFFFFFFFFFULL) ? (uint32_t)(win_nd_key >> 32) : 0xFFu;
        uint32_t p1_arch_n = (win_arch_key != 0xFFFFFFFFFFFFFFFFULL) ? (uint32_t)(win_arch_key >> 40) : 99u;
        uint32_t p1_arch_idx = (win_arch_key != 0xFFFFFFFFFFFFFFFFULL) ? (uint32_t)((win_arch_key >> 8) & 0xFFULL) : 0xFFu;
        uint32_t p1_pack = (p1_nd_idx & 0xFFu) | ((p1_arch_n & 0xFFu) << 8) | ((p1_arch_idx & 0xFFu) << 16);

        // Phase 1.5 (Round-4): Exhaustive order-2 (16) + order3_bank (128) + order4_bank (128)!
        // Kills BOTH trivial n=3 AND trivial n=4 countermodels on-device before Phase 2!
        evals += 16ULL;
        if (sep_exists_order2_wave(l1, l2, lane)) continue;
        evals += 128ULL;
        if (sep_exists_order3_fast(l1, l2, cb, lane)) continue;
        evals += 128ULL;
        if (sep_exists_order4_fast(l1, l2, cb, lane)) continue;

        // Phase 2: 32-Lane Lakatos Adversarial Falsifier Attack across n in {3, 4, 5, 6, 7, 8}
        uint64_t atk_seed = w32_bcast_u64(rng, 0u);
        uint64_t lrng = sm64_mix(atk_seed ^ ((uint64_t)(it + 1u) * 0x517CC1B727220A95ULL) ^ ((uint64_t)lane * 0x94D049BB133111EBULL));
        uint32_t* ct = g_lds.u.eq.cand_tbl[warp_id][lane];
        if (n_atk == 3u) {
            if ((sm64_next(lrng) & 1ULL) == 0ULL) {
                uint32_t bi = (uint32_t)(sm64_next(lrng) & 127ULL);
                unpack_m18_to_tbl(cb->order3_bank[bi], ct);
                uint64_t rp = sm64_next(lrng);
                uint32_t pa = mod_u32_small((uint32_t)(rp & 0xFFu), 3u);
                uint32_t pb = mod_u32_small((uint32_t)((rp >> 8) & 0xFFu), 3u);
                uint32_t pv = mod_u32_small((uint32_t)((rp >> 16) & 0xFFu), 3u);
                ct[pa] = (ct[pa] & ~(15u << (pb << 2))) | (pv << (pb << 2));
            } else {
                gen_init_magma(ct, 3u, (uint32_t)(sm64_next(lrng) & 3ULL), lrng);
            }
        } else if (n_atk == 4u && (lane & 1u) == 0u) {
            // Seed half of n=4 HC lanes from order4_bank[128] + 1 perturbation to hunt non-bank n=4 leaks!
            uint32_t bi = (uint32_t)(sm64_next(lrng) & 127ULL);
            unpack_m32_to_tbl(cb->order4_bank[bi], ct);
            uint64_t rp = sm64_next(lrng);
            uint32_t pa = (uint32_t)(rp & 3ULL);
            uint32_t pb = (uint32_t)((rp >> 2) & 3ULL);
            uint32_t pv = (uint32_t)((rp >> 4) & 3ULL);
            ct[pa] = (ct[pa] & ~(15u << (pb << 2))) | (pv << (pb << 2));
        } else {
            uint32_t abase = order_archive_base(n_atk);
            uint32_t alen = order_archive_len(n_atk);
            if ((sm64_next(lrng) & 1ULL) == 0ULL) {
                uint32_t src_i = abase + mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), alen);
                #pragma clang loop unroll(disable)
                for (uint32_t a = 0u; a < 8u; a++) ct[a] = slot->u.t1.archive_tbl[src_i][a];
                #pragma clang loop unroll(disable)
                for (uint32_t p = 0u; p < 2u; p++) {
                    uint64_t rp = sm64_next(lrng);
                    uint32_t pa = mod_u32_small((uint32_t)(rp & 0xFFu), n_atk);
                    uint32_t pb = mod_u32_small((uint32_t)((rp >> 8) & 0xFFu), n_atk);
                    uint32_t pv = mod_u32_small((uint32_t)((rp >> 16) & 0xFFu), n_atk);
                    ct[pa] = (ct[pa] & ~(15u << (pb << 2))) | (pv << (pb << 2));
                }
            } else {
                gen_init_magma(ct, n_atk, (uint32_t)(sm64_next(lrng) & 3ULL), lrng);
            }
        }

        uint32_t cur_err = count_eq_viol_capped(ct, n_atk, l1, 48u);
        uint32_t found_sep = 0u;
        uint32_t sep_fx = 0u, sep_fy = 0u, sep_fz = 0u;
        if (cur_err == 0u) {
            if (!magma_sat_eq(ct, n_atk, l2, sep_fx, sep_fy, sep_fz)) {
                found_sep = 1u;
            }
        }
        uint32_t n_hc = (n_atk == 3u) ? 32u : ((n_atk == 4u) ? 28u : ((n_atk == 5u) ? 24u : ((n_atk == 6u) ? 20u : 16u)));
        #pragma clang loop unroll(disable)
        for (uint32_t hs = 0u; hs < n_hc; hs++) {
            if (found_sep != 0u) break;
            uint64_t rh = sm64_next(lrng);
            uint32_t pa = mod_u32_small((uint32_t)(rh & 0xFFu), n_atk);
            uint32_t pb = mod_u32_small((uint32_t)((rh >> 8) & 0xFFu), n_atk);
            uint32_t old_row = ct[pa];
            uint32_t old_v = (old_row >> (pb << 2)) & 7u;
            uint32_t dv = 1u + mod_u32_small((uint32_t)((rh >> 16) & 0xFFu), n_atk - 1u);
            uint32_t nv = mod_u32_small(old_v + dv, n_atk);
            ct[pa] = (old_row & ~(15u << (pb << 2))) | (nv << (pb << 2));
            uint32_t ne = count_eq_viol_capped(ct, n_atk, l1, cur_err + 1u);
            if (ne <= cur_err) {
                cur_err = ne;
                if (cur_err == 0u) {
                    if (!magma_sat_eq(ct, n_atk, l2, sep_fx, sep_fy, sep_fz)) {
                        found_sep = 1u;
                    }
                }
            } else {
                ct[pa] = old_row;
            }
        }
        evals += 32ULL;

        uint64_t sep_key = (found_sep != 0u) ? (((uint64_t)n_atk << 32) | (uint64_t)lane) : 0xFFFFFFFFFFFFFFFFULL;
        uint64_t win_key = 0ULL;
        uint32_t win_lane = 0u;
        w32_argmin_u64(sep_key, lane, win_key, win_lane);

        uint32_t win_fxyz = w32_bcast_u32(sep_fx | (sep_fy << 8) | (sep_fz << 16), win_lane);

        if (lane == 0u) {
            uint32_t phase2_n = (win_key != 0xFFFFFFFFFFFFFFFFULL) ? (uint32_t)(win_key >> 32) : 99u;
            uint32_t arch_n = (p1_pack >> 8) & 0xFFu;
            uint32_t b_idx = (p1_pack >> 16) & 0xFFu;
            uint32_t nd_idx = p1_pack & 0xFFu;

            if (phase2_n == 3u) {
                slot->aux_b += 1ULL;
            } else {
                if (phase2_n >= 4u && phase2_n <= 8u) {
                    uint32_t wn = phase2_n;
                    uint32_t b_off = order_archive_base(wn);
                    uint32_t b_len = order_archive_len(wn);
                    uint32_t ci = (wn >= 4u && wn <= 8u) ? (wn - 4u) : 0u;
                    uint32_t dst_i = b_off + mod_u32_small(slot->u.t1.archive_cur[ci], b_len);
                    slot->u.t1.archive_cur[ci] += 1u;
                    #pragma clang loop unroll(disable)
                    for (uint32_t a = 0u; a < 8u; a++) {
                        slot->u.t1.archive_tbl[dst_i][a] = g_lds.u.eq.cand_tbl[warp_id][win_lane][a];
                    }
                    slot->aux_b += 1ULL;
                }

                uint32_t best_sep_n = (phase2_n <= arch_n) ? phase2_n : arch_n;
                if (best_sep_n >= 4u && best_sep_n <= 8u) {
                    // Prioritize true n >= 5 candidates (always emit); throttle non-bank n = 4 (1 in 4)
                    bool allow_emit = (best_sep_n >= 5u) || ((slot->aux_b & 3ULL) == 0ULL);
                    if (allow_emit) {
                        bool use_phase2 = (phase2_n <= arch_n);
                        uint32_t emit_fxyz = use_phase2 ? win_fxyz : arch_fxyz;
                        hits += 1ULL;
                        uint64_t sig_lo = sm64_mix(0x5345503142000000ULL ^ l1 ^ sm64_mix(l2));
                        uint64_t sig_hi = sm64_mix((l1 + 0x9E3779B97F4A7C15ULL) ^ (l2 * 0xBF58476D1CE4E5B9ULL) ^ (uint64_t)best_sep_n);
                        int64_t sc = (int64_t)((best_sep_n * 200u + eq_total_ops(l1) + eq_total_ops(l2)) << 16);
                        if ((uint64_t)sc > max_sc) max_sc = (uint64_t)sc;
                        if (emitted_here == 0u && check_and_mark_seen(slot, sig_lo)) {
                            uint32_t out_i = claim_out_slot(&stats->records_emitted, cfg->max_out_records, track_soft_cap(cfg, R3_KIND_EQ_THEORY));
                            if (out_i < cfg->max_out_records) {
                                R2CandidateRecord* rec = &out_records[out_i];
                                rec->seed_u64 = cfg->seed_u64;
                                rec->batch_seq = cfg->batch_seq;
                                rec->work_id = (warp_gid << 20) | (uint64_t)it;
                                rec->hunt_id = R3_HUNT_ID_NATIVE;
                                rec->kind_id = R3_KIND_EQ_THEORY;
                                rec->score_q16 = sc;
                                rec->secondary_metric = (int64_t)((2ULL << 32) | ((uint64_t)best_sep_n << 16) | (uint64_t)tot_sat1_nd);
                                rec->sig_lo = sig_lo;
                                rec->sig_hi = sig_hi;
                                rec->payload_u64[0] = 2ULL; // sub_kind = SHARP_MODEL_SEPARATION
                                rec->payload_u64[1] = l1;
                                rec->payload_u64[2] = l2;
                                rec->payload_u64[3] = (uint64_t)best_sep_n | (128ULL << 8) | ((uint64_t)tot_sat1_nd << 24) | ((uint64_t)tot_fail2 << 40) | (3ULL << 56);
                                #pragma clang loop unroll(disable)
                                for (uint32_t k = 0u; k < 4u; k++) {
                                    uint32_t r_lo = use_phase2 ? g_lds.u.eq.cand_tbl[warp_id][win_lane][k * 2u] : slot->u.t1.archive_tbl[b_idx][k * 2u];
                                    uint32_t r_hi = use_phase2 ? g_lds.u.eq.cand_tbl[warp_id][win_lane][k * 2u + 1u] : slot->u.t1.archive_tbl[b_idx][k * 2u + 1u];
                                    rec->payload_u64[4u + k] = (uint64_t)r_lo | ((uint64_t)r_hi << 32);
                                }
                                rec->payload_u64[8] = (uint64_t)emit_fxyz;
                                #pragma clang loop unroll(disable)
                                for (uint32_t k = 9u; k < 24u; k++) rec->payload_u64[k] = 0ULL;
                                emitted_here = 1u;
                                slot->emit_count += 1ULL;
                            }
                        }
                    }
                } else if (tot_sat1_nd >= 3u && tot_fail2 >= 4u && nd_idx != 0xFFu) {
                    // CLASS 1A: SURVIVING_CONJECTURE (survived n=2, 128 n=3, 128 n=4, 96 archive, 32 HC!)
                    uint32_t wn = archive_slot_order(nd_idx);
                    hits += 1ULL;
                    uint64_t sig_lo = sm64_mix(0x434F4E4A31410000ULL ^ l1 ^ sm64_mix(l2));
                    uint64_t sig_hi = sm64_mix((l1 * 0x94D049BB133111EBULL) ^ (l2 + 0x517CC1B727220A95ULL));
                    int64_t sc = (int64_t)(((eq_total_ops(l1) + eq_total_ops(l2)) << 16) + (tot_sat1_nd << 8) + 128u);
                    if ((uint64_t)sc > max_sc) max_sc = (uint64_t)sc;
                    if (emitted_here == 0u && check_and_mark_seen(slot, sig_lo)) {
                        uint32_t out_i = claim_out_slot(&stats->records_emitted, cfg->max_out_records, track_soft_cap(cfg, R3_KIND_EQ_THEORY));
                        if (out_i < cfg->max_out_records) {
                            R2CandidateRecord* rec = &out_records[out_i];
                            rec->seed_u64 = cfg->seed_u64;
                            rec->batch_seq = cfg->batch_seq;
                            rec->work_id = (warp_gid << 20) | (uint64_t)it;
                            rec->hunt_id = R3_HUNT_ID_NATIVE;
                            rec->kind_id = R3_KIND_EQ_THEORY;
                            rec->score_q16 = sc;
                            rec->secondary_metric = (int64_t)((1ULL << 32) | ((uint64_t)wn << 16) | (uint64_t)tot_sat1_nd);
                            rec->sig_lo = sig_lo;
                            rec->sig_hi = sig_hi;
                            rec->payload_u64[0] = 1ULL; // sub_kind = SURVIVING_CONJECTURE
                            rec->payload_u64[1] = l1;
                            rec->payload_u64[2] = l2;
                            rec->payload_u64[3] = (uint64_t)wn | (128ULL << 8) | ((uint64_t)tot_sat1_nd << 24) | ((uint64_t)tot_fail2 << 40) | (3ULL << 56);
                            #pragma clang loop unroll(disable)
                            for (uint32_t k = 0u; k < 4u; k++) {
                                uint32_t r_lo = slot->u.t1.archive_tbl[nd_idx][k * 2u];
                                uint32_t r_hi = slot->u.t1.archive_tbl[nd_idx][k * 2u + 1u];
                                rec->payload_u64[4u + k] = (uint64_t)r_lo | ((uint64_t)r_hi << 32);
                            }
                            #pragma clang loop unroll(disable)
                            for (uint32_t k = 8u; k < 24u; k++) rec->payload_u64[k] = 0ULL;
                            emitted_here = 1u;
                            slot->emit_count += 1ULL;
                        }
                    }
                }
            }
        }
    }

    if (lane == 0u) {
        slot->rng_state = rng;
        slot->step_counter += (uint64_t)cfg->inner_iters;
        slot->best_score = max_sc;
        g_lds.warp_red[warp_id][0] = evals;
        g_lds.warp_red[warp_id][1] = hits;
        g_lds.warp_red[warp_id][2] = sm64_mix(rng ^ slot->aux_a ^ slot->u.t1.eq_pool[0]);
        g_lds.warp_red[warp_id][3] = sm64_mix(max_sc ^ slot->aux_b ^ warp_gid);
        g_lds.warp_red[warp_id][4] = max_sc;
        g_lds.warp_red[warp_id][5] = (uint64_t)emitted_here;
        g_lds.warp_red[warp_id][6] = 0ULL;
    }
}

// ============================================================================
// SUB-TRACK 2 (`kind_id = 2`): Boolean-Hypercube Exact Pareto (`bool6` & `bool7`)
// ============================================================================

DEV uint16_t get_b_gate(uint64_t g0, uint64_t g1, uint64_t g2, uint64_t g3, uint32_t idx) {
    uint32_t sh = (idx & 3u) << 4;
    if (idx < 4u) return (uint16_t)((g0 >> sh) & 0xFFFFULL);
    if (idx < 8u) return (uint16_t)((g1 >> sh) & 0xFFFFULL);
    if (idx < 12u) return (uint16_t)((g2 >> sh) & 0xFFFFULL);
    return (uint16_t)((g3 >> sh) & 0xFFFFULL);
}

DEV void set_b_gate(uint64_t& g0, uint64_t& g1, uint64_t& g2, uint64_t& g3, uint32_t idx, uint16_t val) {
    uint32_t sh = (idx & 3u) << 4;
    uint64_t mask = ~(0xFFFFULL << sh);
    uint64_t ins = ((uint64_t)val) << sh;
    if (idx < 4u) g0 = (g0 & mask) | ins;
    else if (idx < 8u) g1 = (g1 & mask) | ins;
    else if (idx < 12u) g2 = (g2 & mask) | ins;
    else g3 = (g3 & mask) | ins;
}

DEV uint16_t make_b_gate(uint32_t op, uint32_t u, uint32_t v) {
    if (u > v) { uint32_t t = u; u = v; v = t; }
    return (uint16_t)(((op & 7u) << 13) | ((u & 31u) << 5) | (v & 31u));
}

DEV uint64_t eval_bool6_lds(uint64_t g0, uint64_t g1, uint64_t g2, uint64_t g3, uint32_t ng, const R3NativeConstBuf* cb, uint64_t* wires15) {
    uint64_t last = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < ng; i++) {
        uint16_t pk = get_b_gate(g0, g1, g2, g3, i);
        uint32_t op = (uint32_t)(pk >> 13) & 7u;
        uint32_t u = (uint32_t)(pk >> 5) & 31u;
        uint32_t v = (uint32_t)pk & 31u;
        uint64_t a = (u < 6u) ? cb->bool6_var_tt[u] : wires15[u - 6u];
        uint64_t b = (v < 6u) ? cb->bool6_var_tt[v] : wires15[v - 6u];
        uint64_t res = 0ULL;
        if (op == 0u) res = a & b;
        else if (op == 1u) res = a ^ b;
        else if (op == 2u) res = a | b;
        else if (op == 3u) res = ~(a & b);
        else res = ~(a ^ b);
        if (i < 15u) wires15[i] = res;
        last = res;
    }
    return last;
}

// 2-Pass 64-bit half-cube evaluator for 7-var circuits (s <= 16 gates, ZERO VGPR spills!):
// x6_val = 0ULL gives tt_lo (x6=0 half); x6_val = 0xFFFFFFFFFFFFFFFFULL gives tt_hi (x6=1 half)!
DEV uint64_t eval_bool7_half_lds(
    uint64_t g0, uint64_t g1, uint64_t g2, uint64_t g3, uint32_t ng,
    uint64_t x6_val, const R3NativeConstBuf* cb, uint64_t* wires15
) {
    uint64_t last = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < ng; i++) {
        uint16_t pk = get_b_gate(g0, g1, g2, g3, i);
        uint32_t op = (uint32_t)(pk >> 13) & 7u;
        uint32_t u = (uint32_t)(pk >> 5) & 31u;
        uint32_t v = (uint32_t)pk & 31u;
        uint64_t a = (u < 6u) ? cb->bool6_var_tt[u] : ((u == 6u) ? x6_val : wires15[u - 7u]);
        uint64_t b = (v < 6u) ? cb->bool6_var_tt[v] : ((v == 6u) ? x6_val : wires15[v - 7u]);
        uint64_t res = 0ULL;
        if (op == 0u) res = a & b;
        else if (op == 1u) res = a ^ b;
        else if (op == 2u) res = a | b;
        else if (op == 3u) res = ~(a & b);
        else res = ~(a ^ b);
        if (i < 15u) wires15[i] = res;
        last = res;
    }
    return last;
}

DEV uint64_t mobius64_raw(uint64_t tt) {
    uint64_t anf = tt;
    anf ^= (anf << 1)  & 0xAAAAAAAAAAAAAAAAULL;
    anf ^= (anf << 2)  & 0xCCCCCCCCCCCCCCCCULL;
    anf ^= (anf << 4)  & 0xF0F0F0F0F0F0F0F0ULL;
    anf ^= (anf << 8)  & 0xFF00FF00FF00FF00ULL;
    anf ^= (anf << 16) & 0xFFFF0000FFFF0000ULL;
    anf ^= (anf << 32) & 0xFFFFFFFF00000000ULL;
    return anf;
}

DEV void mobius_anf_deg6(uint64_t tt, const R3NativeConstBuf* cb, uint64_t& out_anf, uint32_t& out_deg) {
    uint64_t anf = mobius64_raw(tt);
    out_anf = anf;
    uint32_t deg = 0u;
    if (anf & cb->anf_deg_mask[6]) deg = 6u;
    else if (anf & cb->anf_deg_mask[5]) deg = 5u;
    else if (anf & cb->anf_deg_mask[4]) deg = 4u;
    else if (anf & cb->anf_deg_mask[3]) deg = 3u;
    else if (anf & cb->anf_deg_mask[2]) deg = 2u;
    else if (anf & cb->anf_deg_mask[1]) deg = 1u;
    out_deg = deg;
}

DEV void mobius_anf_deg7(
    uint64_t tt_lo, uint64_t tt_hi, const R3NativeConstBuf* cb,
    uint64_t& out_anf_lo, uint64_t& out_anf_hi, uint32_t& out_deg
) {
    uint64_t al = mobius64_raw(tt_lo);
    uint64_t ah = mobius64_raw(tt_hi) ^ al;
    out_anf_lo = al;
    out_anf_hi = ah;
    uint32_t deg = 0u;
    if (ah & cb->anf_deg_mask[6]) deg = 7u;
    else if ((ah & cb->anf_deg_mask[5]) | (al & cb->anf_deg_mask[6])) deg = 6u;
    else if ((ah & cb->anf_deg_mask[4]) | (al & cb->anf_deg_mask[5])) deg = 5u;
    else if ((ah & cb->anf_deg_mask[3]) | (al & cb->anf_deg_mask[4])) deg = 4u;
    else if ((ah & cb->anf_deg_mask[2]) | (al & cb->anf_deg_mask[3])) deg = 3u;
    else if ((ah & cb->anf_deg_mask[1]) | (al & cb->anf_deg_mask[2])) deg = 2u;
    else if ((ah & cb->anf_deg_mask[0]) | (al & cb->anf_deg_mask[1])) deg = 1u;
    out_deg = deg;
}

DEV void w32_fwht_ac64(uint64_t tt, uint32_t lane, uint32_t& out_wmax, uint32_t& out_nl, uint32_t& out_acmax) {
    int32_t v0 = ((tt >> lane) & 1ULL) ? -1 : 1;
    int32_t v1 = ((tt >> (lane + 32u)) & 1ULL) ? -1 : 1;

    #pragma clang loop unroll(disable)
    for (uint32_t d = 1u; d < 32u; d <<= 1) {
        uint32_t peer = lane ^ d;
        int32_t p0 = __builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), v0);
        int32_t p1 = __builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), v1);
        if ((lane & d) == 0u) {
            v0 = v0 + p0;
            v1 = v1 + p1;
        } else {
            v0 = p0 - v0;
            v1 = p1 - v1;
        }
    }
    int32_t t0 = v0 + v1;
    int32_t t1 = v0 - v1;
    v0 = t0;
    v1 = t1;

    int32_t a0 = (v0 < 0) ? -v0 : v0;
    int32_t a1 = (v1 < 0) ? -v1 : v1;
    int32_t wm = w32_max_i32((a0 > a1) ? a0 : a1, lane);
    out_wmax = (uint32_t)wm;
    out_nl = 32u - ((uint32_t)wm >> 1);

    int32_t s0 = v0 * v0;
    int32_t s1 = v1 * v1;
    #pragma clang loop unroll(disable)
    for (uint32_t d = 1u; d < 32u; d <<= 1) {
        uint32_t peer = lane ^ d;
        int32_t p0 = __builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), s0);
        int32_t p1 = __builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), s1);
        if ((lane & d) == 0u) {
            s0 = s0 + p0;
            s1 = s1 + p1;
        } else {
            s0 = p0 - s0;
            s1 = p1 - s1;
        }
    }
    int32_t d0 = (s0 + s1) >> 6;
    int32_t d1 = (s0 - s1) >> 6;
    int32_t ad0 = (lane == 0u) ? 0 : ((d0 < 0) ? -d0 : d0);
    int32_t ad1 = (d1 < 0) ? -d1 : d1;
    out_acmax = (uint32_t)w32_max_i32((ad0 > ad1) ? ad0 : ad1, lane);
}

DEV void w32_fwht128_vec4(int32_t& v0, int32_t& v1, int32_t& v2, int32_t& v3, uint32_t lane) {
    #pragma clang loop unroll(disable)
    for (uint32_t d = 1u; d < 32u; d <<= 1) {
        uint32_t peer = lane ^ d;
        int32_t p0 = __builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), v0);
        int32_t p1 = __builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), v1);
        int32_t p2 = __builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), v2);
        int32_t p3 = __builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), v3);
        if ((lane & d) == 0u) {
            v0 = v0 + p0; v1 = v1 + p1; v2 = v2 + p2; v3 = v3 + p3;
        } else {
            v0 = p0 - v0; v1 = p1 - v1; v2 = p2 - v2; v3 = p3 - v3;
        }
    }
    int32_t a0 = v0 + v1, a1 = v0 - v1;
    int32_t a2 = v2 + v3, a3 = v2 - v3;
    v0 = a0 + a2; v2 = a0 - a2;
    v1 = a1 + a3; v3 = a1 - a3;
}

DEV void w32_fwht_ac128(uint64_t tt_lo, uint64_t tt_hi, uint32_t lane, uint32_t& out_wmax, uint32_t& out_nl, uint32_t& out_acmax) {
    int32_t v0 = ((tt_lo >> lane) & 1ULL) ? -1 : 1;
    int32_t v1 = ((tt_lo >> (lane + 32u)) & 1ULL) ? -1 : 1;
    int32_t v2 = ((tt_hi >> lane) & 1ULL) ? -1 : 1;
    int32_t v3 = ((tt_hi >> (lane + 32u)) & 1ULL) ? -1 : 1;

    w32_fwht128_vec4(v0, v1, v2, v3, lane);

    int32_t a0 = (v0 < 0) ? -v0 : v0;
    int32_t a1 = (v1 < 0) ? -v1 : v1;
    int32_t a2 = (v2 < 0) ? -v2 : v2;
    int32_t a3 = (v3 < 0) ? -v3 : v3;
    int32_t m01 = (a0 > a1) ? a0 : a1;
    int32_t m23 = (a2 > a3) ? a2 : a3;
    int32_t wm = w32_max_i32((m01 > m23) ? m01 : m23, lane);
    out_wmax = (uint32_t)wm;
    out_nl = 64u - ((uint32_t)wm >> 1);

    int32_t s0 = v0 * v0;
    int32_t s1 = v1 * v1;
    int32_t s2 = v2 * v2;
    int32_t s3 = v3 * v3;
    w32_fwht128_vec4(s0, s1, s2, s3, lane);

    int32_t d0 = s0 >> 7;
    int32_t d1 = s1 >> 7;
    int32_t d2 = s2 >> 7;
    int32_t d3 = s3 >> 7;
    int32_t ad0 = (lane == 0u) ? 0 : ((d0 < 0) ? -d0 : d0);
    int32_t ad1 = (d1 < 0) ? -d1 : d1;
    int32_t ad2 = (d2 < 0) ? -d2 : d2;
    int32_t ad3 = (d3 < 0) ? -d3 : d3;
    int32_t am01 = (ad0 > ad1) ? ad0 : ad1;
    int32_t am23 = (ad2 > ad3) ? ad2 : ad3;
    out_acmax = (uint32_t)w32_max_i32((am01 > am23) ? am01 : am23, lane);
}

DEV void prune_bool_packed(
    uint64_t g0, uint64_t g1, uint64_t g2, uint64_t g3, uint32_t ng, uint32_t n_in_vars,
    uint64_t& o0, uint64_t& o1, uint64_t& o2, uint64_t& o3,
    uint32_t& out_s, uint32_t& out_mc
) {
    uint32_t live = (ng > 0u) ? (1u << (ng - 1u)) : 0u;
    #pragma clang loop unroll(disable)
    for (int32_t i = (int32_t)ng - 1; i >= 0; i--) {
        if ((live >> (uint32_t)i) & 1u) {
            uint16_t pk = get_b_gate(g0, g1, g2, g3, (uint32_t)i);
            uint32_t u = (uint32_t)(pk >> 5) & 31u;
            uint32_t v = (uint32_t)pk & 31u;
            if (u >= n_in_vars && (u - n_in_vars) < (uint32_t)i) live |= (1u << (u - n_in_vars));
            if (v >= n_in_vars && (v - n_in_vars) < (uint32_t)i) live |= (1u << (v - n_in_vars));
        }
    }
    uint64_t rlo = 0ULL | (1ULL << 5) | (2ULL << 10) | (3ULL << 15) | (4ULL << 20) | (5ULL << 25);
    if (n_in_vars == 7u) rlo |= (6ULL << 30);
    uint64_t rhi = 0ULL;
    o0 = 0ULL; o1 = 0ULL; o2 = 0ULL; o3 = 0ULL;
    out_s = 0u;
    out_mc = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < ng; i++) {
        if ((live >> i) & 1u) {
            uint16_t pk = get_b_gate(g0, g1, g2, g3, i);
            uint32_t op = (uint32_t)(pk >> 13) & 7u;
            uint32_t u = (uint32_t)(pk >> 5) & 31u;
            uint32_t v = (uint32_t)pk & 31u;
            uint32_t nu = (u < 12u) ? (uint32_t)((rlo >> (u * 5u)) & 31ULL) : (uint32_t)((rhi >> ((u - 12u) * 5u)) & 31ULL);
            uint32_t nv = (v < 12u) ? (uint32_t)((rlo >> (v * 5u)) & 31ULL) : (uint32_t)((rhi >> ((v - 12u) * 5u)) & 31ULL);
            uint32_t nw = n_in_vars + out_s;
            uint32_t ow = n_in_vars + i;
            if (ow < 12u) rlo |= ((uint64_t)nw << (ow * 5u));
            else rhi |= ((uint64_t)nw << ((ow - 12u) * 5u));
            set_b_gate(o0, o1, o2, o3, out_s, make_b_gate(op, nu, nv));
            out_s += 1u;
            if (op == 0u || op == 2u || op == 3u) out_mc += 1u;
        }
    }
}

DEV void gen_random_bool_circuit(
    uint64_t& rng, uint32_t n_in_vars, uint32_t min_g, uint32_t span_g,
    uint64_t& g0, uint64_t& g1, uint64_t& g2, uint64_t& g3, uint32_t& ng
) {
    g0 = 0ULL; g1 = 0ULL; g2 = 0ULL; g3 = 0ULL;
    ng = min_g + mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), span_g);
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < ng; i++) {
        uint64_t r = sm64_next(rng);
        uint32_t nw = n_in_vars + i;
        uint32_t op = mod_u32_small((uint32_t)(r & 0xFFu), 5u);
        uint32_t u = mod_u32_small((uint32_t)((r >> 8) & 0xFFu), nw);
        uint32_t v = mod_u32_small((uint32_t)((r >> 16) & 0xFFu), nw - 1u);
        if (v >= u) v += 1u;
        set_b_gate(g0, g1, g2, g3, i, make_b_gate(op, u, v));
    }
}

DEV uint64_t pack_b_meta(uint32_t ng, uint32_t mc, uint32_t deg, uint32_t nl, uint32_t bal) {
    return ((uint64_t)(ng & 0xFFu) << 56) | ((uint64_t)(nl & 0xFFu) << 48)
         | ((uint64_t)(deg & 0xFFu) << 40) | ((uint64_t)(mc & 0x7Fu) << 33)
         | ((uint64_t)(bal & 1u) << 32);
}

DEV void init_track2_warp(R3NativeWarpSlot* slot, const R3NativeConstBuf* cb, uint64_t seed_u64, uint64_t warp_gid, uint32_t warp_id, uint32_t lane) {
    uint64_t wrng = sm64_mix(seed_u64 ^ (warp_gid * 0x9E3779B97F4A7C15ULL) ^ 0x52334E4154320002ULL);
    if (lane == 0u) {
        slot->rng_state = wrng;
        slot->init_magic_kind = R3_ARENA_INIT_MAGIC_HI | (uint64_t)R3_KIND_BOOL6_PARETO;
        slot->step_counter = 0ULL;
        slot->emit_count = 0ULL;
        slot->aux_a = 0ULL;
        slot->aux_b = 0ULL;
        slot->seen_cursor = 0ULL;
        slot->best_score = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 64u; i++) slot->seen_sigs[i] = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t b = 0u; b < 2u; b++) {
            #pragma clang loop unroll(disable)
            for (uint32_t d = 0u; d < 5u; d++) {
                #pragma clang loop unroll(disable)
                for (uint32_t n = 0u; n < 13u; n++) {
                    slot->u.t2.pareto_s[b][d][n] = 0xFFFFu;
                    slot->u.t2.pareto_mc[b][d][n] = 0xFFFFu;
                }
            }
        }
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 4u; i++) slot->u.t2.pad_p[i] = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 54u; i++) slot->u.t2.pad2[i] = 0ULL;
    }
    uint64_t lrng = sm64_mix(wrng ^ ((uint64_t)(lane + 1u) * 0xBF58476D1CE4E5B9ULL));
    #pragma clang loop unroll(disable)
    for (uint32_t p = 0u; p < 2u; p++) {
        uint32_t idx = lane + p * 32u;
        uint64_t g0 = 0ULL, g1 = 0ULL, g2 = 0ULL, g3 = 0ULL;
        uint32_t ng = 0u;
        gen_random_bool_circuit(lrng, 6u, 6u, 9u, g0, g1, g2, g3, ng);
        uint64_t tt = eval_bool6_lds(g0, g1, g2, g3, ng, cb, g_lds.u.bl.wires[warp_id][lane]);
        uint64_t anf = 0ULL;
        uint32_t deg = 0u;
        mobius_anf_deg6(tt, cb, anf, deg);
        uint32_t wt = (uint32_t)__builtin_popcountll(tt);
        uint32_t bal = (wt == 32u) ? 1u : 0u;
        slot->u.t2.pop_gates[idx][0] = g0;
        slot->u.t2.pop_gates[idx][1] = g1;
        slot->u.t2.pop_gates[idx][2] = g2;
        slot->u.t2.pop_gates[idx][3] = (g3 & 0x00000000FFFFFFFFULL) | pack_b_meta(ng, 0u, deg, 0u, bal);
        slot->u.t2.pop_tt[idx] = tt;
    }
}

DEV void step_track2_warp(
    R3NativeWarpSlot* slot,
    const R3NativeConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint64_t rng = w32_bcast_u64(slot->rng_state, 0u);
    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint32_t emitted_here = 0u;
    uint64_t max_sc = slot->best_score;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < cfg->inner_iters; it++) {
        uint64_t step_seed = 0ULL;
        if (lane == 0u) step_seed = sm64_next(rng);
        step_seed = w32_bcast_u64(step_seed, 0u);
        uint64_t lrng = sm64_mix(step_seed ^ ((uint64_t)(lane + 1u) * 0x517CC1B727220A95ULL));

        uint32_t p_idx = (uint32_t)(sm64_next(lrng) & 63ULL);
        uint64_t g0 = slot->u.t2.pop_gates[p_idx][0];
        uint64_t g1 = slot->u.t2.pop_gates[p_idx][1];
        uint64_t g2 = slot->u.t2.pop_gates[p_idx][2];
        uint64_t g3_raw = slot->u.t2.pop_gates[p_idx][3];
        uint32_t ng = (uint32_t)((g3_raw >> 56) & 0xFFULL);
        uint64_t g3 = g3_raw & 0x00000000FFFFFFFFULL;
        if (ng < 4u || ng > R3_MAX_BOOL6_GATES) {
            gen_random_bool_circuit(lrng, 6u, 6u, 9u, g0, g1, g2, g3, ng);
        } else {
            uint32_t mm = lane & 7u;
            if (mm == 7u) {
                gen_random_bool_circuit(lrng, 6u, 6u, 9u, g0, g1, g2, g3, ng);
            } else if (mm == 5u && ng > 5u) {
                ng -= 1u;
                set_b_gate(g0, g1, g2, g3, ng, 0u);
            } else if (mm == 6u && ng < R3_MAX_BOOL6_GATES) {
                uint64_t r = sm64_next(lrng);
                uint32_t nw = 6u + ng;
                uint32_t op = mod_u32_small((uint32_t)(r & 0xFFu), 5u);
                uint32_t u = nw - 1u;
                uint32_t v = mod_u32_small((uint32_t)((r >> 8) & 0xFFu), nw - 1u);
                set_b_gate(g0, g1, g2, g3, ng, make_b_gate(op, u, v));
                ng += 1u;
            } else if (mm == 4u) {
                uint32_t gi = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), ng);
                uint16_t pk = get_b_gate(g0, g1, g2, g3, gi);
                uint32_t u = (uint32_t)(pk >> 5) & 31u;
                uint32_t v = (uint32_t)pk & 31u;
                uint32_t nop = ((sm64_next(lrng) & 1ULL) == 0ULL) ? 1u : 4u;
                set_b_gate(g0, g1, g2, g3, gi, make_b_gate(nop, u, v));
            } else {
                uint32_t nmut = (mm == 3u) ? 2u : 1u;
                #pragma clang loop unroll(disable)
                for (uint32_t m = 0u; m < nmut; m++) {
                    uint64_t r = sm64_next(lrng);
                    uint32_t gi = mod_u32_small((uint32_t)(r & 0xFFu), ng);
                    uint32_t nw = 6u + gi;
                    uint32_t op = mod_u32_small((uint32_t)((r >> 8) & 0xFFu), 5u);
                    uint32_t u = mod_u32_small((uint32_t)((r >> 16) & 0xFFu), nw);
                    uint32_t v = mod_u32_small((uint32_t)((r >> 24) & 0xFFu), nw - 1u);
                    if (v >= u) v += 1u;
                    set_b_gate(g0, g1, g2, g3, gi, make_b_gate(op, u, v));
                }
            }
        }

        uint64_t tt = eval_bool6_lds(g0, g1, g2, g3, ng, cb, g_lds.u.bl.wires[warp_id][lane]);
        g_lds.u.bl.wires[warp_id][lane][0] = g0;
        g_lds.u.bl.wires[warp_id][lane][1] = g1;
        g_lds.u.bl.wires[warp_id][lane][2] = g2;
        g_lds.u.bl.wires[warp_id][lane][3] = g3 | ((uint64_t)ng << 56);

        uint64_t anf = 0ULL;
        uint32_t deg = 0u;
        mobius_anf_deg6(tt, cb, anf, deg);
        uint32_t wt = (uint32_t)__builtin_popcountll(tt);
        uint32_t d_bal = (wt >= 32u) ? (wt - 32u) : (32u - wt);
        uint32_t d_bent = (d_bal >= 4u) ? (d_bal - 4u) : (4u - d_bal);
        uint32_t anf_pop = (uint32_t)__builtin_popcountll(anf);

        uint32_t sc_bal = (deg >= 2u ? (6u - deg) * 20u : 200u) + d_bal * 12u + ng + ((anf_pop < 6u) ? 40u : 0u);
        uint32_t sc_bnt = (deg >= 2u ? (6u - deg) * 16u : 200u) + d_bent * 14u + ng + ((anf_pop < 4u) ? 40u : 0u);

        uint64_t k_bal = ((uint64_t)sc_bal << 32) | (sm64_next(lrng) & 0xFFFFFFFFULL);
        uint64_t k_bnt = ((uint64_t)sc_bnt << 32) | (sm64_next(lrng) & 0xFFFFFFFFULL);
        uint64_t wk0 = 0ULL, wk1 = 0ULL;
        uint32_t wl0 = 0u, wl1 = 0u;
        w32_argmin_u64(k_bal, lane, wk0, wl0);
        w32_argmin_u64(k_bnt, lane, wk1, wl1);
        evals += 32ULL;

        #pragma clang loop unroll(disable)
        for (uint32_t pr = 0u; pr < 2u; pr++) {
            uint32_t wl = (pr == 0u) ? wl0 : wl1;
            if (pr == 1u && wl1 == wl0) continue;
            uint64_t w_tt = w32_bcast_u64(tt, wl);
            uint32_t w_max = 0u, nl = 0u, ac_max = 0u;
            w32_fwht_ac64(w_tt, lane, w_max, nl, ac_max);
            evals += 1ULL;

            if (lane == 0u) {
                uint64_t* wg = g_lds.u.bl.wires[warp_id][wl];
                uint64_t* pg = &g_lds.u.bl.wires[warp_id][0][5];
                uint32_t cng = (uint32_t)((wg[3] >> 56) & 0xFFULL);
                uint32_t ps = 0u, pmc = 0u;
                prune_bool_packed(wg[0], wg[1], wg[2], wg[3] & 0x00000000FFFFFFFFULL, cng, 6u, pg[0], pg[1], pg[2], pg[3], ps, pmc);

                uint64_t p_anf = 0ULL;
                uint32_t p_deg = 0u;
                mobius_anf_deg6(w_tt, cb, p_anf, p_deg);
                uint32_t p_wt = (uint32_t)__builtin_popcountll(w_tt);
                uint32_t p_bal = (p_wt == 32u) ? 1u : 0u;

                if (ps >= 1u && ps <= R3_MAX_BOOL6_GATES && p_deg >= 2u && p_deg <= 6u) {
                    uint32_t t_a = (uint32_t)(sm64_next(rng) & 63ULL);
                    uint32_t old_nl = (uint32_t)((slot->u.t2.pop_gates[t_a][3] >> 48) & 0xFFULL);
                    uint32_t old_deg = (uint32_t)((slot->u.t2.pop_gates[t_a][3] >> 40) & 0xFFULL);
                    uint32_t old_bal = (uint32_t)((slot->u.t2.pop_gates[t_a][3] >> 32) & 1ULL);
                    uint32_t old_s = (uint32_t)((slot->u.t2.pop_gates[t_a][3] >> 56) & 0xFFULL);
                    int32_t new_fit = (int32_t)(nl * 24u + p_deg * 10u + p_bal * 16u) - (int32_t)(ps * 2u + pmc * 3u + (ac_max >> 2));
                    int32_t old_fit = (int32_t)(old_nl * 24u + old_deg * 10u + old_bal * 16u) - (int32_t)(old_s * 2u);
                    if (new_fit >= old_fit || old_nl == 0u) {
                        slot->u.t2.pop_gates[t_a][0] = pg[0];
                        slot->u.t2.pop_gates[t_a][1] = pg[1];
                        slot->u.t2.pop_gates[t_a][2] = pg[2];
                        slot->u.t2.pop_gates[t_a][3] = (pg[3] & 0x00000000FFFFFFFFULL) | pack_b_meta(ps, pmc, p_deg, nl, p_bal);
                        slot->u.t2.pop_tt[t_a] = w_tt;
                    }
                    if (nl > (uint32_t)slot->aux_b) slot->aux_b = (uint64_t)nl;

                    if (nl >= 16u && nl <= 28u) {
                        uint32_t di = p_deg - 2u;
                        uint32_t ni = nl - 16u;
                        uint32_t ac_q = (ac_max >> 2);
                        if (ac_q > 15u) ac_q = 15u;
                        uint16_t s_key = (uint16_t)((ps << 8) | (pmc << 4) | ac_q);
                        uint16_t mc_key = (uint16_t)((pmc << 8) | (ps << 4) | ac_q);
                        uint32_t beat_s = (s_key < slot->u.t2.pareto_s[p_bal][di][ni]) ? 1u : 0u;
                        uint32_t beat_mc = (mc_key < slot->u.t2.pareto_mc[p_bal][di][ni]) ? 1u : 0u;
                        if (beat_s != 0u) slot->u.t2.pareto_s[p_bal][di][ni] = s_key;
                        if (beat_mc != 0u) slot->u.t2.pareto_mc[p_bal][di][ni] = mc_key;

                        if (beat_s != 0u || beat_mc != 0u) {
                            slot->aux_a += 1ULL;
                            bool elite = (nl == 28u && p_deg >= 3u)
                                      || (p_bal == 1u && p_deg >= 3u && nl >= 24u)
                                      || (p_bal == 1u && p_deg >= 4u && nl >= 22u)
                                      || (nl >= 26u && p_deg >= 3u);
                            if (elite) {
                                hits += 1ULL;
                                uint64_t sig_lo = sm64_mix(0x424F4F4C36000000ULL ^ w_tt ^ ((uint64_t)ps << 8) ^ ((uint64_t)pmc << 16));
                                uint64_t sig_hi = sm64_mix(p_anf ^ ((uint64_t)nl << 24) ^ ((uint64_t)p_deg << 32) ^ ((uint64_t)ac_max << 40));
                                int64_t sc = ((int64_t)(nl * 100u + p_deg * 20u + p_bal * 40u) - (int64_t)(ps * 8u + pmc * 12u)) * 65536LL - (int64_t)(ac_max * 256u);
                                if (sc > 0LL && (uint64_t)sc > max_sc) max_sc = (uint64_t)sc;
                                if (emitted_here == 0u && check_and_mark_seen(slot, sig_lo)) {
                                    uint32_t out_i = claim_out_slot(&stats->records_emitted, cfg->max_out_records, track_soft_cap(cfg, R3_KIND_BOOL6_PARETO));
                                    if (out_i < cfg->max_out_records) {
                                        R2CandidateRecord* rec = &out_records[out_i];
                                        rec->seed_u64 = cfg->seed_u64;
                                        rec->batch_seq = cfg->batch_seq;
                                        rec->work_id = (warp_gid << 20) | ((uint64_t)it << 1) | (uint64_t)pr;
                                        rec->hunt_id = R3_HUNT_ID_NATIVE;
                                        rec->kind_id = R3_KIND_BOOL6_PARETO;
                                        rec->score_q16 = sc;
                                        rec->secondary_metric = (int64_t)(((uint64_t)nl << 40) | ((uint64_t)p_deg << 32) | ((uint64_t)p_bal << 24) | ((uint64_t)ps << 16) | ((uint64_t)pmc << 8) | (uint64_t)ac_max);
                                        rec->sig_lo = sig_lo;
                                        rec->sig_hi = sig_hi;
                                        rec->payload_u64[0] = (uint64_t)ps | ((uint64_t)pmc << 8) | ((uint64_t)p_deg << 16) | ((uint64_t)nl << 24)
                                                            | ((uint64_t)w_max << 32) | ((uint64_t)ac_max << 40) | ((uint64_t)p_wt << 48) | ((uint64_t)p_bal << 56);
                                        rec->payload_u64[1] = w_tt;
                                        rec->payload_u64[2] = p_anf;
                                        uint64_t pflags = (uint64_t)beat_s | ((uint64_t)beat_mc << 1)
                                                        | ((nl == 28u) ? 4ULL : 0ULL)
                                                        | ((p_bal == 1u && p_deg >= 4u && nl >= 24u) ? 8ULL : 0ULL)
                                                        | (6ULL << 16);
                                        rec->payload_u64[3] = pflags;
                                        rec->payload_u64[4] = pg[0];
                                        rec->payload_u64[5] = pg[1];
                                        rec->payload_u64[6] = pg[2];
                                        rec->payload_u64[7] = pg[3] & 0x00000000FFFFFFFFULL;
                                        #pragma clang loop unroll(disable)
                                        for (uint32_t k = 8u; k < 24u; k++) rec->payload_u64[k] = 0ULL;
                                        emitted_here = 1u;
                                        slot->emit_count += 1ULL;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if (lane == 0u) {
        slot->rng_state = rng;
        slot->step_counter += (uint64_t)cfg->inner_iters;
        slot->best_score = max_sc;
        g_lds.warp_red[warp_id][0] = evals;
        g_lds.warp_red[warp_id][1] = hits;
        g_lds.warp_red[warp_id][2] = sm64_mix(rng ^ slot->aux_a ^ slot->u.t2.pop_tt[0]);
        g_lds.warp_red[warp_id][3] = sm64_mix(max_sc ^ slot->aux_b ^ warp_gid);
        g_lds.warp_red[warp_id][4] = max_sc;
        g_lds.warp_red[warp_id][5] = (uint64_t)emitted_here;
        g_lds.warp_red[warp_id][6] = 0ULL;
    }
}

// --- Round-4 Open 7-Variable Boolean Multiplicative Complexity Frontier (`bool7`) ---

DEV void init_track2_b7_warp(R3NativeWarpSlot* slot, const R3NativeConstBuf* cb, uint64_t seed_u64, uint64_t warp_gid, uint32_t warp_id, uint32_t lane) {
    uint64_t wrng = sm64_mix(seed_u64 ^ (warp_gid * 0x9E3779B97F4A7C15ULL) ^ 0x52344E4154323707ULL);
    if (lane == 0u) {
        slot->rng_state = wrng;
        slot->init_magic_kind = R3_ARENA_INIT_MAGIC_HI | (uint64_t)R3_KIND_BOOL6_PARETO | (7ULL << 16);
        slot->step_counter = 0ULL;
        slot->emit_count = 0ULL;
        slot->aux_a = 0ULL;
        slot->aux_b = 0ULL;
        slot->seen_cursor = 0ULL;
        slot->best_score = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 64u; i++) slot->seen_sigs[i] = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t b = 0u; b < 2u; b++) {
            #pragma clang loop unroll(disable)
            for (uint32_t d = 0u; d < 5u; d++) {
                #pragma clang loop unroll(disable)
                for (uint32_t n = 0u; n < 17u; n++) {
                    slot->u.t2b7.pareto_s[b][d][n] = 0xFFFFu;
                    slot->u.t2b7.pareto_mc[b][d][n] = 0xFFFFu;
                }
            }
        }
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 19u; i++) slot->u.t2b7.pad_b7[i] = 0ULL;
    }
    uint64_t lrng = sm64_mix(wrng ^ ((uint64_t)(lane + 1u) * 0xBF58476D1CE4E5B9ULL));
    #pragma clang loop unroll(disable)
    for (uint32_t p = 0u; p < 2u; p++) {
        uint32_t idx = lane + p * 32u;
        if (idx >= 48u) continue;
        uint64_t g0 = 0ULL, g1 = 0ULL, g2 = 0ULL, g3 = 0ULL;
        uint32_t ng = 0u;
        gen_random_bool_circuit(lrng, 7u, 7u, 10u, g0, g1, g2, g3, ng);
        uint64_t tt_lo = eval_bool7_half_lds(g0, g1, g2, g3, ng, 0ULL, cb, g_lds.u.bl.wires[warp_id][lane]);
        uint64_t tt_hi = eval_bool7_half_lds(g0, g1, g2, g3, ng, 0xFFFFFFFFFFFFFFFFULL, cb, g_lds.u.bl.wires[warp_id][lane]);
        uint64_t al = 0ULL, ah = 0ULL;
        uint32_t deg = 0u;
        mobius_anf_deg7(tt_lo, tt_hi, cb, al, ah, deg);
        uint32_t wt = (uint32_t)__builtin_popcountll(tt_lo) + (uint32_t)__builtin_popcountll(tt_hi);
        uint32_t bal = (wt == 64u) ? 1u : 0u;
        slot->u.t2b7.pop_gates[idx][0] = g0;
        slot->u.t2b7.pop_gates[idx][1] = g1;
        slot->u.t2b7.pop_gates[idx][2] = g2;
        slot->u.t2b7.pop_gates[idx][3] = g3;
        slot->u.t2b7.pop_meta[idx] = pack_b_meta(ng, 0u, deg, 0u, bal) | (uint64_t)wt;
        slot->u.t2b7.pop_tt[idx][0] = tt_lo;
        slot->u.t2b7.pop_tt[idx][1] = tt_hi;
    }
}

DEV void step_track2_b7_warp(
    R3NativeWarpSlot* slot,
    const R3NativeConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint64_t rng = w32_bcast_u64(slot->rng_state, 0u);
    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint32_t emitted_here = 0u;
    uint64_t max_sc = slot->best_score;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < cfg->inner_iters; it++) {
        uint64_t step_seed = 0ULL;
        if (lane == 0u) step_seed = sm64_next(rng);
        step_seed = w32_bcast_u64(step_seed, 0u);
        uint64_t lrng = sm64_mix(step_seed ^ ((uint64_t)(lane + 1u) * 0x517CC1B727220A95ULL));

        uint32_t p_idx = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), 48u);
        uint64_t g0 = slot->u.t2b7.pop_gates[p_idx][0];
        uint64_t g1 = slot->u.t2b7.pop_gates[p_idx][1];
        uint64_t g2 = slot->u.t2b7.pop_gates[p_idx][2];
        uint64_t g3 = slot->u.t2b7.pop_gates[p_idx][3];
        uint32_t ng = (uint32_t)((slot->u.t2b7.pop_meta[p_idx] >> 56) & 0xFFULL);

        if (ng < 5u || ng > R3_MAX_BOOL7_GATES) {
            gen_random_bool_circuit(lrng, 7u, 7u, 10u, g0, g1, g2, g3, ng);
        } else {
            uint32_t mm = lane & 7u;
            if (mm == 7u) {
                gen_random_bool_circuit(lrng, 7u, 7u, 10u, g0, g1, g2, g3, ng);
            } else if (mm == 5u && ng > 6u) {
                ng -= 1u;
                set_b_gate(g0, g1, g2, g3, ng, 0u);
            } else if (mm == 6u && ng < R3_MAX_BOOL7_GATES) {
                uint64_t r = sm64_next(lrng);
                uint32_t nw = 7u + ng;
                uint32_t op = mod_u32_small((uint32_t)(r & 0xFFu), 5u);
                uint32_t u = nw - 1u;
                uint32_t v = mod_u32_small((uint32_t)((r >> 8) & 0xFFu), nw - 1u);
                set_b_gate(g0, g1, g2, g3, ng, make_b_gate(op, u, v));
                ng += 1u;
            } else if (mm == 4u) {
                // Linearize one gate (XOR/XNOR) to aggressively push multiplicative complexity MC down!
                uint32_t gi = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), ng);
                uint16_t pk = get_b_gate(g0, g1, g2, g3, gi);
                uint32_t u = (uint32_t)(pk >> 5) & 31u;
                uint32_t v = (uint32_t)pk & 31u;
                uint32_t nop = ((sm64_next(lrng) & 1ULL) == 0ULL) ? 1u : 4u;
                set_b_gate(g0, g1, g2, g3, gi, make_b_gate(nop, u, v));
            } else {
                uint32_t nmut = (mm == 3u) ? 2u : 1u;
                #pragma clang loop unroll(disable)
                for (uint32_t m = 0u; m < nmut; m++) {
                    uint64_t r = sm64_next(lrng);
                    uint32_t gi = mod_u32_small((uint32_t)(r & 0xFFu), ng);
                    uint32_t nw = 7u + gi;
                    uint32_t op = mod_u32_small((uint32_t)((r >> 8) & 0xFFu), 5u);
                    uint32_t u = mod_u32_small((uint32_t)((r >> 16) & 0xFFu), nw);
                    uint32_t v = mod_u32_small((uint32_t)((r >> 24) & 0xFFu), nw - 1u);
                    if (v >= u) v += 1u;
                    set_b_gate(g0, g1, g2, g3, gi, make_b_gate(op, u, v));
                }
            }
        }

        uint64_t tt_lo = eval_bool7_half_lds(g0, g1, g2, g3, ng, 0ULL, cb, g_lds.u.bl.wires[warp_id][lane]);
        uint64_t tt_hi = eval_bool7_half_lds(g0, g1, g2, g3, ng, 0xFFFFFFFFFFFFFFFFULL, cb, g_lds.u.bl.wires[warp_id][lane]);

        // Stage candidate gates + tt into LDS to keep VGPRs <= 96 across Wave32 reductions!
        g_lds.u.bl.wires[warp_id][lane][0] = g0;
        g_lds.u.bl.wires[warp_id][lane][1] = g1;
        g_lds.u.bl.wires[warp_id][lane][2] = g2;
        g_lds.u.bl.wires[warp_id][lane][3] = g3;
        g_lds.u.bl.wires[warp_id][lane][4] = (uint64_t)ng;

        uint32_t raw_mc = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < ng; i++) {
            uint32_t op = (uint32_t)(get_b_gate(g0, g1, g2, g3, i) >> 13) & 7u;
            if (op == 0u || op == 2u || op == 3u) raw_mc += 1u;
        }

        uint64_t al = 0ULL, ah = 0ULL;
        uint32_t deg = 0u;
        mobius_anf_deg7(tt_lo, tt_hi, cb, al, ah, deg);
        uint32_t wt = (uint32_t)__builtin_popcountll(tt_lo) + (uint32_t)__builtin_popcountll(tt_hi);
        uint32_t d_bal = (wt >= 64u) ? (wt - 64u) : (64u - wt);
        uint32_t d_near = (d_bal >= 6u) ? (d_bal - 6u) : (6u - d_bal);
        uint32_t anf_pop = (uint32_t)__builtin_popcountll(al) + (uint32_t)__builtin_popcountll(ah);

        uint32_t sc_bal = (deg >= 3u ? (7u - deg) * 20u : 220u) + d_bal * 8u + raw_mc * 4u + ng + ((anf_pop < 10u) ? 40u : 0u);
        uint32_t sc_mc  = (deg >= 3u ? (7u - deg) * 16u : 220u) + d_near * 8u + raw_mc * 8u + ng + ((anf_pop < 8u) ? 40u : 0u);

        uint64_t k0 = ((uint64_t)sc_bal << 32) | (sm64_next(lrng) & 0xFFFFFFFFULL);
        uint64_t k1 = ((uint64_t)sc_mc  << 32) | (sm64_next(lrng) & 0xFFFFFFFFULL);
        uint64_t wk0 = 0ULL, wk1 = 0ULL;
        uint32_t wl0 = 0u, wl1 = 0u;
        w32_argmin_u64(k0, lane, wk0, wl0);
        w32_argmin_u64(k1, lane, wk1, wl1);
        evals += 32ULL;

        #pragma clang loop unroll(disable)
        for (uint32_t pr = 0u; pr < 2u; pr++) {
            uint32_t wl = (pr == 0u) ? wl0 : wl1;
            if (pr == 1u && wl1 == wl0) continue;
            uint64_t w_lo = w32_bcast_u64(tt_lo, wl);
            uint64_t w_hi = w32_bcast_u64(tt_hi, wl);
            uint32_t w_max = 0u, nl = 0u, ac_max = 0u;
            w32_fwht_ac128(w_lo, w_hi, lane, w_max, nl, ac_max);
            evals += 1ULL;

            if (lane == 0u) {
                uint64_t* wg = g_lds.u.bl.wires[warp_id][wl];
                uint64_t* pg = &g_lds.u.bl.wires[warp_id][0][5];
                uint32_t cng = (uint32_t)wg[4];
                uint32_t ps = 0u, pmc = 0u;
                prune_bool_packed(wg[0], wg[1], wg[2], wg[3], cng, 7u, pg[0], pg[1], pg[2], pg[3], ps, pmc);

                uint64_t pal = 0ULL, pah = 0ULL;
                uint32_t p_deg = 0u;
                mobius_anf_deg7(w_lo, w_hi, cb, pal, pah, p_deg);
                uint32_t p_wt = (uint32_t)__builtin_popcountll(w_lo) + (uint32_t)__builtin_popcountll(w_hi);
                uint32_t p_bal = (p_wt == 64u) ? 1u : 0u;

                if (ps >= 1u && ps <= R3_MAX_BOOL7_GATES && p_deg >= 3u && p_deg <= 7u) {
                    uint32_t t_a = mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), 48u);
                    uint64_t old_m = slot->u.t2b7.pop_meta[t_a];
                    uint32_t old_nl = (uint32_t)((old_m >> 48) & 0xFFULL);
                    uint32_t old_deg = (uint32_t)((old_m >> 40) & 0xFFULL);
                    uint32_t old_mc = (uint32_t)((old_m >> 33) & 0x7FULL);
                    uint32_t old_bal = (uint32_t)((old_m >> 32) & 1ULL);
                    uint32_t old_s = (uint32_t)((old_m >> 56) & 0xFFULL);
                    int32_t new_fit = (int32_t)(nl * 20u + p_deg * 16u + p_bal * 24u) - (int32_t)(pmc * 10u + ps * 2u + (ac_max >> 3));
                    int32_t old_fit = (int32_t)(old_nl * 20u + old_deg * 16u + old_bal * 24u) - (int32_t)(old_mc * 10u + old_s * 2u);
                    if (new_fit >= old_fit || old_nl == 0u) {
                        slot->u.t2b7.pop_gates[t_a][0] = pg[0];
                        slot->u.t2b7.pop_gates[t_a][1] = pg[1];
                        slot->u.t2b7.pop_gates[t_a][2] = pg[2];
                        slot->u.t2b7.pop_gates[t_a][3] = pg[3];
                        slot->u.t2b7.pop_meta[t_a] = pack_b_meta(ps, pmc, p_deg, nl, p_bal) | (uint64_t)p_wt;
                        slot->u.t2b7.pop_tt[t_a][0] = w_lo;
                        slot->u.t2b7.pop_tt[t_a][1] = w_hi;
                    }
                    if (nl > (uint32_t)slot->aux_b) slot->aux_b = (uint64_t)nl;

                    if (nl >= 40u && nl <= 56u) {
                        uint32_t di = p_deg - 3u;
                        uint32_t ni = nl - 40u;
                        uint32_t ac_q = (ac_max >> 3);
                        if (ac_q > 15u) ac_q = 15u;
                        uint32_t ps_q = (ps > 15u) ? 15u : ps;
                        uint32_t pmc_q = (pmc > 15u) ? 15u : pmc;
                        uint16_t s_key = (uint16_t)((ps << 8) | (pmc_q << 4) | ac_q);
                        uint16_t mc_key = (uint16_t)((pmc << 8) | (ps_q << 4) | ac_q);
                        uint32_t beat_s = (s_key < slot->u.t2b7.pareto_s[p_bal][di][ni]) ? 1u : 0u;
                        uint32_t beat_mc = (mc_key < slot->u.t2b7.pareto_mc[p_bal][di][ni]) ? 1u : 0u;
                        if (beat_s != 0u) slot->u.t2b7.pareto_s[p_bal][di][ni] = s_key;
                        if (beat_mc != 0u) slot->u.t2b7.pareto_mc[p_bal][di][ni] = mc_key;

                        if (beat_s != 0u || beat_mc != 0u) {
                            slot->aux_a += 1ULL;
                            bool elite = (nl >= 52u && p_deg >= 4u)
                                      || (p_bal == 1u && p_deg >= 5u && nl >= 48u)
                                      || (p_deg >= 6u && nl >= 48u);
                            if (elite) {
                                hits += 1ULL;
                                uint64_t sig_lo = sm64_mix(0x424F4F4C37000000ULL ^ w_lo ^ sm64_mix(w_hi) ^ ((uint64_t)ps << 8) ^ ((uint64_t)pmc << 16));
                                uint64_t sig_hi = sm64_mix(pal ^ sm64_mix(pah) ^ ((uint64_t)nl << 24) ^ ((uint64_t)p_deg << 32) ^ ((uint64_t)ac_max << 40));
                                int64_t sc = ((int64_t)(nl * 100u + p_deg * 30u + p_bal * 60u) - (int64_t)(pmc * 20u + ps * 6u)) * 65536LL - (int64_t)(ac_max * 128u);
                                if (sc > 0LL && (uint64_t)sc > max_sc) max_sc = (uint64_t)sc;
                                if (emitted_here == 0u && check_and_mark_seen(slot, sig_lo)) {
                                    uint32_t out_i = claim_out_slot(&stats->records_emitted, cfg->max_out_records, track_soft_cap(cfg, R3_KIND_BOOL6_PARETO));
                                    if (out_i < cfg->max_out_records) {
                                        R2CandidateRecord* rec = &out_records[out_i];
                                        rec->seed_u64 = cfg->seed_u64;
                                        rec->batch_seq = cfg->batch_seq;
                                        rec->work_id = (warp_gid << 20) | ((uint64_t)it << 1) | (uint64_t)pr;
                                        rec->hunt_id = R3_HUNT_ID_NATIVE;
                                        rec->kind_id = R3_KIND_BOOL6_PARETO;
                                        rec->score_q16 = sc;
                                        rec->secondary_metric = (int64_t)(((uint64_t)nl << 40) | ((uint64_t)p_deg << 32) | ((uint64_t)p_bal << 24) | ((uint64_t)ps << 16) | ((uint64_t)pmc << 8) | (uint64_t)ac_max);
                                        rec->sig_lo = sig_lo;
                                        rec->sig_hi = sig_hi;
                                        rec->payload_u64[0] = (uint64_t)ps | ((uint64_t)pmc << 8) | ((uint64_t)p_deg << 16) | ((uint64_t)nl << 24)
                                                            | ((uint64_t)w_max << 32) | ((uint64_t)ac_max << 40) | ((uint64_t)p_wt << 48) | ((uint64_t)p_bal << 56);
                                        rec->payload_u64[1] = w_lo;
                                        rec->payload_u64[2] = pal;
                                        uint64_t pflags = (uint64_t)beat_s | ((uint64_t)beat_mc << 1)
                                                        | ((nl >= 56u) ? 4ULL : 0ULL)
                                                        | ((p_bal == 1u && p_deg >= 5u && nl >= 52u) ? 8ULL : 0ULL)
                                                        | (7ULL << 16);
                                        rec->payload_u64[3] = pflags;
                                        rec->payload_u64[4] = pg[0];
                                        rec->payload_u64[5] = pg[1];
                                        rec->payload_u64[6] = pg[2];
                                        rec->payload_u64[7] = pg[3];
                                        rec->payload_u64[8] = w_hi;
                                        rec->payload_u64[9] = pah;
                                        #pragma clang loop unroll(disable)
                                        for (uint32_t k = 10u; k < 24u; k++) rec->payload_u64[k] = 0ULL;
                                        emitted_here = 1u;
                                        slot->emit_count += 1ULL;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if (lane == 0u) {
        slot->rng_state = rng;
        slot->step_counter += (uint64_t)cfg->inner_iters;
        slot->best_score = max_sc;
        g_lds.warp_red[warp_id][0] = evals;
        g_lds.warp_red[warp_id][1] = hits;
        g_lds.warp_red[warp_id][2] = sm64_mix(rng ^ slot->aux_a ^ slot->u.t2b7.pop_tt[0][0] ^ slot->u.t2b7.pop_tt[0][1]);
        g_lds.warp_red[warp_id][3] = sm64_mix(max_sc ^ slot->aux_b ^ warp_gid);
        g_lds.warp_red[warp_id][4] = max_sc;
        g_lds.warp_red[warp_id][5] = (uint64_t)emitted_here;
        g_lds.warp_red[warp_id][6] = 0ULL;
    }
}

// ============================================================================
// SUB-TRACK 3 (`kind_id = 3`): 8 Hard Crypto/ISA Target BV Minimization
//   (s = 2..12 ops, W in {8, 16, 32, 64}, in_width in {4, 8, 64})
// ============================================================================

DEV uint64_t clmul64_lo(uint64_t a, uint64_t b) {
    uint64_t res = 0ULL;
    #pragma clang loop unroll(disable)
    while (b != 0ULL) {
        uint32_t tz = (uint32_t)__builtin_ctzll(b);
        res ^= (a << tz);
        b &= (b - 1ULL);
    }
    return res;
}

DEV uint32_t get_bv12_inst(uint64_t w0, uint64_t w1, uint64_t w2, uint32_t idx) {
    uint64_t v0 = (idx < 5u) ? ((w0 >> (idx * 12u)) & 0xFFFULL) : 0ULL;
    uint64_t v1 = (idx >= 5u && idx < 10u) ? ((w1 >> ((idx - 5u) * 12u)) & 0xFFFULL) : 0ULL;
    uint64_t v2 = (idx >= 10u) ? ((w2 >> ((idx - 10u) * 12u)) & 0xFFFULL) : 0ULL;
    return (uint32_t)(v0 | v1 | v2);
}

DEV void set_bv12_inst(uint64_t& w0, uint64_t& w1, uint64_t& w2, uint32_t idx, uint32_t c12) {
    uint64_t val = (uint64_t)(c12 & 0xFFFu);
    uint64_t k0 = (idx < 5u) ? 0xFFFULL : 0ULL;
    uint32_t s0 = (idx < 5u) ? (idx * 12u) : 0u;
    w0 = (w0 & ~(k0 << s0)) | ((val & k0) << s0);

    uint64_t k1 = (idx >= 5u && idx < 10u) ? 0xFFFULL : 0ULL;
    uint32_t s1 = (idx >= 5u && idx < 10u) ? ((idx - 5u) * 12u) : 0u;
    w1 = (w1 & ~(k1 << s1)) | ((val & k1) << s1);

    uint64_t k2 = (idx >= 10u) ? 0xFFFULL : 0ULL;
    uint32_t s2 = (idx >= 10u) ? ((idx - 10u) * 12u) : 0u;
    w2 = (w2 & ~(k2 << s2)) | ((val & k2) << s2);
}

DEV uint32_t bv_is_carry_op(uint32_t op) { return (op <= 2u) ? 1u : 0u; }
DEV uint32_t bv_is_comm_op(uint32_t op)  { return (op == 0u || op == 2u || op == 3u || op == 4u || op == 5u || op == 9u) ? 1u : 0u; }
DEV uint32_t bv_is_unary_or_shift(uint32_t op) { return (op == 6u || op == 7u || op == 8u) ? 1u : 0u; }

DEV uint64_t eval_bv12_lds(
    uint64_t w0, uint64_t w1, uint64_t w2, uint32_t len,
    uint64_t vx, uint64_t vy, uint32_t width, uint64_t out_mask,
    uint64_t* wires12
) {
    uint64_t last = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < len; i++) {
        uint32_t c12 = get_bv12_inst(w0, w1, w2, i);
        uint32_t op = (c12 >> 8) & 15u;
        uint32_t u = (c12 >> 4) & 15u;
        uint32_t v = c12 & 15u;
        uint64_t a = (u == 0u) ? vx : ((u == 1u) ? vy : ((u == 2u) ? 0ULL : ((u == 3u) ? 1ULL : wires12[u - 4u])));
        uint64_t b = 0ULL;
        if (bv_is_unary_or_shift(op) == 0u) {
            b = (v == 0u) ? vx : ((v == 1u) ? vy : ((v == 2u) ? 0ULL : ((v == 3u) ? 1ULL : wires12[v - 4u])));
        }
        uint64_t res = 0ULL;
        if (op == 0u) res = (a + b) & out_mask;
        else if (op == 1u) res = (a - b) & out_mask;
        else if (op == 2u) res = (a * b) & out_mask;
        else if (op == 3u) res = (a ^ b) & out_mask;
        else if (op == 4u) res = (a & b) & out_mask;
        else if (op == 5u) res = (a | b) & out_mask;
        else if (op == 6u) res = (~a) & out_mask;
        else if (op == 7u) {
            uint32_t sh = (v & 15u) + 1u;
            res = (sh < width) ? ((a << sh) & out_mask) : 0ULL;
        } else if (op == 8u) {
            uint32_t sh = (v & 15u) + 1u;
            res = (sh < width) ? (a >> sh) : 0ULL;
        } else {
            res = clmul64_lo(a, b) & out_mask;
        }
        wires12[i] = res;
        last = res;
    }
    return last;
}

DEV void prune_canon_bv12(
    uint64_t in_w0, uint64_t in_w1, uint64_t in_w2, uint32_t n_in, uint32_t tgt_id,
    uint64_t& out_w0, uint64_t& out_w1, uint64_t& out_w2,
    uint32_t& out_len, uint32_t& out_carry, uint32_t& out_vm
) {
    if (n_in == 0u || n_in > R3_MAX_BV_INSTS) {
        out_w0 = 0ULL; out_w1 = 0ULL; out_w2 = 0ULL; out_len = 0u; out_carry = 0u; out_vm = 0u;
        return;
    }
    uint32_t live = 1u << (n_in - 1u);
    #pragma clang loop unroll(disable)
    for (int32_t i = (int32_t)n_in - 1; i >= 0; i--) {
        if ((live >> (uint32_t)i) & 1u) {
            uint32_t c12 = get_bv12_inst(in_w0, in_w1, in_w2, (uint32_t)i);
            uint32_t op = (c12 >> 8) & 15u;
            uint32_t u = (c12 >> 4) & 15u;
            uint32_t v = c12 & 15u;
            if (u >= 4u && (u - 4u) < (uint32_t)i) live |= (1u << (u - 4u));
            if (bv_is_unary_or_shift(op) == 0u && v >= 4u && (v - 4u) < (uint32_t)i) live |= (1u << (v - 4u));
        }
    }
    uint64_t rmap = 0ULL | (1ULL << 4) | (2ULL << 8) | (3ULL << 12);
    uint64_t nw0 = 0ULL, nw1 = 0ULL, nw2 = 0ULL;
    uint32_t ol = 0u, hc = 0u, vm = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n_in; i++) {
        if ((live >> i) & 1u) {
            uint32_t c12 = get_bv12_inst(in_w0, in_w1, in_w2, i);
            uint32_t op = (c12 >> 8) & 15u;
            uint32_t u = (c12 >> 4) & 15u;
            uint32_t v = c12 & 15u;
            uint32_t nu = (uint32_t)((rmap >> (u << 2)) & 15ULL);
            uint32_t nv = 0u;
            if (op == 6u) {
                nv = 0u;
            } else if (op == 7u || op == 8u) {
                nv = v & 15u;
            } else {
                nv = (uint32_t)((rmap >> (v << 2)) & 15ULL);
                if (bv_is_comm_op(op) != 0u && nu > nv) {
                    uint32_t t = nu; nu = nv; nv = t;
                }
            }
            if (bv_is_carry_op(op) != 0u) hc = 1u;
            if (nu < 2u) vm |= (1u << nu);
            if (bv_is_unary_or_shift(op) == 0u && nv < 2u) vm |= (1u << nv);
            rmap |= ((uint64_t)(4u + ol) << ((4u + i) << 2));
            set_bv12_inst(nw0, nw1, nw2, ol, (op << 8) | (nu << 4) | nv);
            ol += 1u;
        }
    }
    nw0 |= ((uint64_t)ol << 60);
    nw1 |= ((uint64_t)(tgt_id & 15u) << 60);
    nw2 |= ((uint64_t)hc << 24) | ((uint64_t)vm << 25);
    out_w0 = nw0;
    out_w1 = nw1;
    out_w2 = nw2;
    out_len = ol;
    out_carry = hc;
    out_vm = vm;
}

DEV uint32_t pick_bv12_wire(uint32_t raw, uint32_t nw, uint32_t n_vars) {
    if (n_vars == 1u) {
        uint32_t k = mod_u32_small(raw, nw - 1u);
        return (k == 0u) ? 0u : (k + 1u);
    }
    return mod_u32_small(raw, nw);
}

DEV uint32_t gen_bv12_inst(uint64_t& rng, uint32_t idx, uint32_t n_vars, uint32_t width) {
    uint64_t r = sm64_next(rng);
    uint32_t nw = 4u + idx;
    uint32_t op = mod_u32_small((uint32_t)(r & 0xFFu), 10u);
    uint32_t u = (idx > 0u && ((r >> 8) & 3ULL) == 0ULL)
               ? (nw - 1u)
               : pick_bv12_wire((uint32_t)((r >> 12) & 0xFFu), nw, n_vars);
    uint32_t v = 0u;
    if (op == 6u) {
        v = 0u;
    } else if (op == 7u || op == 8u) {
        uint32_t max_sh = (width <= 16u) ? (width - 1u) : 16u;
        v = mod_u32_small((uint32_t)((r >> 24) & 0xFFu), max_sh);
    } else {
        v = pick_bv12_wire((uint32_t)((r >> 24) & 0xFFu), nw, n_vars);
        if ((op == 1u || op == 3u || op == 4u || op == 5u) && v == u) {
            v = (u == 0u) ? ((n_vars >= 2u) ? 1u : 2u) : 0u;
        }
    }
    return (op << 8) | (u << 4) | v;
}

DEV void gen_random_bv12(
    uint64_t& rng, uint32_t min_l, uint32_t max_l, uint32_t tgt_id, uint32_t n_vars, uint32_t width,
    uint64_t& w0, uint64_t& w1, uint64_t& w2, uint32_t& out_len
) {
    w0 = 0ULL; w1 = 0ULL; w2 = 0ULL;
    uint32_t span = (max_l >= min_l) ? (max_l - min_l + 1u) : 1u;
    uint32_t n = min_l + mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), span);
    if (n > R3_MAX_BV_INSTS) n = R3_MAX_BV_INSTS;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n; i++) {
        set_bv12_inst(w0, w1, w2, i, gen_bv12_inst(rng, i, n_vars, width));
    }
    w0 |= ((uint64_t)n << 60);
    w1 |= ((uint64_t)(tgt_id & 15u) << 60);
    out_len = n;
}

DEV void eval_bv12_fit16(
    uint64_t w0, uint64_t w1, uint64_t w2, uint32_t len, uint32_t tgt_id,
    const R3NativeConstBuf* cb, uint64_t* wires12,
    uint32_t& out_err16, uint32_t& out_exact16, uint32_t& out_prefix_len
) {
    uint32_t width = (uint32_t)cb->bv_target_meta[tgt_id][0];
    uint64_t out_mask = cb->bv_target_meta[tgt_id][1];
    uint64_t in_mask = cb->bv_target_meta[tgt_id][2];
    uint32_t exact_mask = (1u << len) - 1u;
    uint32_t err_last = 0u;
    uint32_t exact_last = 0u;

    #pragma clang loop unroll(disable)
    for (uint32_t t = 0u; t < 16u; t++) {
        uint64_t vx = cb->bv_vecs[t][0] & in_mask & out_mask;
        uint64_t vy = cb->bv_vecs[t][1] & in_mask & out_mask;
        uint64_t tgt = cb->bv_target_out[tgt_id][t] & out_mask;
        uint64_t val = eval_bv12_lds(w0, w1, w2, len, vx, vy, width, out_mask, wires12);
        uint64_t diff = (val ^ tgt) & out_mask;
        if (diff == 0ULL) exact_last += 1u;
        else err_last += (uint32_t)__builtin_popcountll(diff);

        if (exact_mask != 0u) {
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < len; i++) {
                if (((exact_mask >> i) & 1u) != 0u && wires12[i] != tgt) {
                    exact_mask &= ~(1u << i);
                }
            }
        }
    }

    if (exact_mask != 0u) {
        out_err16 = 0u;
        out_exact16 = 16u;
        out_prefix_len = (uint32_t)__builtin_ctz(exact_mask) + 1u;
    } else {
        out_err16 = err_last;
        out_exact16 = exact_last;
        out_prefix_len = len;
    }
}

DEV bool verify_bv12_target_64(
    uint64_t w0, uint64_t w1, uint64_t w2, uint32_t len, uint32_t tgt_id,
    const R3NativeConstBuf* cb, uint64_t* wires12, uint64_t& out_fp64
) {
    uint32_t width = (uint32_t)cb->bv_target_meta[tgt_id][0];
    uint64_t out_mask = cb->bv_target_meta[tgt_id][1];
    uint64_t in_mask = cb->bv_target_meta[tgt_id][2];
    uint64_t h = 0x5233425654475435ULL ^ ((uint64_t)tgt_id << 48);
    #pragma clang loop unroll(disable)
    for (uint32_t t = 0u; t < 64u; t++) {
        uint64_t vx = cb->bv_vecs[t][0] & in_mask & out_mask;
        uint64_t vy = cb->bv_vecs[t][1] & in_mask & out_mask;
        uint64_t tgt = cb->bv_target_out[tgt_id][t] & out_mask;
        uint64_t val = eval_bv12_lds(w0, w1, w2, len, vx, vy, width, out_mask, wires12);
        if (val != tgt) return false;
        h = sm64_mix(h ^ val ^ ((uint64_t)t << 56));
    }
    out_fp64 = h;
    return true;
}

DEV void init_track3_warp_clean(R3NativeWarpSlot* slot, const R3NativeConstBuf* cb, uint64_t seed_u64, uint64_t warp_gid, uint32_t warp_id, uint32_t lane) {
    uint64_t wrng = sm64_mix(seed_u64 ^ (warp_gid * 0x9E3779B97F4A7C15ULL) ^ 0x52344E4154330005ULL);
    uint32_t tgt_id = (uint32_t)(warp_gid & 7ULL);
    uint32_t width = (uint32_t)cb->bv_target_meta[tgt_id][0];
    uint32_t n_vars = (uint32_t)cb->bv_target_meta[tgt_id][3];

    if (lane == 0u) {
        slot->rng_state = wrng;
        slot->init_magic_kind = R3_ARENA_INIT_MAGIC_HI | (uint64_t)R3_KIND_BV_SUPEROPT;
        slot->step_counter = 0ULL;
        slot->emit_count = 0ULL;
        slot->aux_a = 0ULL;
        slot->aux_b = 0ULL;
        slot->seen_cursor = 0ULL;
        slot->best_score = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 64u; i++) slot->seen_sigs[i] = 0ULL;
        slot->u.t3.best_exact_s = 0xFFFFFFFFu;
        slot->u.t3.best_err_bits = 0xFFFFFFFFu;
        slot->u.t3.tgt_id = tgt_id;
        slot->u.t3.pad_u32 = 0u;
        slot->u.t3.best_w0 = 0ULL;
        slot->u.t3.best_w1 = 0ULL;
        slot->u.t3.best_w2 = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 51u; i++) slot->u.t3.pad3[i] = 0ULL;
    }

    uint64_t lrng = sm64_mix(wrng ^ ((uint64_t)(lane + 1u) * 0xBF58476D1CE4E5B9ULL));
    #pragma clang loop unroll(disable)
    for (uint32_t p = 0u; p < 4u; p++) {
        uint32_t idx = lane + p * 32u;
        uint64_t rw0 = 0ULL, rw1 = 0ULL, rw2 = 0ULL;
        uint32_t n = 0u;
        gen_random_bv12(lrng, 2u, 7u, tgt_id, n_vars, width, rw0, rw1, rw2, n);
        uint32_t err16 = 0u, ex16 = 0u, plen = n;
        eval_bv12_fit16(rw0, rw1, rw2, n, tgt_id, cb, g_lds.u.bv.wires[warp_id][lane], err16, ex16, plen);
        uint32_t fkey = err16 * 32u + (16u - ex16) * 8u + plen;
        slot->u.t3.pop[idx].w0 = (rw0 & 0x0FFFFFFFFFFFFFFFULL) | ((uint64_t)plen << 60);
        slot->u.t3.pop[idx].w1 = rw1;
        slot->u.t3.pop[idx].w2 = (rw2 & 0x0000000007FFFFFFULL) | ((uint64_t)fkey << 32);
    }
}

DEV void step_track3_warp(
    R3NativeWarpSlot* slot,
    const R3NativeConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint64_t rng = w32_bcast_u64(slot->rng_state, 0u);
    uint32_t tgt_id = (uint32_t)__builtin_amdgcn_readfirstlane((int32_t)(warp_gid & 7ULL));
    uint32_t width = (uint32_t)cb->bv_target_meta[tgt_id][0];
    uint64_t in_mask = cb->bv_target_meta[tgt_id][2];
    uint32_t n_vars = (uint32_t)cb->bv_target_meta[tgt_id][3];
    uint32_t in_width = (in_mask == 0x0FULL) ? 4u : ((in_mask == 0xFFULL) ? 8u : 64u);

    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint32_t emitted_here = 0u;
    uint64_t max_sc = slot->best_score;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < cfg->inner_iters; it++) {
        uint64_t step_seed = 0ULL;
        if (lane == 0u) step_seed = sm64_next(rng);
        step_seed = w32_bcast_u64(step_seed, 0u);
        uint64_t lrng = sm64_mix(step_seed ^ ((uint64_t)(lane + 1u) * 0x94D049BB133111EBULL));

        uint64_t rw0 = 0ULL, rw1 = 0ULL, rw2 = 0ULL;
        uint32_t rlen = 0u;

        if (lane < 6u) {
            gen_random_bv12(lrng, 2u, 8u, tgt_id, n_vars, width, rw0, rw1, rw2, rlen);
        } else {
            uint32_t pool_base = ((lane & 1u) != 0u && lane < 22u) ? 64u : 0u;
            uint32_t best_pi = pool_base + (uint32_t)(sm64_next(lrng) & 63ULL);
            uint32_t best_pf = (uint32_t)(slot->u.t3.pop[best_pi].w2 >> 32);
            #pragma clang loop unroll(disable)
            for (uint32_t tc = 0u; tc < 2u; tc++) {
                uint32_t pi = pool_base + (uint32_t)(sm64_next(lrng) & 63ULL);
                uint32_t pf = (uint32_t)(slot->u.t3.pop[pi].w2 >> 32);
                if (pf < best_pf) {
                    best_pf = pf;
                    best_pi = pi;
                }
            }
            rw0 = slot->u.t3.pop[best_pi].w0;
            rw1 = slot->u.t3.pop[best_pi].w1;
            rw2 = slot->u.t3.pop[best_pi].w2 & 0x0000000000FFFFFFULL;
            rlen = (uint32_t)((rw0 >> 60) & 15ULL);
            if (rlen < 2u || rlen > R3_MAX_BV_INSTS) {
                gen_random_bv12(lrng, 2u, 6u, tgt_id, n_vars, width, rw0, rw1, rw2, rlen);
            } else if (lane < 22u) {
                uint32_t nmut = (lane < 16u) ? 1u : 2u;
                #pragma clang loop unroll(disable)
                for (uint32_t m = 0u; m < nmut; m++) {
                    uint32_t gi = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), rlen);
                    set_bv12_inst(rw0, rw1, rw2, gi, gen_bv12_inst(lrng, gi, n_vars, width));
                }
            } else if (lane < 27u) {
                uint32_t add_k = 1u + (uint32_t)(sm64_next(lrng) & 1ULL);
                if (rlen + add_k > R3_MAX_BV_INSTS) add_k = R3_MAX_BV_INSTS - rlen;
                if (add_k == 0u) {
                    uint32_t gi = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), rlen);
                    set_bv12_inst(rw0, rw1, rw2, gi, gen_bv12_inst(lrng, gi, n_vars, width));
                } else {
                    #pragma clang loop unroll(disable)
                    for (uint32_t a = 0u; a < add_k; a++) {
                        uint32_t idx = rlen + a;
                        uint32_t inst = gen_bv12_inst(lrng, idx, n_vars, width);
                        if ((sm64_next(lrng) & 1ULL) == 0ULL) {
                            uint32_t op = (inst >> 8) & 15u;
                            uint32_t v = inst & 15u;
                            uint32_t u_prev = 4u + idx - 1u;
                            if ((op == 1u || op == 3u || op == 4u || op == 5u) && v == u_prev) {
                                v = 0u;
                            }
                            inst = (op << 8) | (u_prev << 4) | v;
                        }
                        set_bv12_inst(rw0, rw1, rw2, idx, inst);
                    }
                    rlen += add_k;
                }
            } else {
                if (rlen > 2u) {
                    uint32_t drop_i = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), rlen);
                    uint32_t drop_inst = get_bv12_inst(rw0, rw1, rw2, drop_i);
                    uint32_t repl_w = (drop_inst >> 4) & 15u;
                    uint32_t drop_w = 4u + drop_i;
                    uint64_t sw0 = 0ULL, sw1 = 0ULL, sw2 = 0ULL;
                    uint32_t out_i = 0u;
                    #pragma clang loop unroll(disable)
                    for (uint32_t i = 0u; i < rlen; i++) {
                        if (i == drop_i) continue;
                        uint32_t c12 = get_bv12_inst(rw0, rw1, rw2, i);
                        uint32_t op = (c12 >> 8) & 15u;
                        uint32_t u = (c12 >> 4) & 15u;
                        uint32_t v = c12 & 15u;
                        if (u == drop_w) u = repl_w;
                        else if (u > drop_w) u -= 1u;
                        if (bv_is_unary_or_shift(op) == 0u) {
                            if (v == drop_w) v = repl_w;
                            else if (v > drop_w) v -= 1u;
                        }
                        set_bv12_inst(sw0, sw1, sw2, out_i, (op << 8) | (u << 4) | v);
                        out_i += 1u;
                    }
                    rw0 = sw0; rw1 = sw1; rw2 = sw2;
                    rlen = out_i;
                    if ((sm64_next(lrng) & 1ULL) == 0ULL) {
                        uint32_t gi = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), rlen);
                        set_bv12_inst(rw0, rw1, rw2, gi, gen_bv12_inst(lrng, gi, n_vars, width));
                    }
                } else {
                    gen_random_bv12(lrng, 2u, 5u, tgt_id, n_vars, width, rw0, rw1, rw2, rlen);
                }
            }
            rw0 = (rw0 & 0x0FFFFFFFFFFFFFFFULL) | ((uint64_t)rlen << 60);
            rw1 = (rw1 & 0x0FFFFFFFFFFFFFFFULL) | ((uint64_t)(tgt_id & 15u) << 60);
        }

        uint32_t err16 = 0u, ex16 = 0u, plen = rlen;
        eval_bv12_fit16(rw0, rw1, rw2, rlen, tgt_id, cb, g_lds.u.bv.wires[warp_id][lane], err16, ex16, plen);
        evals += 512ULL;

        rw0 = (rw0 & 0x0FFFFFFFFFFFFFFFULL) | ((uint64_t)plen << 60);
        rw2 = rw2 & 0x0000000000FFFFFFULL;
        rlen = plen;
        uint32_t exact64_ok = 0u;
        uint32_t my_v64 = 0u;
        uint64_t fp64 = 0ULL;

        if (err16 == 0u) {
            uint64_t pw0 = 0ULL, pw1 = 0ULL, pw2 = 0ULL;
            uint32_t pl = 0u, pc = 0u, pvm = 0u;
            prune_canon_bv12(rw0, rw1, rw2, plen, tgt_id, pw0, pw1, pw2, pl, pc, pvm);
            if (pl >= 2u && pl <= R3_MAX_BV_INSTS) {
                rw0 = pw0; rw1 = pw1; rw2 = pw2; rlen = pl;
                my_v64 = 64u;
                if (verify_bv12_target_64(rw0, rw1, rw2, rlen, tgt_id, cb, g_lds.u.bv.wires[warp_id][lane], fp64)) {
                    exact64_ok = 1u;
                }
            }
        }
        evals += (uint64_t)w32_sum_u32(my_v64, lane);

        uint32_t fkey = err16 * 32u + (16u - ex16) * 8u + rlen;
        g_lds.u.bv.wires[warp_id][lane][0] = rw0;
        g_lds.u.bv.wires[warp_id][lane][1] = rw1;
        g_lds.u.bv.wires[warp_id][lane][2] = rw2;
        g_lds.u.bv.wires[warp_id][lane][3] = fp64;
        g_lds.u.bv.wires[warp_id][lane][4] = ((uint64_t)fkey << 32) | (uint64_t)err16;

        uint64_t fit_key64 = ((uint64_t)fkey << 32) | (uint64_t)lane;
        uint64_t exact_key64 = (exact64_ok != 0u) ? (((uint64_t)rlen << 32) | (uint64_t)lane) : 0xFFFFFFFFFFFFFFFFULL;

        uint64_t win_fit_key = 0ULL, win_ex_key = 0ULL;
        uint32_t win_fit_lane = 0u, win_ex_lane = 0u;
        w32_argmin_u64(fit_key64, lane, win_fit_key, win_fit_lane);
        w32_argmin_u64(exact_key64, lane, win_ex_key, win_ex_lane);

        if (lane == 0u) {
            uint32_t div_lane = (it * 7u + 3u) & 31u;
            uint64_t* f_st = g_lds.u.bv.wires[warp_id][win_fit_lane];
            uint64_t* d_st = g_lds.u.bv.wires[warp_id][div_lane];
            uint32_t ferr = (uint32_t)(f_st[4] & 0xFFFFFFFFULL);
            uint32_t dfkey = (uint32_t)(d_st[4] >> 32);

            uint32_t fkey_win = (uint32_t)(win_fit_key >> 32);
            uint32_t r1 = (uint32_t)(sm64_next(rng) & 63ULL);
            uint32_t r2 = (uint32_t)(sm64_next(rng) & 63ULL);
            uint32_t f1 = (uint32_t)(slot->u.t3.pop[r1].w2 >> 32);
            uint32_t f2 = (uint32_t)(slot->u.t3.pop[r2].w2 >> 32);
            uint32_t rep = (f1 >= f2) ? r1 : r2;
            uint32_t rep_f = (f1 >= f2) ? f1 : f2;
            if (fkey_win <= rep_f) {
                slot->u.t3.pop[rep].w0 = f_st[0];
                slot->u.t3.pop[rep].w1 = f_st[1];
                slot->u.t3.pop[rep].w2 = (f_st[2] & 0x0000000007FFFFFFULL) | ((uint64_t)fkey_win << 32);
                slot->aux_a += 1ULL;
            }
            if (ferr < slot->u.t3.best_err_bits) slot->u.t3.best_err_bits = ferr;

            uint32_t dslot = 64u + (uint32_t)(sm64_next(rng) & 63ULL);
            slot->u.t3.pop[dslot].w0 = d_st[0];
            slot->u.t3.pop[dslot].w1 = d_st[1];
            slot->u.t3.pop[dslot].w2 = (d_st[2] & 0x0000000007FFFFFFULL) | ((uint64_t)dfkey << 32);

            if (win_ex_key != 0xFFFFFFFFFFFFFFFFULL) {
                uint64_t* e_st = g_lds.u.bv.wires[warp_id][win_ex_lane];
                uint64_t ex_w0 = e_st[0];
                uint64_t ex_w1 = e_st[1];
                uint64_t ex_w2 = e_st[2];
                uint64_t ex_fp64 = e_st[3];
                uint32_t win_s = (uint32_t)(win_ex_key >> 32);
                uint32_t win_carry = (uint32_t)((ex_w2 >> 24) & 1ULL);
                uint32_t win_vm = (uint32_t)((ex_w2 >> 25) & 3ULL);
                hits += 1ULL;
                slot->aux_b += 1ULL;

                uint32_t es = (uint32_t)(slot->aux_b & 3ULL);
                slot->u.t3.pop[es].w0 = ex_w0;
                slot->u.t3.pop[es].w1 = ex_w1;
                slot->u.t3.pop[es].w2 = (ex_w2 & 0x0000000007FFFFFFULL) | ((uint64_t)win_s << 32);

                uint64_t sc = ((uint64_t)(20u - win_s) * 1000ULL + (uint64_t)(width * 10u)) << 16;
                if (sc > max_sc) max_sc = sc;

                if (win_s < slot->u.t3.best_exact_s) {
                    slot->u.t3.best_exact_s = win_s;
                    slot->u.t3.best_w0 = ex_w0;
                    slot->u.t3.best_w1 = ex_w1;
                    slot->u.t3.best_w2 = ex_w2;

                    uint64_t sig_lo = sm64_mix(0x4256544754333500ULL ^ ((uint64_t)tgt_id << 40) ^ ((uint64_t)win_s << 32) ^ ex_w0 ^ sm64_mix(ex_w1));
                    uint64_t sig_hi = sm64_mix(ex_fp64 ^ ex_w2 ^ ((uint64_t)tgt_id << 24));
                    if (emitted_here == 0u && check_and_mark_seen(slot, sig_lo)) {
                        uint32_t out_i = claim_out_slot(&stats->records_emitted, cfg->max_out_records, track_soft_cap(cfg, R3_KIND_BV_SUPEROPT));
                        if (out_i < cfg->max_out_records) {
                            R2CandidateRecord* rec = &out_records[out_i];
                            rec->seed_u64 = cfg->seed_u64;
                            rec->batch_seq = cfg->batch_seq;
                            rec->work_id = (warp_gid << 20) | (uint64_t)it;
                            rec->hunt_id = R3_HUNT_ID_NATIVE;
                            rec->kind_id = R3_KIND_BV_SUPEROPT;
                            rec->score_q16 = (int64_t)sc;
                            rec->secondary_metric = (int64_t)(((uint64_t)tgt_id << 32) | ((uint64_t)win_s << 16) | ((uint64_t)width << 8) | (uint64_t)win_carry);
                            rec->sig_lo = sig_lo;
                            rec->sig_hi = sig_hi;
                            rec->payload_u64[0] = (uint64_t)tgt_id | ((uint64_t)win_s << 8) | ((uint64_t)width << 16)
                                                | ((uint64_t)in_width << 24) | ((uint64_t)win_carry << 32) | ((uint64_t)win_vm << 40);
                            rec->payload_u64[1] = ex_w0;
                            rec->payload_u64[2] = ex_w1;
                            rec->payload_u64[3] = ex_w2 & 0x0000000007FFFFFFULL;
                            rec->payload_u64[4] = ex_fp64;
                            #pragma clang loop unroll(disable)
                            for (uint32_t k = 5u; k < 24u; k++) rec->payload_u64[k] = 0ULL;
                            emitted_here = 1u;
                            slot->emit_count += 1ULL;
                        }
                    }
                }
            }
        }
    }

    if (lane == 0u) {
        slot->rng_state = rng;
        slot->step_counter += (uint64_t)cfg->inner_iters;
        slot->best_score = max_sc;
        g_lds.warp_red[warp_id][0] = evals;
        g_lds.warp_red[warp_id][1] = hits;
        g_lds.warp_red[warp_id][2] = sm64_mix(rng ^ slot->aux_a ^ slot->u.t3.pop[0].w0);
        g_lds.warp_red[warp_id][3] = sm64_mix(max_sc ^ slot->aux_b ^ warp_gid ^ (uint64_t)slot->u.t3.best_exact_s);
        g_lds.warp_red[warp_id][4] = max_sc;
        g_lds.warp_red[warp_id][5] = (uint64_t)emitted_here;
        g_lds.warp_red[warp_id][6] = 0ULL;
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
// Kernel 1: r2_init_state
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

    const R3NativeConstBuf* cb = reinterpret_cast<const R3NativeConstBuf*>(const_buf);
    R3NativeWarpSlot* arena = reinterpret_cast<R3NativeWarpSlot*>(state_arena);
    R3NativeWarpSlot* slot = &arena[warp_gid];

    uint32_t kind = wgid_to_kind(wgid);
    if (kind == R3_KIND_EQ_THEORY) {
        init_track1_warp(slot, cb, cfg->seed_u64, warp_gid, lane);
    } else if (kind == R3_KIND_BOOL6_PARETO) {
        if (wgid_is_bool7(wgid)) {
            init_track2_b7_warp(slot, cb, cfg->seed_u64, warp_gid, warp_id, lane);
        } else {
            init_track2_warp(slot, cb, cfg->seed_u64, warp_gid, warp_id, lane);
        }
    } else {
        init_track3_warp_clean(slot, cb, cfg->seed_u64, warp_gid, warp_id, lane);
    }

    if (lane == 0u) {
        __atomic_fetch_add(&stats->evals_completed, 1ULL, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_lo, slot->rng_state, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_hi, sm64_mix(slot->init_magic_kind ^ warp_gid), __ATOMIC_RELAXED);
    }
}

// ============================================================================
// Kernel 2: r2_step_batch
// ============================================================================

KERNEL void r2_step_batch(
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

    const R3NativeConstBuf* cb = reinterpret_cast<const R3NativeConstBuf*>(const_buf);
    R3NativeWarpSlot* arena = reinterpret_cast<R3NativeWarpSlot*>(state_arena);
    R3NativeWarpSlot* slot = &arena[warp_gid];

    uint32_t kind = wgid_to_kind(wgid);
    if (kind == R3_KIND_EQ_THEORY) {
        step_track1_warp(slot, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
    } else if (kind == R3_KIND_BOOL6_PARETO) {
        if (wgid_is_bool7(wgid)) {
            step_track2_b7_warp(slot, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
        } else {
            step_track2_warp(slot, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
        }
    } else {
        step_track3_warp(slot, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
    }

    reduce_warps_to_stats(lid, n_warps, stats);
}
