// ============================================================================
// Round-5 Slot-2 Pure-Silicon Native Discovery Engine
// (`hunts_r5/etp_native/r5_etp_native.hip`, `hunt_id = 3`, Slot 2)
//
// ROUND-5 MISSION:
//   * Track 1 (`kind_id = 1`, wgid mod 20 in 0..11, 60% of WGs):
//       Equational Theories Project (ETP) Sharp `n = 8..16` Magma Hunter +
//       Deep Universal Magma Theorem Engine.
//       - 256-law ETP magma corpus + ALL 29 binary tree shapes (ops 0..4 any
//         depth + ops 5 depth <= 3).
//       - Phase 0 Wave32 screening gate: ALL 16 order-2 magmas +
//         `order3_bank[128]` + `order4_bank[128]` + `order5_bank[64]` +
//         `order6_bank[64]` + `order7_bank[64]` runs FIRST so pairs splitting
//         at `n <= 7` exit immediately and compute focuses on `n = 8..16`!
//       - Phase 1: 24-model persistent `n = 8..16` Cayley-table archive (16 x 16
//         4-bit nibbles = 16 uint64_t words = 128 B).
//       - Phase 2: 32-lane hybrid witness generator:
//           * Lanes  0.. 7: Exact 4-basis-point affine mod-n quasigroups (n=8..16)
//           * Lanes  8.. 9: Exact 4-basis-point GF(8) affine quasigroups (n=8)
//           * Lane      10: GF(8) Frobenius-twisted quasigroups (n=8)
//           * Lanes 11..12: Exact 4-basis-point GF(9) affine quasigroups (n=9)
//           * Lane      13: GF(9) Frobenius-twisted quasigroups (n=9)
//           * Lanes 14..15: Exact 4-basis-point GF(16) affine quasigroups (n=16)
//           * Lane      16: GF(16) Frobenius-twisted quasigroups (n=16)
//           * Lanes 17..19: Dihedral D_m isotopes, central-groupoid / 2-block
//                           cyclic / quadratic mod-n magmas (n=8..16)
//           * Lanes 20..31: General stochastic tabu/SA Cayley-table lanes (n=8..12)
//                           with fast-64 sample objective + exact n^3 verification!
//   * Track 2 (`kind_id = 2`, wgid mod 20 in 12..16, 25% of WGs):
//       Open `bool7` (128-bit truth table, `s <= 18` gates!) Multiplicative
//       Complexity Frontier, seeded from 16 verified Campaign 4B Pareto winners
//       (with per-warp S_7 variable permutations) + fresh low-MC restarts,
//       linear-wrap & linearize mutations, 2-pass LDS + w15/w16 evaluator, and
//       3 Wave32 128-point integer FWHT/AC probes per iteration!
//   * Track 3 (`kind_id = 3`, wgid mod 20 in 17..19, 15% of WGs):
//       4 Ultra-Hard Cryptographic / ISA BV Targets (`0: popcount8` W=32/in=8,
//       `1: bitrev8` W=8/in=8, `2: sbox4_present_bit1` W=8/in=4,
//       `3: aes_xtime8` W=8/in=8), `s <= 14` 14-bit ops, 7 input wires
//       `{x, 0, 1, 0x55, 0x33, 0x0F, 0x01010101}`, 5-bit shifts (1..31).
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

static constexpr uint64_t R5_ETP_CONST_MAGIC       = 0x52354554504E4101ULL;
static constexpr uint32_t R5_ETP_CONST_VERSION     = 5u;
static constexpr uint64_t R5_ETP_CONST_TOTAL_BYTES = 16384ULL;
static constexpr uint32_t R5_N_TREE_SHAPES         = 29u;
static constexpr uint32_t R5_N_ETP_LAW_POOL        = 256u;
static constexpr uint32_t R5_N_ORDER3_BANK         = 128u;
static constexpr uint32_t R5_N_ORDER4_BANK         = 128u;
static constexpr uint32_t R5_N_ORDER5_BANK         = 64u;
static constexpr uint32_t R5_N_ORDER6_BANK         = 64u;
static constexpr uint32_t R5_N_ORDER7_BANK         = 64u;
static constexpr uint32_t R5_N_BOOL7_SEEDS         = 16u;
static constexpr uint32_t R5_N_BV_TARGETS          = 4u;
static constexpr uint32_t R5_MAX_BOOL7_GATES       = 18u;
static constexpr uint32_t R5_MAX_BV_INSTS          = 14u;
static constexpr uint32_t R5_BV_N_INPUT_WIRES      = 7u;

static constexpr uint32_t R5_HUNT_ID_ETP           = 3u;
static constexpr uint32_t R5_KIND_EQ_THEORY        = 1u;
static constexpr uint32_t R5_KIND_BOOL7_PARETO     = 2u;
static constexpr uint32_t R5_KIND_BV_SUPEROPT      = 3u;

static constexpr uint64_t R5_ARENA_INIT_MAGIC_HI   = 0x5235455400000000ULL;
static constexpr uint32_t MAX_WARPS_PER_BLK        = 8u;
static constexpr uint32_t MAX_EMIT_PER_BATCH       = 14u;

static constexpr uint64_t ERR_BAD_MAGIC            = 1ULL;
static constexpr uint64_t ERR_BAD_HUNT_ID          = 2ULL;
static constexpr uint64_t ERR_BAD_ARENA            = 3ULL;
static constexpr uint64_t ERR_BAD_CONST            = 4ULL;
static constexpr uint64_t ERR_BAD_BLOCK            = 5ULL;

// ----------------------------------------------------------------------------
// Constant Buffer Layout (`16,384 B` exact, matches build_const_r5_etp.py v5)
// ----------------------------------------------------------------------------

struct R5EtpConstHeader {
    uint64_t magic;
    uint32_t version;
    uint32_t n_tree_shapes;
    uint32_t n_bv_vecs;
    uint32_t n_var_subs;
    uint64_t total_bytes;
    uint64_t reserved[4];
};

struct R5EtpConstBuf {
    R5EtpConstHeader hdr;                       //     0..   63 (  64 B)
    uint32_t tree_shapes[32];                   //    64..  191 ( 128 B)
    uint32_t mirror_idx[32];                    //   192..  319 ( 128 B)
    uint32_t shape_off[8];                      //   320..  351 (  32 B)
    uint32_t shape_cnt[8];                      //   352..  383 (  32 B)
    uint64_t anf_deg_mask[8];                   //   384..  447 (  64 B)
    uint64_t bool6_var_tt[8];                   //   448..  511 (  64 B)
    uint64_t bv_vecs[64][3];                    //   512.. 2047 (1536 B)
    uint8_t  var_sub_27[32][4];                 //  2048.. 2175 ( 128 B)
    uint32_t order3_bank[R5_N_ORDER3_BANK];     //  2176.. 2687 ( 512 B)
    uint32_t order4_bank[R5_N_ORDER4_BANK];     //  2688.. 3199 ( 512 B)
    uint32_t order5_bank[R5_N_ORDER5_BANK][8];  //  3200.. 5247 (2048 B)
    uint32_t order6_bank[R5_N_ORDER6_BANK][8];  //  5248.. 7295 (2048 B)
    uint32_t order7_bank[R5_N_ORDER7_BANK][8];  //  7296.. 9343 (2048 B)
    uint64_t etp_law_pool[R5_N_ETP_LAW_POOL];   //  9344..11391 (2048 B)
    uint64_t bool7_seed_gates[R5_N_BOOL7_SEEDS][5]; // 11392..12031 (640 B)
    uint32_t bool7_seed_len[R5_N_BOOL7_SEEDS];  // 12032..12095 (  64 B)
    uint64_t bv_target_out[R5_N_BV_TARGETS][64];// 12096..14143 (2048 B)
    uint64_t bv_target_meta[R5_N_BV_TARGETS][4];// 14144..14271 ( 128 B)
    uint8_t  gf8_mul[8][8];                     // 14272..14335 (  64 B)
    uint8_t  gf9_add[16][16];                   // 14336..14591 ( 256 B)
    uint8_t  gf9_mul[16][16];                   // 14592..14847 ( 256 B)
    uint8_t  gf16_mul[16][16];                  // 14848..15103 ( 256 B)
    uint64_t reserved_pad[160];                 // 15104..16383 (1280 B)
};

static_assert(sizeof(R5EtpConstHeader) == 64u, "R5EtpConstHeader must be 64 B");
static_assert(sizeof(R5EtpConstBuf) == R5_ETP_CONST_TOTAL_BYTES, "R5EtpConstBuf must be 16384 B");

// ----------------------------------------------------------------------------
// Persistent 4,096-Byte Per-Warp Arena Slot (Zero Cross-Warp Races!)
// ----------------------------------------------------------------------------

struct R5Track1State {
    uint64_t archive_tbl[24][16];         // 3072 B: 24 adversarial n=8..16 Cayley tables
    uint8_t  archive_order[32];           //   32 B: order n in 8..16 for slots 0..23
    uint32_t archive_cur[16];             //   64 B: per-order round-robin cursors [n - 8]
    uint64_t eq_pool[32];                 //  256 B: persistent pool of non-degenerate laws
    uint64_t pad1[12];                    //   96 B
};

struct R5Track2B7State {
    uint16_t pareto_s[2][5][17];          //  340 B: best (s, mc, ac) per (bal, deg-3, NL-40)
    uint16_t pareto_mc[2][5][17];         //  340 B: best (mc, s, ac) per (bal, deg-3, NL-40)
    uint16_t pad_p[4];                    //    8 B
    uint64_t pop_gates[40][5];            // 1600 B: 40-circuit population (s <= 18 gates)
    uint64_t pop_meta[40];                //  320 B: packed (ng, nl, deg, mc, bal, wt)
    uint64_t pop_tt[40][2];               //  640 B: cached 128-bit truth tables (lo, hi)
    uint64_t pad_b7[34];                  //  272 B
};

struct R5BvPopEntry {
    uint64_t w0;                          // insts 0..3 (0..55) | len (56..63)
    uint64_t w1;                          // insts 4..7 (0..55) | tgt_id (56..63)
    uint64_t w2;                          // insts 8..11 (0..55) | carry(56) | vm(57..58)
    uint64_t w3;                          // insts 12..13 (0..27) | fit_key(32..63)
};

struct R5Track3State {
    R5BvPopEntry pop[96];                 // 3072 B: [0..47]=elite, [48..95]=diverse
    uint32_t     best_exact_s;            //    4 B
    uint32_t     best_err_bits;           //    4 B
    uint32_t     tgt_id;                  //    4 B: assigned target in 0..3
    uint32_t     pad_u32;                 //    4 B
    uint64_t     best_w[4];               //   32 B
    uint64_t     pad3[50];                //  400 B
};

struct alignas(64) R5EtpWarpSlot {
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
        R5Track1State   t1;
        R5Track2B7State t2b7;
        R5Track3State   t3;
        uint64_t        raw[440];
    } u;                                  // 3520 B
};

static_assert(sizeof(R5Track1State) == 3520u, "R5Track1State must be 3520 B");
static_assert(sizeof(R5Track2B7State) == 3520u, "R5Track2B7State must be 3520 B");
static_assert(sizeof(R5Track3State) == 3520u, "R5Track3State must be 3520 B");
static_assert(sizeof(R5EtpWarpSlot) == 4096u, "R5EtpWarpSlot must be 4096 B");

// ----------------------------------------------------------------------------
// Shared LDS Union (`31,168 B <= 32,768 B`, ZERO Register Spills, VGPR <= 96!)
// ----------------------------------------------------------------------------

struct R5LdsEq {
    uint64_t cand_tbl[MAX_WARPS_PER_BLK][12][12]; //  9,216 B (lanes 20..31, n=8..12)
    uint64_t win_tbl[MAX_WARPS_PER_BLK][16];      //  1,024 B (winning n=8..16 table)
};

struct R5LdsBool {
    uint64_t wires[MAX_WARPS_PER_BLK][32][15];    // 30,720 B (wires 0..14; w15,w16 in regs!)
};

struct R5LdsBv {
    uint64_t wires[MAX_WARPS_PER_BLK][32][14];    // 28,672 B (14 op wires per lane)
};

struct R5BlockLds {
    union {
        R5LdsEq   eq;
        R5LdsBool bl;
        R5LdsBv   bv;
    } u;
    uint64_t warp_red[MAX_WARPS_PER_BLK][7];      //    448 B
};

static_assert(sizeof(R5BlockLds) == 31168u, "R5BlockLds must be 31168 B");
static_assert(sizeof(R5BlockLds) <= 32768u, "R5BlockLds must fit in 32 KiB");

static SHARED R5BlockLds g_lds;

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

// Fast zero-division modulo for x < 4096, 2 <= m <= 16
DEV uint32_t mod_u32_tiny(uint32_t x, uint32_t m) {
    uint32_t r = x & 0xFFFu;
    #pragma clang loop unroll(disable)
    for (int32_t b = 10; b >= 0; b--) {
        uint32_t sub = m << (uint32_t)b;
        if (sub <= 0xFFFu && r >= sub) {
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

// 60% Track 1 (0..11), 25% Track 2 bool7 (12..16), 15% Track 3 bv (17..19)
DEV uint32_t wgid_to_kind(uint32_t wgid) {
    uint32_t m20 = mod_u32_small(wgid, 20u);
    if (m20 < 12u) return R5_KIND_EQ_THEORY;
    if (m20 < 17u) return R5_KIND_BOOL7_PARETO;
    return R5_KIND_BV_SUPEROPT;
}

DEV bool check_and_mark_seen(R5EtpWarpSlot* slot, uint64_t sig) {
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 64u; i++) {
        if (slot->seen_sigs[i] == sig) return false;
    }
    uint32_t idx = (uint32_t)(slot->seen_cursor & 63ULL);
    slot->seen_sigs[idx] = sig;
    slot->seen_cursor += 1ULL;
    return true;
}

// Starvation-proof per-batch dedicated bucket quotas (sum = 2+2+5+3+2 = 14 == MAX_EMIT_PER_BATCH):
//   bucket 0: eq_1b routine (n == 8, both laws <= 4 ops)     -> max 2 / batch
//   bucket 1: eq_1a surviving conjecture                     -> max 2 / batch
//   bucket 2: eq_1b elite (n >= 9 OR >= 5-op beyond-4op)     -> max 5 / batch
//   bucket 3: bool7 open frontier (kind_id = 2)              -> max 3 / batch
//   bucket 4: bv14 exact 64/64 target champion (kind_id = 3) -> max 2 / batch
// Stored atomically in low 32 bits of arena[0].u.raw[439] (offset 4088, zeroed in r2_init_state):
//   bits  0.. 2: count[0]   bits  3.. 5: count[1]   bits  6.. 8: count[2]
//   bits  9..11: count[3]   bits 12..14: count[4]
//   bits 15..31: seq_tag = ((batch_seq & 0xFFFFu) + 1u) << 15 (17-bit, always nonzero!)
DEV uint32_t claim_bucket_slot(
    uint32_t* quota_word,
    uint64_t* counter_ptr,
    const R2DispatchConfig* cfg,
    uint32_t bucket
) {
    uint32_t max_out = cfg->max_out_records;
    if (max_out == 0u) return max_out;
    uint32_t bcap = (0x23522u >> (bucket << 2)) & 0xFu;
    uint32_t seq_tag = (((uint32_t)(cfg->batch_seq & 0xFFFFULL)) + 1u) << 15;
    uint32_t shift = bucket + bucket + bucket;
    uint32_t inc = 1u << shift;

    uint32_t qcur = __atomic_load_n(quota_word, __ATOMIC_RELAXED);
    for (;;) {
        uint32_t base = ((qcur & 0xFFFF8000u) == seq_tag) ? qcur : seq_tag;
        if (((base >> shift) & 7u) >= bcap) return max_out;
        uint32_t desired = base + inc;
        if (__atomic_compare_exchange_n(quota_word, &qcur, desired, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
            break;
        }
    }

    uint32_t cap = (max_out < MAX_EMIT_PER_BATCH) ? max_out : MAX_EMIT_PER_BATCH;
    uint64_t cur = __atomic_load_n(counter_ptr, __ATOMIC_RELAXED);
    while (cur < (uint64_t)cap) {
        uint64_t desired = cur + 1ULL;
        if (__atomic_compare_exchange_n(counter_ptr, &cur, desired, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
            return (uint32_t)cur;
        }
    }
    return max_out;
}

DEV uint64_t validate_cfg_and_const(const uint8_t* const_buf, const R2DispatchConfig* cfg) {
    if (cfg == nullptr || cfg->abi_magic != R2_ABI_MAGIC) return ERR_BAD_MAGIC;
    if (cfg->hunt_id != R5_HUNT_ID_ETP) return ERR_BAD_HUNT_ID;
    if (cfg->block_threads < 32u || cfg->block_threads > 256u || (cfg->block_threads & 31u) != 0u) return ERR_BAD_BLOCK;
    uint64_t total_warps = (uint64_t)cfg->grid_blocks * (uint64_t)(cfg->block_threads >> 5);
    if (total_warps == 0ULL || cfg->arena_bytes < total_warps * 4096ULL) return ERR_BAD_ARENA;
    if (const_buf == nullptr || cfg->const_bytes != R5_ETP_CONST_TOTAL_BYTES) return ERR_BAD_CONST;
    const R5EtpConstHeader* h = reinterpret_cast<const R5EtpConstHeader*>(const_buf);
    uint64_t exp_res2 = (uint64_t)R5_N_ORDER3_BANK
                      | ((uint64_t)R5_N_ORDER4_BANK << 16)
                      | ((uint64_t)R5_N_ORDER5_BANK << 32)
                      | ((uint64_t)R5_N_ORDER6_BANK << 48);
    uint64_t exp_res3 = (uint64_t)R5_N_ORDER7_BANK | ((uint64_t)R5_N_BOOL7_SEEDS << 16);
    if (h->magic != R5_ETP_CONST_MAGIC || h->version != R5_ETP_CONST_VERSION || h->total_bytes != R5_ETP_CONST_TOTAL_BYTES
        || h->n_tree_shapes != R5_N_TREE_SHAPES
        || h->reserved[0] != (uint64_t)R5_N_ETP_LAW_POOL || h->reserved[1] != (uint64_t)R5_N_BV_TARGETS
        || h->reserved[2] != exp_res2 || h->reserved[3] != exp_res3) {
        return ERR_BAD_CONST;
    }
    return 0ULL;
}

// ============================================================================
// SUB-TRACK 1 (`kind_id = 1`): ETP Sharp `n = 8..16` Magma Hunter
// ============================================================================

DEV uint32_t archive_default_order(uint32_t idx) {
    if (idx < 4u)  return 8u;
    if (idx < 8u)  return 9u;
    if (idx < 11u) return 10u;
    if (idx < 14u) return 11u;
    if (idx < 17u) return 12u;
    if (idx < 19u) return 13u;
    if (idx < 21u) return 14u;
    if (idx < 22u) return 15u;
    return 16u;
}

DEV void order_archive_range(uint32_t n, uint32_t& base, uint32_t& cnt) {
    if (n == 8u)       { base = 0u;  cnt = 4u; }
    else if (n == 9u)  { base = 4u;  cnt = 4u; }
    else if (n == 10u) { base = 8u;  cnt = 3u; }
    else if (n == 11u) { base = 11u; cnt = 3u; }
    else if (n == 12u) { base = 14u; cnt = 3u; }
    else if (n == 13u) { base = 17u; cnt = 2u; }
    else if (n == 14u) { base = 19u; cnt = 2u; }
    else if (n == 15u) { base = 21u; cnt = 1u; }
    else               { base = 22u; cnt = 2u; }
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
    uint32_t a1 = lhs, b1 = rhs;
    var_norm_pair(a1, b1);
    uint64_t e1 = (uint64_t)a1 | ((uint64_t)b1 << 32);

    uint32_t a2 = rhs, b2 = lhs;
    var_norm_pair(a2, b2);
    uint64_t e2 = (uint64_t)a2 | ((uint64_t)b2 << 32);
    return (e1 <= e2) ? e1 : e2;
}

DEV uint32_t mirror_term(uint32_t term, const R5EtpConstBuf* cb) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t skel = term & 0x1FC00000u;
    uint32_t leaf_pack = 0u;
    uint32_t n_leaves = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok == 3u) {
            skel |= (3u << (i << 1));
        } else {
            leaf_pack |= (tok << (n_leaves << 1));
            n_leaves += 1u;
        }
    }
    uint32_t s_idx = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < R5_N_TREE_SHAPES; k++) {
        if ((cb->tree_shapes[k] & 0x1FFFFFFFu) == skel) {
            s_idx = k;
            break;
        }
    }
    uint32_t ms = cb->tree_shapes[cb->mirror_idx[s_idx]];
    uint32_t out = ms & 0x1FC00000u;
    uint32_t vm = 0u;
    uint32_t rev_i = n_leaves;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (ms >> (i << 1)) & 3u;
        if (tok == 3u) {
            out |= (3u << (i << 1));
        } else {
            rev_i -= 1u;
            uint32_t lv = (leaf_pack >> (rev_i << 1)) & 3u;
            out |= (lv << (i << 1));
            vm |= (1u << lv);
        }
    }
    return out | (vm << 29);
}

DEV uint64_t mirror_eq(uint64_t eq, const R5EtpConstBuf* cb) {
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
    return out | (vm << 29);
}

DEV bool is_var_specialization(uint64_t eq1, uint64_t eq2, const R5EtpConstBuf* cb) {
    uint32_t l1 = (uint32_t)(eq1 & 0xFFFFFFFFULL);
    uint32_t r1 = (uint32_t)(eq1 >> 32);
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 27u; i++) {
        uint32_t s0 = cb->var_sub_27[i][0];
        uint32_t s1 = cb->var_sub_27[i][1];
        uint32_t s2 = cb->var_sub_27[i][2];
        uint32_t sl = subst_term_vars(l1, s0, s1, s2);
        uint32_t sr = subst_term_vars(r1, s0, s1, s2);
        if (canon_eq(sl, sr) == eq2) return true;
    }
    return false;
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

DEV uint32_t gen_term_by_ops(uint64_t& rng, const R5EtpConstBuf* cb, uint32_t ops, uint32_t n_vars) {
    uint32_t off = cb->shape_off[ops];
    uint32_t cnt = cb->shape_cnt[ops];
    uint32_t idx = off + mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), cnt);
    uint32_t sh = cb->tree_shapes[idx];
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
            uint32_t v = mod_u32_small((uint32_t)(rv & 15ULL), n_vars);
            rv >>= 4;
            out |= (v << (i << 1));
            vm |= (1u << v);
        }
    }
    return out | (vm << 29);
}

DEV uint64_t gen_random_eq(uint64_t& rng, const R5EtpConstBuf* cb) {
    uint64_t r = sm64_next(rng);
    // Focus heavily on ETP 4-op and 5-op single-var / 2-var laws (0+4, 1+3, 2+2, 0+5, 1+4, 2+3)
    uint32_t sel = (uint32_t)(r & 15ULL);
    uint32_t ol = 0u, orr = 4u;
    if (sel < 4u)      { ol = 0u; orr = 4u; }
    else if (sel < 7u) { ol = 1u; orr = 3u; }
    else if (sel < 9u) { ol = 2u; orr = 2u; }
    else if (sel < 11u){ ol = 0u; orr = 3u; }
    else if (sel < 13u){ ol = 0u; orr = 5u; }
    else if (sel < 14u){ ol = 1u; orr = 4u; }
    else if (sel < 15u){ ol = 2u; orr = 3u; }
    else               { ol = 1u; orr = 2u; }
    uint32_t nv = (((r >> 8) & 3ULL) == 0ULL) ? 3u : 2u;
    uint32_t lhs = gen_term_by_ops(rng, cb, ol, nv);
    uint32_t rhs = gen_term_by_ops(rng, cb, orr, nv);
    return canon_eq(lhs, rhs);
}

// --- Phase 0 Ultra-Fast On-Device Screening: Order 2, 3, 4, 5, 6, 7 ---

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

DEV bool magma2_sat_eq(uint32_t m4, uint64_t eq) {
    uint32_t lhs = (uint32_t)(eq & 0xFFFFFFFFULL);
    uint32_t rhs = (uint32_t)(eq >> 32);
    uint32_t nv = eq_num_vars(eq);
    uint32_t ny = (nv >= 2u) ? 2u : 1u;
    uint32_t nz = (nv >= 3u) ? 2u : 1u;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < 2u; x++) {
        #pragma clang loop unroll(disable)
        for (uint32_t y = 0u; y < ny; y++) {
            #pragma clang loop unroll(disable)
            for (uint32_t z = 0u; z < nz; z++) {
                if (eval_term_m2(lhs, m4, x, y, z) != eval_term_m2(rhs, m4, x, y, z)) return false;
            }
        }
    }
    return true;
}

DEV bool sep_exists_order2_wave(uint64_t l1, uint64_t l2, uint32_t lane) {
    uint32_t my_sep = 0u;
    if (lane < 16u) {
        if (magma2_sat_eq(lane, l1) && !magma2_sat_eq(lane, l2)) my_sep = 1u;
    }
    return w32_sum_u32(my_sep, lane) != 0u;
}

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
                if (eval_term_m3(lhs, m18, x, y, z) != eval_term_m3(rhs, m18, x, y, z)) return false;
            }
        }
    }
    return true;
}

DEV bool sep_exists_order3_fast(uint64_t l1, uint64_t l2, const R5EtpConstBuf* cb, uint32_t lane) {
    uint32_t my_sep = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t s = 0u; s < 4u; s++) {
        uint32_t m18 = cb->order3_bank[lane + s * 32u];
        if (magma3_sat_eq(m18, l1) && !magma3_sat_eq(m18, l2)) { my_sep = 1u; break; }
    }
    return w32_sum_u32(my_sep, lane) != 0u;
}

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
                if (eval_term_m4(lhs, m32, x, y, z) != eval_term_m4(rhs, m32, x, y, z)) return false;
            }
        }
    }
    return true;
}

DEV bool sep_exists_order4_fast(uint64_t l1, uint64_t l2, const R5EtpConstBuf* cb, uint32_t lane) {
    uint32_t my_sep = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t s = 0u; s < 4u; s++) {
        uint32_t m32 = cb->order4_bank[lane + s * 32u];
        if (magma4_sat_eq(m32, l1) && !magma4_sat_eq(m32, l2)) { my_sep = 1u; break; }
    }
    return w32_sum_u32(my_sep, lane) != 0u;
}

DEV uint32_t eval_term_tbl8(uint32_t term, const uint32_t* tbl, uint32_t x, uint32_t y, uint32_t z) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t stk = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok < 3u) {
            uint32_t v = (tok == 0u) ? x : ((tok == 1u) ? y : z);
            stk = (stk << 4) | v;
        } else {
            uint32_t b = stk & 15u;
            uint32_t a = (stk >> 4) & 15u;
            uint32_t c = (tbl[a] >> (b << 2)) & 15u;
            stk = ((stk >> 4) & ~15u) | c;
        }
    }
    return stk & 15u;
}

DEV bool magma8_sat_eq(const uint32_t* tbl, uint32_t n, uint64_t eq) {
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
                if (eval_term_tbl8(lhs, tbl, x, y, z) != eval_term_tbl8(rhs, tbl, x, y, z)) return false;
            }
        }
    }
    return true;
}

DEV bool sep_exists_bank567_fast(uint64_t l1, uint64_t l2, const uint32_t (*bank)[8], uint32_t n, uint32_t lane) {
    uint32_t my_sep = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t s = 0u; s < 2u; s++) {
        const uint32_t* tbl = bank[lane + s * 32u];
        if (magma8_sat_eq(tbl, n, l1) && !magma8_sat_eq(tbl, n, l2)) { my_sep = 1u; break; }
    }
    return w32_sum_u32(my_sep, lane) != 0u;
}

// --- General `n <= 16` Cayley-Table Evaluator (16 uint64_t rows, 4-bit nibbles) ---

DEV uint32_t eval_term_tbl16(uint32_t term, const uint64_t* tbl, uint32_t x, uint32_t y, uint32_t z) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t stk = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok < 3u) {
            uint32_t v = (tok == 0u) ? x : ((tok == 1u) ? y : z);
            stk = (stk << 4) | (v & 15u);
        } else {
            uint32_t b = stk & 15u;
            uint32_t a = (stk >> 4) & 15u;
            uint32_t c = (uint32_t)((tbl[a] >> (b << 2)) & 15ULL);
            stk = ((stk >> 4) & ~15u) | c;
        }
    }
    return stk & 15u;
}

DEV bool is_nondeg_tbl16(const uint64_t* tbl, uint32_t n) {
    uint32_t c0 = (uint32_t)(tbl[0] & 15ULL);
    uint32_t all_c = 1u, all_l = 1u, all_r = 1u;
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < n; a++) {
        uint64_t row = tbl[a];
        #pragma clang loop unroll(disable)
        for (uint32_t b = 0u; b < n; b++) {
            uint32_t v = (uint32_t)((row >> (b << 2)) & 15ULL);
            if (v != c0) all_c = 0u;
            if (v != a)  all_l = 0u;
            if (v != b)  all_r = 0u;
        }
    }
    return (all_c == 0u) && (all_l == 0u) && (all_r == 0u);
}

DEV bool magma_sat_eq16(const uint64_t* tbl, uint32_t n, uint64_t eq, uint32_t& fx, uint32_t& fy, uint32_t& fz) {
    uint32_t nv = eq_num_vars(eq);
    uint32_t ny = (nv >= 2u) ? n : 1u;
    uint32_t nz = (nv >= 3u) ? n : 1u;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < n; x++) {
        #pragma clang loop unroll(disable)
        for (uint32_t y = 0u; y < ny; y++) {
            #pragma clang loop unroll(disable)
            for (uint32_t z = 0u; z < nz; z++) {
                uint32_t v0 = 0u, v1 = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t side = 0u; side < 2u; side++) {
                    uint32_t term = (side == 0u) ? (uint32_t)(eq & 0xFFFFFFFFULL) : (uint32_t)(eq >> 32);
                    uint32_t val = eval_term_tbl16(term, tbl, x, y, z);
                    if (side == 0u) v0 = val; else v1 = val;
                }
                if (v0 != v1) {
                    fx = x; fy = y; fz = z;
                    return false;
                }
            }
        }
    }
    fx = 0u; fy = 0u; fz = 0u;
    return true;
}

// Fast 64-triple sample violation count for n = 8..12 tabu/SA inner loop
DEV uint32_t count_eq_viol_fast64(const uint64_t* tbl, uint32_t n, uint64_t eq, uint32_t cap, uint32_t s_off) {
    uint32_t lhs = (uint32_t)(eq & 0xFFFFFFFFULL);
    uint32_t rhs = (uint32_t)(eq >> 32);
    uint32_t nv = eq_num_vars(eq);
    uint32_t err = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 64u; k++) {
        uint32_t t = k + s_off;
        uint32_t x = mod_u32_tiny(t * 7u + 1u, n);
        uint32_t y = (nv >= 2u) ? mod_u32_tiny(t * 11u + (k >> 3) * 5u, n) : 0u;
        uint32_t z = (nv >= 3u) ? mod_u32_tiny(t * 13u + (k >> 2) * 3u, n) : 0u;
        if (eval_term_tbl16(lhs, tbl, x, y, z) != eval_term_tbl16(rhs, tbl, x, y, z)) {
            err += 1u;
            if (err >= cap) return err;
        }
    }
    return err;
}

// --- Structured `n = 8..16` Algebraic Magma Families (Lanes 0..19) ---

DEV uint32_t gf9_frob(uint32_t x) {
    uint32_t a1 = (x >= 6u) ? 2u : ((x >= 3u) ? 1u : 0u);
    uint32_t a0 = x - a1 * 3u;
    uint32_t na1 = (a1 == 0u) ? 0u : (3u - a1);
    return na1 * 3u + a0;
}

DEV uint32_t affine_magma_op(
    uint32_t fam, uint32_t n, uint32_t p0, uint32_t p1, uint32_t p2,
    uint32_t a, uint32_t b, const R5EtpConstBuf* cb
) {
    if (fam == 1u) return mod_u32_tiny(p0 * a + p1 * b + p2, n);
    if (fam == 2u) return (uint32_t)(cb->gf8_mul[p0 & 7u][a & 7u] ^ cb->gf8_mul[p1 & 7u][b & 7u] ^ (p2 & 7u));
    if (fam == 3u) {
        uint32_t ta = cb->gf9_mul[p0][a];
        uint32_t tb = cb->gf9_mul[p1][b];
        return (uint32_t)cb->gf9_add[cb->gf9_add[ta][tb]][p2];
    }
    return (uint32_t)(cb->gf16_mul[p0 & 15u][a & 15u] ^ cb->gf16_mul[p1 & 15u][b & 15u] ^ (p2 & 15u));
}

DEV uint32_t nonaffine_magma_op(
    uint32_t fam, uint32_t n, uint32_t ppack,
    uint32_t a, uint32_t b, const R5EtpConstBuf* cb
) {
    uint32_t p0 = ppack & 0xFFu;
    uint32_t p1 = (ppack >> 8) & 0xFFu;
    uint32_t p2 = (ppack >> 16) & 0xFFu;
    uint32_t p3 = (ppack >> 24) & 0xFFu;
    if (fam <= 5u) {
        uint32_t afam = fam;
        if (fam == 5u) {
            afam = (n == 8u) ? 2u : ((n == 9u) ? 3u : 4u);
            if ((p3 & 1u) != 0u) {
                a = (n == 8u) ? (uint32_t)cb->gf8_mul[a & 7u][a & 7u]
                  : ((n == 9u) ? gf9_frob(a) : (uint32_t)cb->gf16_mul[a & 15u][a & 15u]);
            }
            if ((p3 & 2u) != 0u) {
                b = (n == 8u) ? (uint32_t)cb->gf8_mul[b & 7u][b & 7u]
                  : ((n == 9u) ? gf9_frob(b) : (uint32_t)cb->gf16_mul[b & 15u][b & 15u]);
            }
        }
        return affine_magma_op(afam, n, p0, p1, p2, a, b, cb);
    }
    if (fam == 6u) {
        uint32_t m = n >> 1;
        uint32_t ar = (a >= m) ? (a - m) : a;
        uint32_t as = (a >= m) ? 1u : 0u;
        uint32_t br = (b >= m) ? (b - m) : b;
        uint32_t bs = (b >= m) ? 1u : 0u;
        uint32_t xr = mod_u32_tiny(p0 * ar + p1, m);
        uint32_t xs = as ^ (p3 & 1u);
        uint32_t yr = mod_u32_tiny(p2 * br + ((p3 >> 4) & 7u), m);
        uint32_t ys = bs ^ ((p3 >> 1) & 1u);
        uint32_t os = xs ^ ys;
        uint32_t orr = (xs == 0u)
                     ? ((xr + yr >= m) ? (xr + yr - m) : (xr + yr))
                     : ((xr >= yr) ? (xr - yr) : (xr + m - yr));
        return orr + ((os != 0u) ? m : 0u);
    }
    if ((p3 & 1u) == 0u) {
        uint32_t d = 1u + ((p3 >> 1) & 7u);
        return mod_u32_tiny(p0 * a + p1 * b + p2 + d * a * b, n);
    }
    if (n == 9u) {
        uint32_t a1 = (a >= 6u) ? 2u : ((a >= 3u) ? 1u : 0u);
        uint32_t a0 = a - a1 * 3u;
        uint32_t b1 = (b >= 6u) ? 2u : ((b >= 3u) ? 1u : 0u);
        uint32_t c1 = mod_u32_tiny(a0 + p0, 3u);
        uint32_t c0 = mod_u32_tiny(b1 + p1, 3u);
        return c1 * 3u + c0;
    }
    if (n == 16u) {
        uint32_t c1 = ((a & 3u) + p0) & 3u;
        uint32_t c0 = (((b >> 2) & 3u) + p1) & 3u;
        return (c1 << 2) | c0;
    }
    return mod_u32_tiny(a + ((b & 1u) != 0u ? p0 : p1) + p2, n);
}

DEV uint32_t eval_term_affine(
    uint32_t term, uint32_t fam, uint32_t n, uint32_t p0, uint32_t p1, uint32_t p2,
    uint32_t x, uint32_t y, uint32_t z, const R5EtpConstBuf* cb
) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t stk = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok < 3u) {
            uint32_t v = (tok == 0u) ? x : ((tok == 1u) ? y : z);
            stk = (stk << 4) | (v & 15u);
        } else {
            uint32_t b = stk & 15u;
            uint32_t a = (stk >> 4) & 15u;
            uint32_t c = affine_magma_op(fam, n, p0, p1, p2, a, b, cb);
            stk = ((stk >> 4) & ~15u) | (c & 15u);
        }
    }
    return stk & 15u;
}

DEV uint32_t eval_term_nonaffine(
    uint32_t term, uint32_t fam, uint32_t n, uint32_t ppack,
    uint32_t x, uint32_t y, uint32_t z, const R5EtpConstBuf* cb
) {
    uint32_t length = (term >> 22) & 15u;
    uint32_t stk = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < length; i++) {
        uint32_t tok = (term >> (i << 1)) & 3u;
        if (tok < 3u) {
            uint32_t v = (tok == 0u) ? x : ((tok == 1u) ? y : z);
            stk = (stk << 4) | (v & 15u);
        } else {
            uint32_t b = stk & 15u;
            uint32_t a = (stk >> 4) & 15u;
            uint32_t c = nonaffine_magma_op(fam, n, ppack, a, b, cb);
            stk = ((stk >> 4) & ~15u) | (c & 15u);
        }
    }
    return stk & 15u;
}

// Single-call side loop collapses 4x inline expansion into 1x (tiny VGPR/SGPR footprint!)
DEV bool eq_holds_at_affine(
    uint64_t eq, uint32_t fam, uint32_t n, uint32_t ppack,
    uint32_t x, uint32_t y, uint32_t z, const R5EtpConstBuf* cb
) {
    uint32_t p0 = ppack & 0xFFu, p1 = (ppack >> 8) & 0xFFu, p2 = (ppack >> 16) & 0xFFu;
    uint32_t v0 = 0u, v1 = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t side = 0u; side < 2u; side++) {
        uint32_t term = (side == 0u) ? (uint32_t)(eq & 0xFFFFFFFFULL) : (uint32_t)(eq >> 32);
        uint32_t val = eval_term_affine(term, fam, n, p0, p1, p2, x, y, z, cb);
        if (side == 0u) v0 = val; else v1 = val;
    }
    return v0 == v1;
}

// Exact 4-Basis-Point Affine Separation Check for fam in {1, 2, 3, 4}
DEV bool affine4_sep_exact(
    uint32_t fam, uint32_t n, uint32_t ppack,
    uint64_t l1, uint64_t l2, const R5EtpConstBuf* cb
) {
    bool l2_fail = false;
    #pragma clang loop unroll(disable)
    for (uint32_t ph = 0u; ph < 2u; ph++) {
        uint64_t eq = (ph == 0u) ? l1 : l2;
        uint32_t pts = eq_num_vars(eq) + 1u;
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < pts; k++) {
            uint32_t x = (k == 1u) ? 1u : 0u;
            uint32_t y = (k == 2u) ? 1u : 0u;
            uint32_t z = (k == 3u) ? 1u : 0u;
            bool ok = eq_holds_at_affine(eq, fam, n, ppack, x, y, z, cb);
            if (ph == 0u) {
                if (!ok) return false;
            } else if (!ok) {
                l2_fail = true;
                break;
            }
        }
    }
    return l2_fail;
}

// Single-call non-affine check: collapses 6x inline expansion into 1x!
DEV bool eq_holds_at_nonaffine(
    uint64_t eq, uint32_t fam, uint32_t n, uint32_t ppack,
    uint32_t x, uint32_t y, uint32_t z, const R5EtpConstBuf* cb
) {
    uint32_t v0 = 0u, v1 = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t side = 0u; side < 2u; side++) {
        uint32_t term = (side == 0u) ? (uint32_t)(eq & 0xFFFFFFFFULL) : (uint32_t)(eq >> 32);
        uint32_t val = eval_term_nonaffine(term, fam, n, ppack, x, y, z, cb);
        if (side == 0u) v0 = val; else v1 = val;
    }
    return v0 == v1;
}

// Fast 32-triple screen + exact full verification for non-affine structured families (fam in {5, 6, 7})
DEV bool struct_sep_check(
    uint32_t fam, uint32_t n, uint32_t ppack,
    uint64_t l1, uint64_t l2, const R5EtpConstBuf* cb
) {
    #pragma clang loop unroll(disable)
    for (uint32_t ph = 0u; ph < 3u; ph++) {
        uint64_t eq = (ph == 1u) ? l2 : l1;
        uint32_t nv = eq_num_vars(eq);
        uint32_t nx = (ph == 0u) ? 32u : n;
        uint32_t ny = (ph == 0u) ? 1u : ((nv >= 2u) ? n : 1u);
        uint32_t nz = (ph == 0u) ? 1u : ((nv >= 3u) ? n : 1u);
        bool any_fail = false;
        #pragma clang loop unroll(disable)
        for (uint32_t ix = 0u; ix < nx && !any_fail; ix++) {
            #pragma clang loop unroll(disable)
            for (uint32_t iy = 0u; iy < ny && !any_fail; iy++) {
                #pragma clang loop unroll(disable)
                for (uint32_t iz = 0u; iz < nz; iz++) {
                    uint32_t x = (ph == 0u) ? mod_u32_tiny(ix * 5u + 1u, n) : ix;
                    uint32_t y = (ph == 0u) ? ((nv >= 2u) ? mod_u32_tiny(ix * 7u + (ix >> 2), n) : 0u) : iy;
                    uint32_t z = (ph == 0u) ? ((nv >= 3u) ? mod_u32_tiny(ix * 11u + (ix >> 1), n) : 0u) : iz;
                    if (!eq_holds_at_nonaffine(eq, fam, n, ppack, x, y, z, cb)) {
                        any_fail = true;
                        break;
                    }
                }
            }
        }
        if (ph == 1u) {
            if (!any_fail) return false;
        } else {
            if (any_fail) return false;
        }
    }
    return true;
}

DEV void materialize_struct_tbl16(
    uint64_t* dst, uint32_t fam, uint32_t n, uint32_t ppack, const R5EtpConstBuf* cb
) {
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < 16u; a++) dst[a] = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < n; a++) {
        uint64_t row = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t b = 0u; b < n; b++) {
            uint32_t v = nonaffine_magma_op(fam, n, ppack, a, b, cb);
            row |= ((uint64_t)(v & 15u) << (b << 2));
        }
        dst[a] = row;
    }
}

DEV void gen_init_magma16(uint64_t* dst, uint32_t n, uint32_t mode, uint64_t& rng, const R5EtpConstBuf* cb) {
    uint32_t m = mode & 3u;
    if (m == 0u) {
        // Affine mod-n or GF(8)/GF(9)/GF(16) quasigroup!
        uint64_t r = sm64_next(rng);
        uint32_t fam = 1u;
        if (n == 8u && ((r >> 32) & 1ULL) != 0ULL) fam = 2u;
        else if (n == 9u && ((r >> 32) & 1ULL) != 0ULL) fam = 3u;
        else if (n == 16u && ((r >> 32) & 1ULL) != 0ULL) fam = 4u;
        uint32_t p0 = 1u + mod_u32_small((uint32_t)(r & 0xFFu), n - 1u);
        uint32_t p1 = 1u + mod_u32_small((uint32_t)((r >> 8) & 0xFFu), n - 1u);
        uint32_t p2 = mod_u32_small((uint32_t)((r >> 16) & 0xFFu), n);
        materialize_struct_tbl16(dst, fam, n, p0 | (p1 << 8) | (p2 << 16), cb);
    } else if (m == 1u) {
        // Structured non-affine (dihedral / central groupoid / quadratic / 2-block)
        uint64_t r = sm64_next(rng);
        uint32_t fam = ((n & 1u) == 0u && ((r >> 40) & 1ULL) != 0ULL) ? 6u : 7u;
        uint32_t p0 = 1u + mod_u32_small((uint32_t)(r & 0xFFu), n - 1u);
        uint32_t p1 = 1u + mod_u32_small((uint32_t)((r >> 8) & 0xFFu), n - 1u);
        uint32_t p2 = mod_u32_small((uint32_t)((r >> 16) & 0xFFu), n);
        uint32_t p3 = (uint32_t)((r >> 24) & 0x7Fu);
        materialize_struct_tbl16(dst, fam, n, p0 | (p1 << 8) | (p2 << 16) | (p3 << 24), cb);
    } else if (m == 2u) {
        // Symmetric / idempotent general magma
        #pragma clang loop unroll(disable)
        for (uint32_t a = 0u; a < 16u; a++) dst[a] = 0ULL;
        uint32_t idemp = (uint32_t)(sm64_next(rng) & 1ULL);
        #pragma clang loop unroll(disable)
        for (uint32_t a = 0u; a < n; a++) {
            #pragma clang loop unroll(disable)
            for (uint32_t b = a; b < n; b++) {
                uint32_t v = (a == b && idemp != 0u) ? a : mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), n);
                dst[a] |= ((uint64_t)v << (b << 2));
                if (b != a) dst[b] |= ((uint64_t)v << (a << 2));
            }
        }
    } else {
        // Uniform random general magma
        #pragma clang loop unroll(disable)
        for (uint32_t a = 0u; a < 16u; a++) dst[a] = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t a = 0u; a < n; a++) {
            uint64_t row = 0ULL;
            #pragma clang loop unroll(disable)
            for (uint32_t b = 0u; b < n; b++) {
                uint32_t v = mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), n);
                row |= ((uint64_t)v << (b << 2));
            }
            dst[a] = row;
        }
    }
    if (!is_nondeg_tbl16(dst, n)) {
        uint32_t v0 = (uint32_t)(dst[0] & 15ULL);
        uint32_t nv0 = mod_u32_tiny(v0 + 1u, n);
        dst[0] = (dst[0] & ~15ULL) | (uint64_t)nv0;
        uint32_t v1 = (uint32_t)((dst[0] >> 4) & 15ULL);
        uint32_t nv1 = mod_u32_tiny(v1 + 2u, n);
        dst[0] = (dst[0] & ~(15ULL << 4)) | ((uint64_t)nv1 << 4);
    }
}

DEV void init_track1_warp(R5EtpWarpSlot* slot, const R5EtpConstBuf* cb, uint64_t seed_u64, uint64_t warp_gid, uint32_t lane) {
    uint64_t wrng = sm64_mix(seed_u64 ^ (warp_gid * 0x9E3779B97F4A7C15ULL) ^ 0x5235455450310001ULL);
    if (lane == 0u) {
        slot->rng_state = wrng;
        slot->init_magic_kind = R5_ARENA_INIT_MAGIC_HI | (uint64_t)R5_KIND_EQ_THEORY;
        slot->step_counter = 0ULL;
        slot->emit_count = 0ULL;
        slot->aux_a = 0ULL;
        slot->aux_b = 0ULL;
        slot->seen_cursor = 0ULL;
        slot->best_score = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 64u; i++) slot->seen_sigs[i] = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 16u; i++) slot->u.t1.archive_cur[i] = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 12u; i++) slot->u.t1.pad1[i] = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 24u; i < 32u; i++) slot->u.t1.archive_order[i] = 0u;
    }
    uint64_t lrng = sm64_mix(wrng ^ ((uint64_t)(lane + 1u) * 0xBF58476D1CE4E5B9ULL));
    if (lane < 24u) {
        uint32_t n = archive_default_order(lane);
        slot->u.t1.archive_order[lane] = (uint8_t)n;
        gen_init_magma16(slot->u.t1.archive_tbl[lane], n, lane & 3u, lrng, cb);
    }
    // Seed 24 of eq_pool[32] from curated 256-law ETP corpus, 8 from fresh random 2..5-op laws
    uint64_t eq = 0ULL;
    if (lane < 24u) {
        eq = cb->etp_law_pool[(uint32_t)((warp_gid * 13ULL + (uint64_t)lane * 3ULL) & 255ULL)];
    } else {
        eq = gen_random_eq(lrng, cb);
        if ((eq & 0xFFFFFFFFULL) == (eq >> 32)) eq = gen_random_eq(lrng, cb);
    }
    slot->u.t1.eq_pool[lane] = eq;
}

DEV void step_track1_warp(
    R5EtpWarpSlot* slot,
    uint32_t* quota_word,
    const R5EtpConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    // Stage loop-carried lane-0 accumulators in warp_red[2..6] to keep VGPR <= 96 & zero spills!
    if (lane == 0u) {
        g_lds.warp_red[warp_id][2] = slot->rng_state;
        g_lds.warp_red[warp_id][3] = 0ULL;              // evals
        g_lds.warp_red[warp_id][4] = 0ULL;              // hits
        g_lds.warp_red[warp_id][5] = slot->best_score;  // max_sc
        g_lds.warp_red[warp_id][6] = 0ULL;              // emitted_here
    }

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < cfg->inner_iters; it++) {
        uint64_t l1 = 0ULL, l2 = 0ULL;
        uint32_t valid_pair = 0u;
        if (lane == 0u) {
            uint64_t rng = g_lds.warp_red[warp_id][2];
            uint64_t r0 = sm64_next(rng);
            uint32_t m1 = (uint32_t)(r0 & 7ULL);
            uint32_t m2 = (uint32_t)((r0 >> 3) & 7ULL);
            l1 = (m1 < 4u) ? cb->etp_law_pool[(uint32_t)((r0 >> 8) & 255ULL)]
               : ((m1 < 6u) ? slot->u.t1.eq_pool[(uint32_t)((r0 >> 8) & 31ULL)] : gen_random_eq(rng, cb));
            l2 = (m2 < 5u) ? cb->etp_law_pool[(uint32_t)((r0 >> 16) & 255ULL)]
               : ((m2 < 7u) ? slot->u.t1.eq_pool[(uint32_t)((r0 >> 16) & 31ULL)] : gen_random_eq(rng, cb));
            g_lds.warp_red[warp_id][2] = rng;
            uint32_t l1_l = (uint32_t)(l1 & 0xFFFFFFFFULL), l1_r = (uint32_t)(l1 >> 32);
            uint32_t l2_l = (uint32_t)(l2 & 0xFFFFFFFFULL), l2_r = (uint32_t)(l2 >> 32);
            if (l1 != 0ULL && l2 != 0ULL && l1 != l2 && l1_l != l1_r && l2_l != l2_r && eq_total_ops(l1) >= 2u) {
                if (l1 != mirror_eq(l2, cb) && !is_var_specialization(l1, l2, cb)) {
                    valid_pair = 1u;
                }
            }
            g_lds.warp_red[warp_id][3] += 1ULL;
        }
        valid_pair = w32_bcast_u32(valid_pair, 0u);
        if (valid_pair == 0u) continue;
        l1 = w32_bcast_u64(l1, 0u);
        l2 = w32_bcast_u64(l2, 0u);

        // Phase 0: Deep On-Device Screening Gate across orders n = 2, 3, 4, 5, 6, 7 FIRST!
        if (lane == 0u) g_lds.warp_red[warp_id][3] += 16ULL;
        if (sep_exists_order2_wave(l1, l2, lane)) continue;
        if (lane == 0u) g_lds.warp_red[warp_id][3] += 128ULL;
        if (sep_exists_order3_fast(l1, l2, cb, lane)) continue;
        if (lane == 0u) g_lds.warp_red[warp_id][3] += 128ULL;
        if (sep_exists_order4_fast(l1, l2, cb, lane)) continue;
        bool killed567 = false;
        #pragma clang loop unroll(disable)
        for (uint32_t ord = 5u; ord <= 7u; ord++) {
            const uint32_t (*bk)[8] = (ord == 5u) ? cb->order5_bank
                                    : ((ord == 6u) ? cb->order6_bank : cb->order7_bank);
            if (lane == 0u) g_lds.warp_red[warp_id][3] += 64ULL;
            if (sep_exists_bank567_fast(l1, l2, bk, ord, lane)) {
                killed567 = true;
                break;
            }
        }
        if (killed567) continue;

        // Phase 1: 24-Model Persistent `n = 8..16` Archive Sweep (capped at n <= 10 for 3-var laws!)
        uint32_t has_3var_s = (uint32_t)__builtin_amdgcn_readfirstlane((int32_t)((eq_num_vars(l1) == 3u) || (eq_num_vars(l2) == 3u)));
        uint32_t my_sat1_nd = 0u;
        uint32_t my_fail2 = 0u;
        uint32_t my_nd_idx = 0xFFu;
        uint32_t my_arch_idx = 0xFFu;
        uint32_t my_arch_n = 99u;
        uint32_t my_arch_fxyz = 0u;

        if (lane < 24u) {
            uint32_t n = (uint32_t)slot->u.t1.archive_order[lane];
            if (has_3var_s == 0u || n <= 10u) {
                const uint64_t* tbl = slot->u.t1.archive_tbl[lane];
                uint32_t fx1 = 0u, fy1 = 0u, fz1 = 0u;
                bool s1 = magma_sat_eq16(tbl, n, l1, fx1, fy1, fz1);
                uint32_t fx2 = 0u, fy2 = 0u, fz2 = 0u;
                bool s2 = magma_sat_eq16(tbl, n, l2, fx2, fy2, fz2);
                if (!s2) my_fail2 = 1u;
                if (s1) {
                    if (is_nondeg_tbl16(tbl, n)) {
                        my_sat1_nd = 1u;
                        my_nd_idx = lane;
                    }
                    if (!s2) {
                        my_arch_idx = lane;
                        my_arch_n = n;
                        my_arch_fxyz = fx2 | (fy2 << 8) | (fz2 << 16);
                    }
                }
            }
        }
        if (lane == 0u) g_lds.warp_red[warp_id][3] += 24ULL;

        uint32_t tot_sat1_nd = w32_sum_u32(my_sat1_nd, lane);
        uint32_t tot_fail2 = w32_sum_u32(my_fail2, lane);

        if (lane == 0u && tot_sat1_nd >= 1u) {
            uint32_t pslot = (uint32_t)(slot->aux_a & 31ULL);
            slot->u.t1.eq_pool[pslot] = l1;
            slot->aux_a += 1ULL;
        }
        if (tot_fail2 == 0u) continue;

        uint64_t nd_key = (my_nd_idx != 0xFFu) ? (((uint64_t)my_nd_idx << 32) | (uint64_t)lane) : 0xFFFFFFFFFFFFFFFFULL;
        uint64_t win_nd_key = 0ULL;
        uint32_t win_nd_lane = 0u;
        w32_argmin_u64(nd_key, lane, win_nd_key, win_nd_lane);

        uint64_t arch_key = (my_arch_idx != 0xFFu) ? (((uint64_t)my_arch_n << 40) | ((uint64_t)my_arch_idx << 8) | (uint64_t)lane) : 0xFFFFFFFFFFFFFFFFULL;
        uint64_t win_arch_key = 0ULL;
        uint32_t win_arch_lane = 0u;
        w32_argmin_u64(arch_key, lane, win_arch_key, win_arch_lane);
        uint32_t arch_fxyz = w32_bcast_u32(my_arch_fxyz, win_arch_lane);

        uint32_t p1_nd_idx   = (win_nd_key   != 0xFFFFFFFFFFFFFFFFULL) ? (uint32_t)(win_nd_key >> 32) : 0xFFu;
        uint32_t p1_arch_n   = (win_arch_key != 0xFFFFFFFFFFFFFFFFULL) ? (uint32_t)(win_arch_key >> 40) : 99u;
        uint32_t p1_arch_idx = (win_arch_key != 0xFFFFFFFFFFFFFFFFULL) ? (uint32_t)((win_arch_key >> 8) & 0xFFULL) : 0xFFu;
        if (lane == 0u) {
            uint32_t p1_pack = (p1_nd_idx & 0xFFu) | ((p1_arch_n & 0xFFu) << 8) | ((p1_arch_idx & 0xFFu) << 16);
            g_lds.warp_red[warp_id][0] = (uint64_t)p1_pack | ((uint64_t)arch_fxyz << 32);
            g_lds.warp_red[warp_id][1] = (uint64_t)tot_sat1_nd | ((uint64_t)tot_fail2 << 32);
        }

        // Phase 2: 32-Lane Structured (`n=8..16`, lanes 0..19) + General Tabu/SA (`n=8..12`, lanes 20..31)
        uint64_t atk_seed = w32_bcast_u64(g_lds.warp_red[warp_id][2], 0u);
        uint64_t lrng = sm64_mix(atk_seed ^ ((uint64_t)(it + 1u) * 0x517CC1B727220A95ULL) ^ ((uint64_t)lane * 0x94D049BB133111EBULL));

        uint64_t sep_pack = 0ULL;

        if (lane < 20u) {
            if (lane < 16u && lane != 10u && lane != 13u) {
                // Exact 4-basis-point affine lanes: 0..7 (Z/nZ), 8..9 (GF8), 11..12 (GF9), 14..15 (GF16)
                uint32_t fam = (lane < 8u) ? 1u : ((lane < 10u) ? 2u : ((lane < 13u) ? 3u : 4u));
                uint32_t n   = (lane < 7u) ? (8u + lane)
                             : ((lane == 7u) ? (((it & 1u) == 0u) ? 15u : 16u)
                             : ((lane < 10u) ? 8u : ((lane < 13u) ? 9u : 16u)));
                if (has_3var_s == 0u || n <= 10u) {
                    #pragma clang loop unroll(disable)
                    for (uint32_t tr = 0u; tr < 16u; tr++) {
                        uint64_t r = sm64_next(lrng);
                        uint32_t a = 1u + mod_u32_tiny((uint32_t)(r & 0xFFu), n - 1u);
                        uint32_t b = 1u + mod_u32_tiny((uint32_t)((r >> 8) & 0xFFu), n - 1u);
                        uint32_t c = mod_u32_tiny((uint32_t)((r >> 16) & 0xFFu), n);
                        uint32_t ppack = a | (b << 8) | (c << 16);
                        if (affine4_sep_exact(fam, n, ppack, l1, l2, cb)) {
                            sep_pack = (uint64_t)ppack | ((uint64_t)fam << 32) | ((uint64_t)n << 40) | (1ULL << 48);
                            break;
                        }
                    }
                }
            } else {
                // Non-affine structured lanes: 10 (GF8 frob), 13 (GF9 frob), 16 (GF16 frob),
                // 17 (Dihedral D_m), 18..19 (Central-groupoid / 2-block / quadratic)
                uint32_t n_tries = (has_3var_s != 0u) ? 1u : ((lane == 16u) ? 3u : 4u);
                #pragma clang loop unroll(disable)
                for (uint32_t tr = 0u; tr < n_tries; tr++) {
                    uint64_t r = sm64_next(lrng);
                    uint32_t fam = 5u, n = 8u, p0 = 1u, p1 = 1u, p2 = 0u, p3 = 1u;
                    if (lane == 10u || lane == 13u || lane == 16u) {
                        fam = 5u;
                        n = (lane == 10u) ? 8u : ((lane == 13u) ? 9u : 16u);
                        p0 = 1u + mod_u32_tiny((uint32_t)(r & 0xFFu), n - 1u);
                        p1 = 1u + mod_u32_tiny((uint32_t)((r >> 8) & 0xFFu), n - 1u);
                        p2 = mod_u32_tiny((uint32_t)((r >> 16) & 0xFFu), n);
                        p3 = 1u + mod_u32_tiny((uint32_t)((r >> 24) & 0xFFu), 3u);
                    } else if (lane == 17u) {
                        fam = 6u;
                        uint32_t m = 4u + mod_u32_tiny((uint32_t)(r & 0xFFu), 5u);
                        n = m << 1;
                        p0 = 1u + mod_u32_tiny((uint32_t)((r >> 8) & 0xFFu), m - 1u);
                        p1 = mod_u32_tiny((uint32_t)((r >> 16) & 0xFFu), m);
                        p2 = 1u + mod_u32_tiny((uint32_t)((r >> 24) & 0xFFu), m - 1u);
                        p3 = (uint32_t)((r >> 32) & 0x7Fu);
                    } else {
                        fam = 7u;
                        uint32_t sub = (lane == 18u) ? 1u : 0u;
                        n = (sub == 1u && ((r & 3ULL) < 2ULL)) ? (((r & 1ULL) == 0ULL) ? 9u : 16u)
                          : (8u + mod_u32_tiny((uint32_t)((r >> 4) & 0xFFu), 9u));
                        p0 = 1u + mod_u32_tiny((uint32_t)((r >> 12) & 0xFFu), n - 1u);
                        p1 = 1u + mod_u32_tiny((uint32_t)((r >> 20) & 0xFFu), n - 1u);
                        p2 = mod_u32_tiny((uint32_t)((r >> 28) & 0xFFu), n);
                        p3 = sub | (((uint32_t)((r >> 36) & 7ULL)) << 1);
                    }
                    uint32_t ppack = p0 | (p1 << 8) | (p2 << 16) | (p3 << 24);
                    if (has_3var_s == 0u || n <= 10u) {
                        if (struct_sep_check(fam, n, ppack, l1, l2, cb)) {
                            sep_pack = (uint64_t)ppack | ((uint64_t)fam << 32) | ((uint64_t)n << 40) | (1ULL << 48);
                            break;
                        }
                    }
                }
            }
        } else {
            // Lanes 20..31: 12 General Stochastic Tabu / SA Cayley-Table Lanes (n = 8..12; n <= 10 for 3-var!)
            uint32_t sl = lane - 20u;
            uint32_t n_atk = (sl < 3u) ? 8u : ((sl < 6u) ? 9u : ((sl < 8u) ? 10u : ((sl < 10u) ? 11u : 12u)));
            if (has_3var_s == 0u || n_atk <= 10u) {
                uint64_t* ct = g_lds.u.eq.cand_tbl[warp_id][sl];
                uint32_t abase = 0u, acnt = 1u;
                order_archive_range(n_atk, abase, acnt);
                if ((sm64_next(lrng) & 1ULL) == 0ULL) {
                    uint32_t src_i = abase + mod_u32_tiny((uint32_t)(sm64_next(lrng) & 0xFFu), acnt);
                    #pragma clang loop unroll(disable)
                    for (uint32_t a = 0u; a < 12u; a++) ct[a] = (a < n_atk) ? slot->u.t1.archive_tbl[src_i][a] : 0ULL;
                    #pragma clang loop unroll(disable)
                    for (uint32_t p = 0u; p < 2u; p++) {
                        uint64_t rp = sm64_next(lrng);
                        uint32_t pa = mod_u32_tiny((uint32_t)(rp & 0xFFu), n_atk);
                        uint32_t pb = mod_u32_tiny((uint32_t)((rp >> 8) & 0xFFu), n_atk);
                        uint32_t pv = mod_u32_tiny((uint32_t)((rp >> 16) & 0xFFu), n_atk);
                        ct[pa] = (ct[pa] & ~(15ULL << (pb << 2))) | ((uint64_t)pv << (pb << 2));
                    }
                } else {
                    uint32_t mode = (uint32_t)(sm64_next(lrng) & 3ULL);
                    #pragma clang loop unroll(disable)
                    for (uint32_t a = 0u; a < 12u; a++) ct[a] = 0ULL;
                    if (mode == 0u) {
                        uint64_t r = sm64_next(lrng);
                        uint32_t c0 = 1u + mod_u32_tiny((uint32_t)(r & 0xFFu), n_atk - 1u);
                        uint32_t c1 = 1u + mod_u32_tiny((uint32_t)((r >> 8) & 0xFFu), n_atk - 1u);
                        uint32_t c2 = mod_u32_tiny((uint32_t)((r >> 16) & 0xFFu), n_atk);
                        #pragma clang loop unroll(disable)
                        for (uint32_t a = 0u; a < n_atk; a++) {
                            uint64_t row = 0ULL;
                            #pragma clang loop unroll(disable)
                            for (uint32_t b = 0u; b < n_atk; b++) {
                                uint32_t v = mod_u32_tiny(c0 * a + c1 * b + c2, n_atk);
                                row |= ((uint64_t)v << (b << 2));
                            }
                            ct[a] = row;
                        }
                    } else {
                        #pragma clang loop unroll(disable)
                        for (uint32_t a = 0u; a < n_atk; a++) {
                            uint64_t row = 0ULL;
                            #pragma clang loop unroll(disable)
                            for (uint32_t b = 0u; b < n_atk; b++) {
                                uint32_t v = (mode == 1u && a == b) ? a : mod_u32_tiny((uint32_t)(sm64_next(lrng) & 0xFFu), n_atk);
                                row |= ((uint64_t)v << (b << 2));
                            }
                            ct[a] = row;
                        }
                    }
                }

                uint32_t s_off = (uint32_t)(sm64_next(lrng) & 63ULL);
                uint32_t cur_err = count_eq_viol_fast64(ct, n_atk, l1, 48u, s_off);
                if (cur_err == 0u) {
                    uint32_t fx1 = 0u, fy1 = 0u, fz1 = 0u, fx2 = 0u, fy2 = 0u, fz2 = 0u;
                    if (magma_sat_eq16(ct, n_atk, l1, fx1, fy1, fz1) && !magma_sat_eq16(ct, n_atk, l2, fx2, fy2, fz2)) {
                        sep_pack = (8ULL << 32) | ((uint64_t)n_atk << 40) | (1ULL << 48);
                    }
                }
                uint32_t n_hc = (n_atk <= 9u) ? 12u : 8u;
                uint64_t tabu_ring = 0xFFFFFFFFFFFFFFFFULL;
                #pragma clang loop unroll(disable)
                for (uint32_t hs = 0u; hs < n_hc; hs++) {
                    if ((sep_pack >> 48) != 0ULL) break;
                    uint64_t rh = sm64_next(lrng);
                    uint32_t pa = mod_u32_tiny((uint32_t)(rh & 0xFFu), n_atk);
                    uint32_t pb = mod_u32_tiny((uint32_t)((rh >> 8) & 0xFFu), n_atk);
                    uint32_t cell_id = (pa << 4) | pb;
                    if (((tabu_ring & 0xFFFFULL) == cell_id) || (((tabu_ring >> 16) & 0xFFFFULL) == cell_id)) {
                        pa = mod_u32_tiny(pa + 1u, n_atk);
                        cell_id = (pa << 4) | pb;
                    }
                    uint64_t old_row = ct[pa];
                    uint32_t old_v = (uint32_t)((old_row >> (pb << 2)) & 15ULL);
                    uint32_t dv = 1u + mod_u32_tiny((uint32_t)((rh >> 16) & 0xFFu), n_atk - 1u);
                    uint32_t nv = mod_u32_tiny(old_v + dv, n_atk);
                    ct[pa] = (old_row & ~(15ULL << (pb << 2))) | ((uint64_t)nv << (pb << 2));
                    uint32_t sa_tol = (hs < (n_hc >> 1) && ((rh >> 32) & 7ULL) == 0ULL) ? 1u : 0u;
                    uint32_t ne = count_eq_viol_fast64(ct, n_atk, l1, cur_err + sa_tol + 1u, s_off);
                    if (ne <= cur_err + sa_tol) {
                        cur_err = ne;
                        tabu_ring = (tabu_ring << 16) | (uint64_t)cell_id;
                        if (cur_err == 0u) {
                            uint32_t fx1 = 0u, fy1 = 0u, fz1 = 0u, fx2 = 0u, fy2 = 0u, fz2 = 0u;
                            if (magma_sat_eq16(ct, n_atk, l1, fx1, fy1, fz1) && !magma_sat_eq16(ct, n_atk, l2, fx2, fy2, fz2)) {
                                sep_pack = (8ULL << 32) | ((uint64_t)n_atk << 40) | (1ULL << 48);
                            }
                        }
                    } else {
                        ct[pa] = old_row;
                    }
                }
            }
        }
        if (lane == 0u) g_lds.warp_red[warp_id][3] += 256ULL;

        // Pick smallest separating order n in 8..16 across all 32 lanes
        uint32_t found_sep = (uint32_t)((sep_pack >> 48) & 1ULL);
        uint32_t sep_n     = (uint32_t)((sep_pack >> 40) & 0xFFULL);
        uint64_t sep_key = (found_sep != 0u) ? (((uint64_t)sep_n << 32) | (uint64_t)lane) : 0xFFFFFFFFFFFFFFFFULL;
        uint64_t win_key = 0ULL;
        uint32_t win_lane = 0u;
        w32_argmin_u64(sep_key, lane, win_key, win_lane);

        uint32_t win_pack_loc = 0u;
        if (win_key != 0xFFFFFFFFFFFFFFFFULL && lane == win_lane) {
            uint64_t* dst = g_lds.u.eq.win_tbl[warp_id];
            uint32_t fam = (uint32_t)((sep_pack >> 32) & 0xFFULL);
            if (lane < 20u) {
                materialize_struct_tbl16(dst, fam, sep_n, (uint32_t)(sep_pack & 0xFFFFFFFFULL), cb);
            } else {
                uint64_t* src = g_lds.u.eq.cand_tbl[warp_id][lane - 20u];
                #pragma clang loop unroll(disable)
                for (uint32_t a = 0u; a < 16u; a++) dst[a] = (a < sep_n) ? src[a] : 0ULL;
            }
            uint32_t fx1 = 0u, fy1 = 0u, fz1 = 0u, fx2 = 0u, fy2 = 0u, fz2 = 0u;
            if (is_nondeg_tbl16(dst, sep_n)
                && magma_sat_eq16(dst, sep_n, l1, fx1, fy1, fz1)
                && !magma_sat_eq16(dst, sep_n, l2, fx2, fy2, fz2)) {
                win_pack_loc = (1u << 28) | ((fam & 15u) << 24) | (fx2 | (fy2 << 8) | (fz2 << 16));
            }
        }
        uint32_t win_pack = w32_bcast_u32(win_pack_loc, win_lane);

        if (lane == 0u) {
            uint32_t win_verified = (win_pack >> 28) & 1u;
            uint32_t win_fam      = (win_pack >> 24) & 15u;
            uint32_t win_fxyz     = win_pack & 0xFFFFFFu;
            uint64_t s0 = g_lds.warp_red[warp_id][0];
            uint64_t s1 = g_lds.warp_red[warp_id][1];
            uint32_t p1_pack     = (uint32_t)(s0 & 0xFFFFFFFFULL);
            uint32_t arch_fxyz_0 = (uint32_t)(s0 >> 32);
            uint32_t tot_sat1_0  = (uint32_t)(s1 & 0xFFFFFFFFULL);
            uint32_t tot_fail2_0 = (uint32_t)(s1 >> 32);
            uint32_t phase2_n = (win_key != 0xFFFFFFFFFFFFFFFFULL && win_verified != 0u)
                              ? (uint32_t)(win_key >> 32) : 99u;
            uint32_t arch_n = (p1_pack >> 8) & 0xFFu;
            uint32_t b_idx  = (p1_pack >> 16) & 0xFFu;
            uint32_t nd_idx = p1_pack & 0xFFu;

            if (phase2_n >= 8u && phase2_n <= 16u) {
                uint32_t abase = 0u, acnt = 1u;
                order_archive_range(phase2_n, abase, acnt);
                uint32_t ci = phase2_n - 8u;
                uint32_t dst_i = abase + mod_u32_small(slot->u.t1.archive_cur[ci], acnt);
                slot->u.t1.archive_cur[ci] += 1u;
                slot->u.t1.archive_order[dst_i] = (uint8_t)phase2_n;
                #pragma clang loop unroll(disable)
                for (uint32_t a = 0u; a < 16u; a++) {
                    slot->u.t1.archive_tbl[dst_i][a] = g_lds.u.eq.win_tbl[warp_id][a];
                }
                uint32_t pslot = (uint32_t)(slot->aux_a & 31ULL);
                slot->u.t1.eq_pool[pslot] = l1;
                slot->aux_a += 1ULL;
                slot->aux_b += 1ULL;
            }

            uint32_t best_sep_n = (phase2_n <= arch_n) ? phase2_n : arch_n;
            if (best_sep_n >= 8u && best_sep_n <= 16u) {
                bool use_phase2 = (phase2_n <= arch_n);
                uint32_t emit_fxyz = use_phase2 ? win_fxyz : arch_fxyz_0;
                uint32_t emit_fam  = use_phase2 ? win_fam  : 0u;
                g_lds.warp_red[warp_id][4] += 1ULL;
                uint64_t sig_lo = sm64_mix(0x5345503542000000ULL ^ l1 ^ sm64_mix(l2));
                uint64_t sig_hi = sm64_mix((l1 + 0x9E3779B97F4A7C15ULL) ^ (l2 * 0xBF58476D1CE4E5B9ULL) ^ (uint64_t)best_sep_n);
                int64_t sc = (int64_t)((best_sep_n * 300u + eq_total_ops(l1) + eq_total_ops(l2)) << 16);
                if ((uint64_t)sc > g_lds.warp_red[warp_id][5]) g_lds.warp_red[warp_id][5] = (uint64_t)sc;
                if (g_lds.warp_red[warp_id][6] == 0ULL && check_and_mark_seen(slot, sig_lo)) {
                    bool beyond_4op = (eq_total_ops(l1) >= 5u) || (eq_total_ops(l2) >= 5u);
                    uint32_t tier1b = (best_sep_n >= 9u || beyond_4op) ? 2u : 0u;
                    uint32_t out_i = claim_bucket_slot(quota_word, &stats->records_emitted, cfg, tier1b);
                    if (out_i < cfg->max_out_records) {
                        R2CandidateRecord* rec = &out_records[out_i];
                        rec->seed_u64 = cfg->seed_u64;
                        rec->batch_seq = cfg->batch_seq;
                        rec->work_id = (warp_gid << 20) | (uint64_t)it;
                        rec->hunt_id = R5_HUNT_ID_ETP;
                        rec->kind_id = R5_KIND_EQ_THEORY;
                        rec->score_q16 = sc;
                        rec->secondary_metric = (int64_t)((2ULL << 32) | ((uint64_t)best_sep_n << 16) | (uint64_t)tot_sat1_0);
                        rec->sig_lo = sig_lo;
                        rec->sig_hi = sig_hi;
                        rec->payload_u64[0] = 2ULL;
                        rec->payload_u64[1] = l1;
                        rec->payload_u64[2] = l2;
                        rec->payload_u64[3] = (uint64_t)best_sep_n | (128ULL << 8) | ((uint64_t)tot_sat1_0 << 24)
                                            | ((uint64_t)tot_fail2_0 << 40) | (5ULL << 56);
                        #pragma clang loop unroll(disable)
                        for (uint32_t k = 0u; k < 16u; k++) {
                            rec->payload_u64[4u + k] = use_phase2 ? g_lds.u.eq.win_tbl[warp_id][k] : slot->u.t1.archive_tbl[b_idx][k];
                        }
                        rec->payload_u64[20] = (uint64_t)emit_fxyz;
                        rec->payload_u64[21] = (uint64_t)emit_fam;
                        rec->payload_u64[22] = 0ULL;
                        rec->payload_u64[23] = 0ULL;
                        g_lds.warp_red[warp_id][6] = 1ULL;
                        slot->emit_count += 1ULL;
                    }
                }
            } else if (tot_sat1_0 >= 3u && tot_fail2_0 >= 4u && nd_idx != 0xFFu) {
                uint32_t wn = (uint32_t)slot->u.t1.archive_order[nd_idx];
                g_lds.warp_red[warp_id][4] += 1ULL;
                uint64_t sig_lo = sm64_mix(0x434F4E4A35410000ULL ^ l1 ^ sm64_mix(l2));
                uint64_t sig_hi = sm64_mix((l1 * 0x94D049BB133111EBULL) ^ (l2 + 0x517CC1B727220A95ULL));
                int64_t sc = (int64_t)(((eq_total_ops(l1) + eq_total_ops(l2)) << 16) + (tot_sat1_0 << 8) + 256u);
                if ((uint64_t)sc > g_lds.warp_red[warp_id][5]) g_lds.warp_red[warp_id][5] = (uint64_t)sc;
                bool beyond_4op_1a = (eq_total_ops(l1) >= 5u) || (eq_total_ops(l2) >= 5u);
                bool allow_1a = beyond_4op_1a || (((warp_gid + cfg->batch_seq) & 3ULL) == 0ULL);
                if (allow_1a && g_lds.warp_red[warp_id][6] == 0ULL && check_and_mark_seen(slot, sig_lo)) {
                    uint32_t out_i = claim_bucket_slot(quota_word, &stats->records_emitted, cfg, 1u);
                    if (out_i < cfg->max_out_records) {
                        R2CandidateRecord* rec = &out_records[out_i];
                        rec->seed_u64 = cfg->seed_u64;
                        rec->batch_seq = cfg->batch_seq;
                        rec->work_id = (warp_gid << 20) | (uint64_t)it;
                        rec->hunt_id = R5_HUNT_ID_ETP;
                        rec->kind_id = R5_KIND_EQ_THEORY;
                        rec->score_q16 = sc;
                        rec->secondary_metric = (int64_t)((1ULL << 32) | ((uint64_t)wn << 16) | (uint64_t)tot_sat1_0);
                        rec->sig_lo = sig_lo;
                        rec->sig_hi = sig_hi;
                        rec->payload_u64[0] = 1ULL;
                        rec->payload_u64[1] = l1;
                        rec->payload_u64[2] = l2;
                        rec->payload_u64[3] = (uint64_t)wn | (128ULL << 8) | ((uint64_t)tot_sat1_0 << 24)
                                            | ((uint64_t)tot_fail2_0 << 40) | (5ULL << 56);
                        #pragma clang loop unroll(disable)
                        for (uint32_t k = 0u; k < 16u; k++) {
                            rec->payload_u64[4u + k] = slot->u.t1.archive_tbl[nd_idx][k];
                        }
                        rec->payload_u64[20] = 0ULL;
                        rec->payload_u64[21] = 0ULL;
                        rec->payload_u64[22] = 0ULL;
                        rec->payload_u64[23] = 0ULL;
                        g_lds.warp_red[warp_id][6] = 1ULL;
                        slot->emit_count += 1ULL;
                    }
                }
            }
        }
    }

    if (lane == 0u) {
        uint64_t rng = g_lds.warp_red[warp_id][2];
        uint64_t evals = g_lds.warp_red[warp_id][3];
        uint64_t hits = g_lds.warp_red[warp_id][4];
        uint64_t max_sc = g_lds.warp_red[warp_id][5];
        uint64_t emitted_here = g_lds.warp_red[warp_id][6];
        slot->rng_state = rng;
        slot->step_counter += (uint64_t)cfg->inner_iters;
        slot->best_score = max_sc;
        g_lds.warp_red[warp_id][0] = evals;
        g_lds.warp_red[warp_id][1] = hits;
        g_lds.warp_red[warp_id][2] = sm64_mix(rng ^ slot->aux_a ^ slot->u.t1.eq_pool[0]);
        g_lds.warp_red[warp_id][3] = sm64_mix(max_sc ^ slot->aux_b ^ warp_gid);
        g_lds.warp_red[warp_id][4] = max_sc;
        g_lds.warp_red[warp_id][5] = emitted_here;
        g_lds.warp_red[warp_id][6] = 0ULL;
    }
}

// ============================================================================
// SUB-TRACK 2 (`kind_id = 2`): Open `bool7` MC Frontier (`s <= 18` Gates!)
// ============================================================================

DEV uint16_t get_b7_gate(uint64_t g0, uint64_t g1, uint64_t g2, uint64_t g3, uint64_t g4, uint32_t idx) {
    uint32_t sh = (idx & 3u) << 4;
    uint64_t v = ((idx < 4u) ? (g0 >> sh) : 0ULL)
               | ((idx >= 4u && idx < 8u) ? (g1 >> sh) : 0ULL)
               | ((idx >= 8u && idx < 12u) ? (g2 >> sh) : 0ULL)
               | ((idx >= 12u && idx < 16u) ? (g3 >> sh) : 0ULL)
               | ((idx >= 16u) ? (g4 >> sh) : 0ULL);
    return (uint16_t)(v & 0xFFFFULL);
}

DEV void set_b7_gate(uint64_t& g0, uint64_t& g1, uint64_t& g2, uint64_t& g3, uint64_t& g4, uint32_t idx, uint16_t val) {
    uint32_t sh = (idx & 3u) << 4;
    uint64_t ins = (uint64_t)val;
    uint64_t k0 = (idx < 4u) ? 0xFFFFULL : 0ULL;
    g0 = (g0 & ~(k0 << sh)) | ((ins & k0) << sh);
    uint64_t k1 = (idx >= 4u && idx < 8u) ? 0xFFFFULL : 0ULL;
    g1 = (g1 & ~(k1 << sh)) | ((ins & k1) << sh);
    uint64_t k2 = (idx >= 8u && idx < 12u) ? 0xFFFFULL : 0ULL;
    g2 = (g2 & ~(k2 << sh)) | ((ins & k2) << sh);
    uint64_t k3 = (idx >= 12u && idx < 16u) ? 0xFFFFULL : 0ULL;
    g3 = (g3 & ~(k3 << sh)) | ((ins & k3) << sh);
    uint64_t k4 = (idx >= 16u) ? 0xFFFFULL : 0ULL;
    g4 = (g4 & ~(k4 << sh)) | ((ins & k4) << sh);
}

DEV uint16_t make_b_gate(uint32_t op, uint32_t u, uint32_t v) {
    if (u > v) { uint32_t t = u; u = v; v = t; }
    return (uint16_t)(((op & 7u) << 13) | ((u & 31u) << 5) | (v & 31u));
}

// 2-Pass 64-bit half-cube evaluator for `bool7` up to `s = 18` gates!
// Wires 0..14 live in LDS (`wires15`); wires 15 & 16 live in scalar VGPRs `w15, w16`!
DEV uint64_t eval_bool7_half_lds(
    uint64_t g0, uint64_t g1, uint64_t g2, uint64_t g3, uint64_t g4, uint32_t ng,
    uint64_t x6_val, const R5EtpConstBuf* cb, uint64_t* wires15
) {
    uint64_t w15 = 0ULL, w16 = 0ULL, last = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < ng; i++) {
        uint16_t pk = get_b7_gate(g0, g1, g2, g3, g4, i);
        uint32_t op = (uint32_t)(pk >> 13) & 7u;
        uint32_t u = (uint32_t)(pk >> 5) & 31u;
        uint32_t v = (uint32_t)pk & 31u;
        uint64_t a = (u < 6u) ? cb->bool6_var_tt[u]
                   : ((u == 6u) ? x6_val
                   : ((u < 22u) ? wires15[u - 7u]
                   : ((u == 22u) ? w15 : w16)));
        uint64_t b = (v < 6u) ? cb->bool6_var_tt[v]
                   : ((v == 6u) ? x6_val
                   : ((v < 22u) ? wires15[v - 7u]
                   : ((v == 22u) ? w15 : w16)));
        uint64_t res = 0ULL;
        if (op == 0u) res = a & b;
        else if (op == 1u) res = a ^ b;
        else if (op == 2u) res = a | b;
        else if (op == 3u) res = ~(a & b);
        else res = ~(a ^ b);
        if (i < 15u) wires15[i] = res;
        else if (i == 15u) w15 = res;
        else if (i == 16u) w16 = res;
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

DEV void mobius_anf_deg7(
    uint64_t tt_lo, uint64_t tt_hi, const R5EtpConstBuf* cb,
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

DEV void prune_bool7_lds(
    const uint64_t* wg, uint32_t ng, uint64_t* pg,
    uint32_t& out_s, uint32_t& out_mc
) {
    uint32_t live = (ng > 0u) ? (1u << (ng - 1u)) : 0u;
    #pragma clang loop unroll(disable)
    for (int32_t i = (int32_t)ng - 1; i >= 0; i--) {
        if ((live >> (uint32_t)i) & 1u) {
            uint32_t ui = (uint32_t)i;
            uint16_t pk = (uint16_t)((wg[ui >> 2] >> ((ui & 3u) << 4)) & 0xFFFFULL);
            uint32_t u = (uint32_t)(pk >> 5) & 31u;
            uint32_t v = (uint32_t)pk & 31u;
            if (u >= 7u && (u - 7u) < ui) live |= (1u << (u - 7u));
            if (v >= 7u && (v - 7u) < ui) live |= (1u << (v - 7u));
        }
    }
    uint64_t rlo = 0ULL | (1ULL << 5) | (2ULL << 10) | (3ULL << 15) | (4ULL << 20) | (5ULL << 25) | (6ULL << 30);
    uint64_t rhi = 0ULL;
    uint32_t r24 = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 5u; k++) pg[k] = 0ULL;
    out_s = 0u;
    out_mc = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < ng; i++) {
        if ((live >> i) & 1u) {
            uint16_t pk = (uint16_t)((wg[i >> 2] >> ((i & 3u) << 4)) & 0xFFFFULL);
            uint32_t op = (uint32_t)(pk >> 13) & 7u;
            uint32_t u = (uint32_t)(pk >> 5) & 31u;
            uint32_t v = (uint32_t)pk & 31u;
            uint32_t nu = (u < 12u) ? (uint32_t)((rlo >> (u * 5u)) & 31ULL)
                        : ((u < 24u) ? (uint32_t)((rhi >> ((u - 12u) * 5u)) & 31ULL) : r24);
            uint32_t nv = (v < 12u) ? (uint32_t)((rlo >> (v * 5u)) & 31ULL)
                        : ((v < 24u) ? (uint32_t)((rhi >> ((v - 12u) * 5u)) & 31ULL) : r24);
            uint32_t nw = 7u + out_s;
            uint32_t ow = 7u + i;
            if (ow < 12u) rlo |= ((uint64_t)nw << (ow * 5u));
            else if (ow < 24u) rhi |= ((uint64_t)nw << ((ow - 12u) * 5u));
            else r24 = nw;
            uint16_t npk = make_b_gate(op, nu, nv);
            pg[out_s >> 2] |= ((uint64_t)npk << ((out_s & 3u) << 4));
            out_s += 1u;
            if (op == 0u || op == 2u || op == 3u) out_mc += 1u;
        }
    }
}

DEV uint32_t pick_low_mc_op(uint32_t raw) {
    // 50% linear (XOR=1, XNOR=4), 50% nonlinear (AND=0, OR=2, NAND=3)
    uint32_t k = raw & 7u;
    if (k < 2u) return 1u;
    if (k < 4u) return 4u;
    if (k == 4u) return 0u;
    if (k == 5u) return 2u;
    if (k == 6u) return 3u;
    return 0u;
}

DEV void gen_random_bool7(
    uint64_t& rng, uint32_t min_g, uint32_t span_g,
    uint64_t& g0, uint64_t& g1, uint64_t& g2, uint64_t& g3, uint64_t& g4, uint32_t& ng
) {
    g0 = 0ULL; g1 = 0ULL; g2 = 0ULL; g3 = 0ULL; g4 = 0ULL;
    ng = min_g + mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), span_g);
    if (ng > R5_MAX_BOOL7_GATES) ng = R5_MAX_BOOL7_GATES;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < ng; i++) {
        uint64_t r = sm64_next(rng);
        uint32_t nw = 7u + i;
        uint32_t op = pick_low_mc_op((uint32_t)(r & 7ULL));
        uint32_t u = mod_u32_small((uint32_t)((r >> 8) & 0xFFu), nw);
        uint32_t v = mod_u32_small((uint32_t)((r >> 16) & 0xFFu), nw - 1u);
        if (v >= u) v += 1u;
        set_b7_gate(g0, g1, g2, g3, g4, i, make_b_gate(op, u, v));
    }
}

DEV uint64_t pack_b_meta(uint32_t ng, uint32_t mc, uint32_t deg, uint32_t nl, uint32_t bal) {
    return ((uint64_t)(ng & 0xFFu) << 56) | ((uint64_t)(nl & 0xFFu) << 48)
         | ((uint64_t)(deg & 0xFFu) << 40) | ((uint64_t)(mc & 0x7Fu) << 33)
         | ((uint64_t)(bal & 1u) << 32);
}

DEV void permute_bool7_vars(
    uint64_t& g0, uint64_t& g1, uint64_t& g2, uint64_t& g3, uint64_t& g4, uint32_t ng, uint64_t warp_gid
) {
    if (warp_gid == 0ULL) return;
    // Bijective affine permutation on Z/7Z: p(v) = (a * v + b) mod 7, a in 1..6, b in 0..6
    uint32_t a = 1u + mod_u32_small((uint32_t)(warp_gid & 0xFFFFULL), 6u);
    uint32_t b = mod_u32_small((uint32_t)((warp_gid >> 3) & 0xFFFFULL), 7u);
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < ng; i++) {
        uint16_t pk = get_b7_gate(g0, g1, g2, g3, g4, i);
        uint32_t op = (uint32_t)(pk >> 13) & 7u;
        uint32_t u = (uint32_t)(pk >> 5) & 31u;
        uint32_t v = (uint32_t)pk & 31u;
        if (u < 7u) u = mod_u32_tiny(a * u + b, 7u);
        if (v < 7u) v = mod_u32_tiny(a * v + b, 7u);
        set_b7_gate(g0, g1, g2, g3, g4, i, make_b_gate(op, u, v));
    }
}

DEV void init_track2_b7_warp(R5EtpWarpSlot* slot, const R5EtpConstBuf* cb, uint64_t seed_u64, uint64_t warp_gid, uint32_t warp_id, uint32_t lane) {
    uint64_t wrng = sm64_mix(seed_u64 ^ (warp_gid * 0x9E3779B97F4A7C15ULL) ^ 0x5235455450323707ULL);
    if (lane == 0u) {
        slot->rng_state = wrng;
        slot->init_magic_kind = R5_ARENA_INIT_MAGIC_HI | (uint64_t)R5_KIND_BOOL7_PARETO | (7ULL << 16);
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
        for (uint32_t i = 0u; i < 4u; i++) slot->u.t2b7.pad_p[i] = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 34u; i++) slot->u.t2b7.pad_b7[i] = 0ULL;
    }
    uint64_t lrng = sm64_mix(wrng ^ ((uint64_t)(lane + 1u) * 0xBF58476D1CE4E5B9ULL));
    #pragma clang loop unroll(disable)
    for (uint32_t p = 0u; p < 2u; p++) {
        uint32_t idx = lane + p * 32u;
        if (idx >= 40u) continue;
        uint64_t g0 = 0ULL, g1 = 0ULL, g2 = 0ULL, g3 = 0ULL, g4 = 0ULL;
        uint32_t ng = 0u;
        uint32_t init_nl = 0u;
        if (idx < R5_N_BOOL7_SEEDS) {
            g0 = cb->bool7_seed_gates[idx][0];
            g1 = cb->bool7_seed_gates[idx][1];
            g2 = cb->bool7_seed_gates[idx][2];
            g3 = cb->bool7_seed_gates[idx][3];
            g4 = cb->bool7_seed_gates[idx][4];
            ng = cb->bool7_seed_len[idx];
            permute_bool7_vars(g0, g1, g2, g3, g4, ng, warp_gid);
            init_nl = 52u;
        } else {
            gen_random_bool7(lrng, 7u, 8u, g0, g1, g2, g3, g4, ng);
        }
        uint64_t tt_lo = eval_bool7_half_lds(g0, g1, g2, g3, g4, ng, 0ULL, cb, g_lds.u.bl.wires[warp_id][lane]);
        uint64_t tt_hi = eval_bool7_half_lds(g0, g1, g2, g3, g4, ng, 0xFFFFFFFFFFFFFFFFULL, cb, g_lds.u.bl.wires[warp_id][lane]);
        uint64_t al = 0ULL, ah = 0ULL;
        uint32_t deg = 0u;
        mobius_anf_deg7(tt_lo, tt_hi, cb, al, ah, deg);
        uint32_t wt = (uint32_t)__builtin_popcountll(tt_lo) + (uint32_t)__builtin_popcountll(tt_hi);
        uint32_t bal = (wt == 64u) ? 1u : 0u;
        uint32_t rmc = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < ng; i++) {
            uint32_t op = (uint32_t)(get_b7_gate(g0, g1, g2, g3, g4, i) >> 13) & 7u;
            if (op == 0u || op == 2u || op == 3u) rmc += 1u;
        }
        slot->u.t2b7.pop_gates[idx][0] = g0;
        slot->u.t2b7.pop_gates[idx][1] = g1;
        slot->u.t2b7.pop_gates[idx][2] = g2;
        slot->u.t2b7.pop_gates[idx][3] = g3;
        slot->u.t2b7.pop_gates[idx][4] = g4;
        slot->u.t2b7.pop_meta[idx] = pack_b_meta(ng, rmc, deg, init_nl, bal) | (uint64_t)wt;
        slot->u.t2b7.pop_tt[idx][0] = tt_lo;
        slot->u.t2b7.pop_tt[idx][1] = tt_hi;
    }
}

DEV void step_track2_b7_warp(
    R5EtpWarpSlot* slot,
    uint32_t* quota_word,
    const R5EtpConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    if (lane == 0u) {
        g_lds.warp_red[warp_id][0] = slot->rng_state;
        g_lds.warp_red[warp_id][1] = 0ULL;              // evals
        g_lds.warp_red[warp_id][2] = 0ULL;              // hits
        g_lds.warp_red[warp_id][3] = slot->best_score;  // max_sc
        g_lds.warp_red[warp_id][4] = 0ULL;              // emitted_here
    }

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < cfg->inner_iters; it++) {
        uint64_t step_seed = 0ULL;
        if (lane == 0u) {
            uint64_t r = g_lds.warp_red[warp_id][0];
            step_seed = sm64_next(r);
            g_lds.warp_red[warp_id][0] = r;
        }
        step_seed = w32_bcast_u64(step_seed, 0u);
        uint64_t lrng = sm64_mix(step_seed ^ ((uint64_t)(lane + 1u) * 0x517CC1B727220A95ULL));

        uint32_t p_idx = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), 40u);
        uint64_t g0 = slot->u.t2b7.pop_gates[p_idx][0];
        uint64_t g1 = slot->u.t2b7.pop_gates[p_idx][1];
        uint64_t g2 = slot->u.t2b7.pop_gates[p_idx][2];
        uint64_t g3 = slot->u.t2b7.pop_gates[p_idx][3];
        uint64_t g4 = slot->u.t2b7.pop_gates[p_idx][4];
        uint32_t ng = (uint32_t)((slot->u.t2b7.pop_meta[p_idx] >> 56) & 0xFFULL);

        if (ng < 5u || ng > R5_MAX_BOOL7_GATES) {
            gen_random_bool7(lrng, 7u, 8u, g0, g1, g2, g3, g4, ng);
        } else {
            uint32_t mm = lane & 7u;
            if (mm == 7u) {
                gen_random_bool7(lrng, 7u, 8u, g0, g1, g2, g3, g4, ng);
            } else if (mm == 5u && ng > 5u) {
                ng -= 1u;
                set_b7_gate(g0, g1, g2, g3, g4, ng, 0u);
            } else if (mm == 3u && ng < R5_MAX_BOOL7_GATES) {
                // Linear-wrap (append XOR/XNOR with input/wire: preserves MC and NL, shifts balance/deg!)
                uint64_t r = sm64_next(lrng);
                uint32_t nw = 7u + ng;
                uint32_t op = ((r & 1ULL) == 0ULL) ? 1u : 4u;
                uint32_t u = nw - 1u;
                uint32_t v = (((r >> 1) & 1ULL) == 0ULL)
                           ? mod_u32_tiny((uint32_t)((r >> 8) & 0xFFu), 7u)
                           : mod_u32_small((uint32_t)((r >> 8) & 0xFFu), nw - 1u);
                set_b7_gate(g0, g1, g2, g3, g4, ng, make_b_gate(op, u, v));
                ng += 1u;
            } else if (mm == 6u && ng < R5_MAX_BOOL7_GATES) {
                // Append gate (up to s = 18!)
                uint64_t r = sm64_next(lrng);
                uint32_t nw = 7u + ng;
                uint32_t op = pick_low_mc_op((uint32_t)(r & 7ULL));
                uint32_t u = nw - 1u;
                uint32_t v = mod_u32_small((uint32_t)((r >> 8) & 0xFFu), nw - 1u);
                set_b7_gate(g0, g1, g2, g3, g4, ng, make_b_gate(op, u, v));
                ng += 1u;
            } else if (mm == 4u) {
                // Linearize a random gate (XOR/XNOR) to aggressively hunt MC = 4, 5 at NL = 56!
                uint32_t gi = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), ng);
                uint16_t pk = get_b7_gate(g0, g1, g2, g3, g4, gi);
                uint32_t u = (uint32_t)(pk >> 5) & 31u;
                uint32_t v = (uint32_t)pk & 31u;
                uint32_t nop = ((sm64_next(lrng) & 1ULL) == 0ULL) ? 1u : 4u;
                set_b7_gate(g0, g1, g2, g3, g4, gi, make_b_gate(nop, u, v));
            } else {
                uint32_t nmut = (mm == 2u) ? 2u : 1u;
                #pragma clang loop unroll(disable)
                for (uint32_t m = 0u; m < nmut; m++) {
                    uint64_t r = sm64_next(lrng);
                    uint32_t gi = mod_u32_small((uint32_t)(r & 0xFFu), ng);
                    uint32_t nw = 7u + gi;
                    uint32_t op = pick_low_mc_op((uint32_t)((r >> 8) & 7ULL));
                    uint32_t u = mod_u32_small((uint32_t)((r >> 16) & 0xFFu), nw);
                    uint32_t v = mod_u32_small((uint32_t)((r >> 24) & 0xFFu), nw - 1u);
                    if (v >= u) v += 1u;
                    set_b7_gate(g0, g1, g2, g3, g4, gi, make_b_gate(op, u, v));
                }
            }
        }

        uint64_t tt_lo = eval_bool7_half_lds(g0, g1, g2, g3, g4, ng, 0ULL, cb, g_lds.u.bl.wires[warp_id][lane]);
        uint64_t tt_hi = eval_bool7_half_lds(g0, g1, g2, g3, g4, ng, 0xFFFFFFFFFFFFFFFFULL, cb, g_lds.u.bl.wires[warp_id][lane]);

        // Stage candidate gates + ng into LDS to keep VGPRs <= 96!
        g_lds.u.bl.wires[warp_id][lane][0] = g0;
        g_lds.u.bl.wires[warp_id][lane][1] = g1;
        g_lds.u.bl.wires[warp_id][lane][2] = g2;
        g_lds.u.bl.wires[warp_id][lane][3] = g3;
        g_lds.u.bl.wires[warp_id][lane][4] = g4;
        g_lds.u.bl.wires[warp_id][lane][5] = (uint64_t)ng;

        uint32_t raw_mc = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < ng; i++) {
            uint32_t op = (uint32_t)(get_b7_gate(g0, g1, g2, g3, g4, i) >> 13) & 7u;
            if (op == 0u || op == 2u || op == 3u) raw_mc += 1u;
        }

        uint64_t al = 0ULL, ah = 0ULL;
        uint32_t deg = 0u;
        mobius_anf_deg7(tt_lo, tt_hi, cb, al, ah, deg);
        uint32_t wt = (uint32_t)__builtin_popcountll(tt_lo) + (uint32_t)__builtin_popcountll(tt_hi);
        uint32_t d_bal = (wt >= 64u) ? (wt - 64u) : (64u - wt);
        uint32_t d_near = (d_bal >= 8u) ? (d_bal - 8u) : (8u - d_bal);
        uint32_t anf_pop = (uint32_t)__builtin_popcountll(al) + (uint32_t)__builtin_popcountll(ah);

        // 3 targeted Wave32 probes:
        //   0: balanced deg=5,6 push (d_bal==0, deg>=5, low mc)
        //   1: low-MC push (mc<=5, deg>=4, near-bent/balanced)
        //   2: high-degree push (deg>=6, low mc)
        uint32_t sc_bal = (deg >= 4u ? (7u - deg) * 24u : 260u) + d_bal * 14u + raw_mc * 6u + ng + ((anf_pop < 12u) ? 40u : 0u);
        uint32_t sc_mc  = (deg >= 4u ? (7u - deg) * 14u : 260u) + d_near * 8u + raw_mc * 14u + ng + ((anf_pop < 10u) ? 40u : 0u);
        uint32_t sc_hi  = (deg >= 5u ? (7u - deg) * 40u : 300u) + d_bal * 8u  + raw_mc * 8u + ng;

        uint64_t wk_tmp = 0ULL;
        uint32_t wl0 = 0u, wl1 = 0u, wl2 = 0u;
        w32_argmin_u64(((uint64_t)sc_bal << 32) | (sm64_next(lrng) & 0xFFFFFFFFULL), lane, wk_tmp, wl0);
        w32_argmin_u64(((uint64_t)sc_mc  << 32) | (sm64_next(lrng) & 0xFFFFFFFFULL), lane, wk_tmp, wl1);
        w32_argmin_u64(((uint64_t)sc_hi  << 32) | (sm64_next(lrng) & 0xFFFFFFFFULL), lane, wk_tmp, wl2);
        uint32_t wl_pack = wl0 | (wl1 << 8) | (wl2 << 16);
        if (lane == 0u) g_lds.warp_red[warp_id][1] += 32ULL;

        #pragma clang loop unroll(disable)
        for (uint32_t pr = 0u; pr < 3u; pr++) {
            uint32_t wl = (wl_pack >> (pr << 3)) & 0xFFu;
            if (pr == 1u && wl == (wl_pack & 0xFFu)) continue;
            if (pr == 2u && (wl == (wl_pack & 0xFFu) || wl == ((wl_pack >> 8) & 0xFFu))) continue;
            uint64_t w_lo = w32_bcast_u64(tt_lo, wl);
            uint64_t w_hi = w32_bcast_u64(tt_hi, wl);
            uint32_t w_max = 0u, nl = 0u, ac_max = 0u;
            w32_fwht_ac128(w_lo, w_hi, lane, w_max, nl, ac_max);
            if (lane == 0u) g_lds.warp_red[warp_id][1] += 1ULL;

            if (lane == 0u) {
                uint64_t* wg = g_lds.u.bl.wires[warp_id][wl];
                uint64_t* pg = &g_lds.u.bl.wires[warp_id][0][6];
                uint32_t cng = (uint32_t)wg[5];
                uint32_t ps = 0u, pmc = 0u;
                prune_bool7_lds(wg, cng, pg, ps, pmc);

                uint64_t pal = 0ULL, pah = 0ULL;
                uint32_t p_deg = 0u;
                mobius_anf_deg7(w_lo, w_hi, cb, pal, pah, p_deg);
                uint32_t p_wt = (uint32_t)__builtin_popcountll(w_lo) + (uint32_t)__builtin_popcountll(w_hi);
                uint32_t p_bal = (p_wt == 64u) ? 1u : 0u;

                if (ps >= 1u && ps <= R5_MAX_BOOL7_GATES && p_deg >= 3u && p_deg <= 7u) {
                    uint64_t r0 = g_lds.warp_red[warp_id][0];
                    uint32_t t_a = mod_u32_small((uint32_t)(sm64_next(r0) & 0xFFu), 40u);
                    g_lds.warp_red[warp_id][0] = r0;
                    uint64_t old_m = slot->u.t2b7.pop_meta[t_a];
                    uint32_t old_nl  = (uint32_t)((old_m >> 48) & 0xFFULL);
                    uint32_t old_deg = (uint32_t)((old_m >> 40) & 0xFFULL);
                    uint32_t old_mc  = (uint32_t)((old_m >> 33) & 0x7FULL);
                    uint32_t old_bal = (uint32_t)((old_m >> 32) & 1ULL);
                    uint32_t old_s   = (uint32_t)((old_m >> 56) & 0xFFULL);
                    int32_t new_fit = (int32_t)(nl * 24u + p_deg * 18u + p_bal * 32u) - (int32_t)(pmc * 14u + ps * 2u + (ac_max >> 3));
                    int32_t old_fit = (int32_t)(old_nl * 24u + old_deg * 18u + old_bal * 32u) - (int32_t)(old_mc * 14u + old_s * 2u);
                    if (new_fit >= old_fit || old_nl == 0u) {
                        slot->u.t2b7.pop_gates[t_a][0] = pg[0];
                        slot->u.t2b7.pop_gates[t_a][1] = pg[1];
                        slot->u.t2b7.pop_gates[t_a][2] = pg[2];
                        slot->u.t2b7.pop_gates[t_a][3] = pg[3];
                        slot->u.t2b7.pop_gates[t_a][4] = pg[4];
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
                        uint16_t s_key  = (uint16_t)((ps << 8) | (pmc_q << 4) | ac_q);
                        uint16_t mc_key = (uint16_t)((pmc << 8) | (ps_q << 4) | ac_q);
                        uint32_t beat_s  = (s_key  < slot->u.t2b7.pareto_s[p_bal][di][ni]) ? 1u : 0u;
                        uint32_t beat_mc = (mc_key < slot->u.t2b7.pareto_mc[p_bal][di][ni]) ? 1u : 0u;
                        if (beat_s != 0u)  slot->u.t2b7.pareto_s[p_bal][di][ni] = s_key;
                        if (beat_mc != 0u) slot->u.t2b7.pareto_mc[p_bal][di][ni] = mc_key;

                        if (beat_s != 0u || beat_mc != 0u) {
                            slot->aux_a += 1ULL;
                            bool elite = (nl >= 54u && p_deg >= 4u)
                                      || (p_bal == 1u && p_deg >= 5u && nl >= 50u)
                                      || (p_deg >= 6u && nl >= 50u)
                                      || (nl >= 52u && pmc <= 4u && p_deg >= 4u);
                            if (elite) {
                                g_lds.warp_red[warp_id][2] += 1ULL;
                                uint64_t sig_lo = sm64_mix(0x424F4F4C37350000ULL ^ w_lo ^ sm64_mix(w_hi) ^ ((uint64_t)ps << 8) ^ ((uint64_t)pmc << 16));
                                uint64_t sig_hi = sm64_mix(pal ^ sm64_mix(pah) ^ ((uint64_t)nl << 24) ^ ((uint64_t)p_deg << 32) ^ ((uint64_t)ac_max << 40));
                                int64_t sc = ((int64_t)(nl * 120u + p_deg * 36u + p_bal * 80u) - (int64_t)(pmc * 28u + ps * 6u)) * 65536LL - (int64_t)(ac_max * 128u);
                                if (sc > 0LL && (uint64_t)sc > g_lds.warp_red[warp_id][3]) g_lds.warp_red[warp_id][3] = (uint64_t)sc;
                                if (g_lds.warp_red[warp_id][4] == 0ULL && check_and_mark_seen(slot, sig_lo)) {
                                    uint32_t out_i = claim_bucket_slot(quota_word, &stats->records_emitted, cfg, 3u);
                                    if (out_i < cfg->max_out_records) {
                                        R2CandidateRecord* rec = &out_records[out_i];
                                        rec->seed_u64 = cfg->seed_u64;
                                        rec->batch_seq = cfg->batch_seq;
                                        rec->work_id = (warp_gid << 20) | ((uint64_t)it << 2) | (uint64_t)pr;
                                        rec->hunt_id = R5_HUNT_ID_ETP;
                                        rec->kind_id = R5_KIND_BOOL7_PARETO;
                                        rec->score_q16 = sc;
                                        rec->secondary_metric = (int64_t)(((uint64_t)nl << 40) | ((uint64_t)p_deg << 32) | ((uint64_t)p_bal << 24) | ((uint64_t)ps << 16) | ((uint64_t)pmc << 8) | (uint64_t)ac_max);
                                        rec->sig_lo = sig_lo;
                                        rec->sig_hi = sig_hi;
                                        rec->payload_u64[0] = (uint64_t)ps | ((uint64_t)pmc << 8) | ((uint64_t)p_deg << 16) | ((uint64_t)nl << 24)
                                                            | ((uint64_t)w_max << 32) | ((uint64_t)ac_max << 40) | ((uint64_t)p_wt << 48) | ((uint64_t)p_bal << 56);
                                        rec->payload_u64[1] = w_lo;
                                        rec->payload_u64[2] = pal;
                                        rec->payload_u64[3] = (uint64_t)beat_s | ((uint64_t)beat_mc << 1)
                                                            | ((nl >= 56u) ? 4ULL : 0ULL)
                                                            | ((p_bal == 1u && p_deg >= 5u && nl >= 52u) ? 8ULL : 0ULL)
                                                            | (7ULL << 16) | (5ULL << 24);
                                        rec->payload_u64[4] = pg[0];
                                        rec->payload_u64[5] = pg[1];
                                        rec->payload_u64[6] = pg[2];
                                        rec->payload_u64[7] = pg[3];
                                        rec->payload_u64[8] = w_hi;
                                        rec->payload_u64[9] = pah;
                                        rec->payload_u64[10] = pg[4] & 0x00000000FFFFFFFFULL;
                                        #pragma clang loop unroll(disable)
                                        for (uint32_t k = 11u; k < 24u; k++) rec->payload_u64[k] = 0ULL;
                                        g_lds.warp_red[warp_id][4] = 1ULL;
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
        uint64_t rng = g_lds.warp_red[warp_id][0];
        uint64_t evals = g_lds.warp_red[warp_id][1];
        uint64_t hits = g_lds.warp_red[warp_id][2];
        uint64_t max_sc = g_lds.warp_red[warp_id][3];
        uint64_t emitted_here = g_lds.warp_red[warp_id][4];
        slot->rng_state = rng;
        slot->step_counter += (uint64_t)cfg->inner_iters;
        slot->best_score = max_sc;
        g_lds.warp_red[warp_id][0] = evals;
        g_lds.warp_red[warp_id][1] = hits;
        g_lds.warp_red[warp_id][2] = sm64_mix(rng ^ slot->aux_a ^ slot->u.t2b7.pop_tt[0][0] ^ slot->u.t2b7.pop_tt[0][1]);
        g_lds.warp_red[warp_id][3] = sm64_mix(max_sc ^ slot->aux_b ^ warp_gid);
        g_lds.warp_red[warp_id][4] = max_sc;
        g_lds.warp_red[warp_id][5] = emitted_here;
        g_lds.warp_red[warp_id][6] = 0ULL;
    }
}

// ============================================================================
// SUB-TRACK 3 (`kind_id = 3`): 4 Hard Crypto/ISA BV Targets (`s <= 14`, 14-Bit)
//   0: popcount8 (W=32,in=8), 1: bitrev8 (W=8,in=8),
//   2: sbox4_present_bit1 (W=8,in=4), 3: aes_xtime8 (W=8,in=8)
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

DEV uint32_t get_bv14_inst(uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3, uint32_t idx) {
    uint32_t sh = (idx & 3u) * 14u;
    uint64_t v = ((idx < 4u) ? (w0 >> sh) : 0ULL)
               | ((idx >= 4u && idx < 8u) ? (w1 >> sh) : 0ULL)
               | ((idx >= 8u && idx < 12u) ? (w2 >> sh) : 0ULL)
               | ((idx >= 12u) ? (w3 >> sh) : 0ULL);
    return (uint32_t)(v & 0x3FFFULL);
}

DEV void set_bv14_inst(uint64_t& w0, uint64_t& w1, uint64_t& w2, uint64_t& w3, uint32_t idx, uint32_t c14) {
    uint32_t sh = (idx & 3u) * 14u;
    uint64_t val = (uint64_t)(c14 & 0x3FFFu);
    uint64_t k0 = (idx < 4u) ? 0x3FFFULL : 0ULL;
    w0 = (w0 & ~(k0 << sh)) | ((val & k0) << sh);
    uint64_t k1 = (idx >= 4u && idx < 8u) ? 0x3FFFULL : 0ULL;
    w1 = (w1 & ~(k1 << sh)) | ((val & k1) << sh);
    uint64_t k2 = (idx >= 8u && idx < 12u) ? 0x3FFFULL : 0ULL;
    w2 = (w2 & ~(k2 << sh)) | ((val & k2) << sh);
    uint64_t k3 = (idx >= 12u) ? 0x3FFFULL : 0ULL;
    w3 = (w3 & ~(k3 << sh)) | ((val & k3) << sh);
}

DEV uint32_t bv_is_carry_op(uint32_t op) { return (op <= 2u) ? 1u : 0u; }
DEV uint32_t bv_is_comm_op(uint32_t op)  { return (op == 0u || op == 2u || op == 3u || op == 4u || op == 5u || op == 9u) ? 1u : 0u; }
DEV uint32_t bv_is_unary_or_shift(uint32_t op) { return (op == 6u || op == 7u || op == 8u) ? 1u : 0u; }

DEV uint64_t bv14_read_wire(uint32_t idx, uint64_t vx, uint64_t out_mask, const uint64_t* wires14) {
    if (idx == 0u) return vx;
    if (idx == 1u) return 0ULL;
    if (idx == 2u) return 1ULL & out_mask;
    if (idx == 3u) return 0x55ULL & out_mask;
    if (idx == 4u) return 0x33ULL & out_mask;
    if (idx == 5u) return 0x0FULL & out_mask;
    if (idx == 6u) return 0x01010101ULL & out_mask;
    return wires14[idx - R5_BV_N_INPUT_WIRES];
}

DEV uint64_t eval_bv14_lds(
    uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3, uint32_t len,
    uint64_t vx, uint32_t width, uint64_t out_mask, uint64_t* wires14
) {
    uint64_t last = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < len; i++) {
        uint32_t c14 = get_bv14_inst(w0, w1, w2, w3, i);
        uint32_t op = (c14 >> 10) & 15u;
        uint32_t u  = (c14 >> 5) & 31u;
        uint32_t v  = c14 & 31u;
        uint64_t a = bv14_read_wire(u, vx, out_mask, wires14);
        uint64_t b = (bv_is_unary_or_shift(op) == 0u) ? bv14_read_wire(v, vx, out_mask, wires14) : 0ULL;
        uint64_t res = 0ULL;
        if (op == 0u)      res = (a + b) & out_mask;
        else if (op == 1u) res = (a - b) & out_mask;
        else if (op == 2u) res = (a * b) & out_mask;
        else if (op == 3u) res = (a ^ b) & out_mask;
        else if (op == 4u) res = (a & b) & out_mask;
        else if (op == 5u) res = (a | b) & out_mask;
        else if (op == 6u) res = (~a) & out_mask;
        else if (op == 7u) {
            uint32_t sh = (v & 31u) + 1u;
            res = (sh < width) ? ((a << sh) & out_mask) : 0ULL;
        } else if (op == 8u) {
            uint32_t sh = (v & 31u) + 1u;
            res = (sh < width) ? (a >> sh) : 0ULL;
        } else {
            res = clmul64_lo(a, b) & out_mask;
        }
        wires14[i] = res;
        last = res;
    }
    return last;
}

DEV void prune_canon_bv14(
    uint64_t in_w0, uint64_t in_w1, uint64_t in_w2, uint64_t in_w3, uint32_t n_in, uint32_t tgt_id,
    uint64_t& out_w0, uint64_t& out_w1, uint64_t& out_w2, uint64_t& out_w3,
    uint32_t& out_len, uint32_t& out_carry, uint32_t& out_vm
) {
    if (n_in == 0u || n_in > R5_MAX_BV_INSTS) {
        out_w0 = 0ULL; out_w1 = 0ULL; out_w2 = 0ULL; out_w3 = 0ULL;
        out_len = 0u; out_carry = 0u; out_vm = 0u;
        return;
    }
    uint32_t live = 1u << (n_in - 1u);
    #pragma clang loop unroll(disable)
    for (int32_t i = (int32_t)n_in - 1; i >= 0; i--) {
        if ((live >> (uint32_t)i) & 1u) {
            uint32_t c14 = get_bv14_inst(in_w0, in_w1, in_w2, in_w3, (uint32_t)i);
            uint32_t op = (c14 >> 10) & 15u;
            uint32_t u  = (c14 >> 5) & 31u;
            uint32_t v  = c14 & 31u;
            if (u >= R5_BV_N_INPUT_WIRES && (u - R5_BV_N_INPUT_WIRES) < (uint32_t)i) live |= (1u << (u - R5_BV_N_INPUT_WIRES));
            if (bv_is_unary_or_shift(op) == 0u && v >= R5_BV_N_INPUT_WIRES && (v - R5_BV_N_INPUT_WIRES) < (uint32_t)i) live |= (1u << (v - R5_BV_N_INPUT_WIRES));
        }
    }
    uint64_t rlo = 0ULL | (1ULL << 5) | (2ULL << 10) | (3ULL << 15) | (4ULL << 20) | (5ULL << 25) | (6ULL << 30);
    uint64_t rhi = 0ULL;
    uint64_t nw0 = 0ULL, nw1 = 0ULL, nw2 = 0ULL, nw3 = 0ULL;
    uint32_t ol = 0u, hc = 0u, vm = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n_in; i++) {
        if ((live >> i) & 1u) {
            uint32_t c14 = get_bv14_inst(in_w0, in_w1, in_w2, in_w3, i);
            uint32_t op = (c14 >> 10) & 15u;
            uint32_t u  = (c14 >> 5) & 31u;
            uint32_t v  = c14 & 31u;
            uint32_t nu = (u < 12u) ? (uint32_t)((rlo >> (u * 5u)) & 31ULL) : (uint32_t)((rhi >> ((u - 12u) * 5u)) & 31ULL);
            uint32_t nv = 0u;
            if (op == 6u) {
                nv = 0u;
            } else if (op == 7u || op == 8u) {
                nv = v & 31u;
            } else {
                nv = (v < 12u) ? (uint32_t)((rlo >> (v * 5u)) & 31ULL) : (uint32_t)((rhi >> ((v - 12u) * 5u)) & 31ULL);
                if (bv_is_comm_op(op) != 0u && nu > nv) {
                    uint32_t t = nu; nu = nv; nv = t;
                }
            }
            if (bv_is_carry_op(op) != 0u) hc = 1u;
            if (nu == 0u) vm |= 1u;
            if (bv_is_unary_or_shift(op) == 0u && nv == 0u) vm |= 1u;
            uint32_t ow = R5_BV_N_INPUT_WIRES + i;
            uint32_t nw = R5_BV_N_INPUT_WIRES + ol;
            if (ow < 12u) rlo |= ((uint64_t)nw << (ow * 5u));
            else rhi |= ((uint64_t)nw << ((ow - 12u) * 5u));
            set_bv14_inst(nw0, nw1, nw2, nw3, ol, (op << 10) | (nu << 5) | nv);
            ol += 1u;
        }
    }
    nw0 |= ((uint64_t)ol << 56);
    nw1 |= ((uint64_t)(tgt_id & 0xFFu) << 56);
    nw2 |= ((uint64_t)hc << 56) | ((uint64_t)vm << 57);
    out_w0 = nw0;
    out_w1 = nw1;
    out_w2 = nw2;
    out_w3 = nw3 & 0x0FFFFFFFULL;
    out_len = ol;
    out_carry = hc;
    out_vm = vm;
}

DEV uint32_t pick_bv14_wire(uint32_t raw, uint32_t idx, uint32_t width) {
    // At W=8, wire 6 (0x01010101 & 0xFF == 1) duplicates wire 2; skip it for compact W=8 search!
    if (width <= 8u) {
        uint32_t k = mod_u32_small(raw, 6u + idx);
        return (k < 6u) ? k : (k + 1u);
    }
    return mod_u32_small(raw, R5_BV_N_INPUT_WIRES + idx);
}

DEV uint32_t gen_bv14_inst(uint64_t& rng, uint32_t idx, uint32_t width) {
    uint64_t r = sm64_next(rng);
    uint32_t op = mod_u32_small((uint32_t)(r & 0xFFu), 10u);
    uint32_t u = (idx > 0u && ((r >> 8) & 3ULL) == 0ULL)
               ? (R5_BV_N_INPUT_WIRES + idx - 1u)
               : pick_bv14_wire((uint32_t)((r >> 12) & 0xFFu), idx, width);
    uint32_t v = 0u;
    if (op == 6u) {
        v = 0u;
    } else if (op == 7u || op == 8u) {
        if (width <= 8u) {
            v = mod_u32_tiny((uint32_t)((r >> 24) & 0xFFu), 7u);
        } else {
            // Bias 50% toward SWAR power/nibble/byte shifts {1,2,4,8,16,24,28} -> v in {0,1,3,7,15,23,27}
            if (((r >> 23) & 1ULL) == 0ULL) {
                uint32_t sw = mod_u32_tiny((uint32_t)((r >> 24) & 0xFFu), 7u);
                v = (sw == 0u) ? 0u : ((sw == 1u) ? 1u : ((sw == 2u) ? 3u : ((sw == 3u) ? 7u : ((sw == 4u) ? 15u : ((sw == 5u) ? 23u : 27u)))));
            } else {
                v = mod_u32_small((uint32_t)((r >> 24) & 0xFFu), 31u);
            }
        }
    } else {
        v = pick_bv14_wire((uint32_t)((r >> 24) & 0xFFu), idx, width);
        if ((op == 1u || op == 3u || op == 4u || op == 5u) && v == u) {
            v = (u == 0u) ? 2u : 0u;
        }
    }
    return (op << 10) | (u << 5) | v;
}

DEV void gen_random_bv14(
    uint64_t& rng, uint32_t min_l, uint32_t max_l, uint32_t tgt_id, uint32_t width,
    uint64_t& w0, uint64_t& w1, uint64_t& w2, uint64_t& w3, uint32_t& out_len
) {
    w0 = 0ULL; w1 = 0ULL; w2 = 0ULL; w3 = 0ULL;
    uint32_t span = (max_l >= min_l) ? (max_l - min_l + 1u) : 1u;
    uint32_t n = min_l + mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), span);
    if (n > R5_MAX_BV_INSTS) n = R5_MAX_BV_INSTS;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n; i++) {
        set_bv14_inst(w0, w1, w2, w3, i, gen_bv14_inst(rng, i, width));
    }
    w0 |= ((uint64_t)n << 56);
    w1 |= ((uint64_t)(tgt_id & 0xFFu) << 56);
    out_len = n;
}

DEV void eval_bv14_fit16(
    uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3, uint32_t len, uint32_t tgt_id,
    const R5EtpConstBuf* cb, uint64_t* wires14,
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
        uint64_t tgt = cb->bv_target_out[tgt_id][t] & out_mask;
        uint64_t val = eval_bv14_lds(w0, w1, w2, w3, len, vx, width, out_mask, wires14);
        uint64_t diff = (val ^ tgt) & out_mask;
        if (diff == 0ULL) exact_last += 1u;
        else err_last += (uint32_t)__builtin_popcountll(diff);

        if (exact_mask != 0u) {
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < len; i++) {
                if (((exact_mask >> i) & 1u) != 0u && wires14[i] != tgt) {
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

DEV bool verify_bv14_target_64(
    uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3, uint32_t len, uint32_t tgt_id,
    const R5EtpConstBuf* cb, uint64_t* wires14, uint64_t& out_fp64
) {
    uint32_t width = (uint32_t)cb->bv_target_meta[tgt_id][0];
    uint64_t out_mask = cb->bv_target_meta[tgt_id][1];
    uint64_t in_mask = cb->bv_target_meta[tgt_id][2];
    uint64_t h = 0x5235425654475435ULL ^ ((uint64_t)tgt_id << 48);
    #pragma clang loop unroll(disable)
    for (uint32_t t = 0u; t < 64u; t++) {
        uint64_t vx = cb->bv_vecs[t][0] & in_mask & out_mask;
        uint64_t tgt = cb->bv_target_out[tgt_id][t] & out_mask;
        uint64_t val = eval_bv14_lds(w0, w1, w2, w3, len, vx, width, out_mask, wires14);
        if (val != tgt) return false;
        h = sm64_mix(h ^ val ^ ((uint64_t)t << 56));
    }
    out_fp64 = h;
    return true;
}

DEV void init_track3_warp(R5EtpWarpSlot* slot, const R5EtpConstBuf* cb, uint64_t seed_u64, uint64_t warp_gid, uint32_t warp_id, uint32_t lane) {
    uint64_t wrng = sm64_mix(seed_u64 ^ (warp_gid * 0x9E3779B97F4A7C15ULL) ^ 0x5235455450330005ULL);
    uint32_t tgt_id = (uint32_t)(warp_gid & 3ULL);
    uint32_t width = (uint32_t)cb->bv_target_meta[tgt_id][0];
    uint32_t init_max = (tgt_id <= 1u) ? 10u : 7u;

    if (lane == 0u) {
        slot->rng_state = wrng;
        slot->init_magic_kind = R5_ARENA_INIT_MAGIC_HI | (uint64_t)R5_KIND_BV_SUPEROPT;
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
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 4u; i++) slot->u.t3.best_w[i] = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 50u; i++) slot->u.t3.pad3[i] = 0ULL;
    }

    uint64_t lrng = sm64_mix(wrng ^ ((uint64_t)(lane + 1u) * 0xBF58476D1CE4E5B9ULL));
    #pragma clang loop unroll(disable)
    for (uint32_t p = 0u; p < 3u; p++) {
        uint32_t idx = lane + p * 32u;
        uint64_t rw0 = 0ULL, rw1 = 0ULL, rw2 = 0ULL, rw3 = 0ULL;
        uint32_t n = 0u;
        gen_random_bv14(lrng, 2u, init_max, tgt_id, width, rw0, rw1, rw2, rw3, n);
        uint32_t err16 = 0u, ex16 = 0u, plen = n;
        eval_bv14_fit16(rw0, rw1, rw2, rw3, n, tgt_id, cb, g_lds.u.bv.wires[warp_id][lane], err16, ex16, plen);
        uint32_t fkey = err16 * 32u + (16u - ex16) * 8u + plen;
        slot->u.t3.pop[idx].w0 = (rw0 & 0x00FFFFFFFFFFFFFFULL) | ((uint64_t)plen << 56);
        slot->u.t3.pop[idx].w1 = rw1;
        slot->u.t3.pop[idx].w2 = rw2;
        slot->u.t3.pop[idx].w3 = (rw3 & 0x0FFFFFFFULL) | ((uint64_t)fkey << 32);
    }
}

DEV void step_track3_warp(
    R5EtpWarpSlot* slot,
    uint32_t* quota_word,
    const R5EtpConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint64_t rng = w32_bcast_u64(slot->rng_state, 0u);
    uint32_t tgt_id = (uint32_t)__builtin_amdgcn_readfirstlane((int32_t)(warp_gid & 3ULL));
    uint32_t width = (uint32_t)cb->bv_target_meta[tgt_id][0];
    uint64_t in_mask = cb->bv_target_meta[tgt_id][2];
    uint32_t in_width = (in_mask == 0x0FULL) ? 4u : 8u;
    uint32_t fresh_max = (tgt_id <= 1u) ? 11u : 8u;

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

        uint64_t rw0 = 0ULL, rw1 = 0ULL, rw2 = 0ULL, rw3 = 0ULL;
        uint32_t rlen = 0u;

        if (lane < 6u) {
            gen_random_bv14(lrng, 2u, fresh_max, tgt_id, width, rw0, rw1, rw2, rw3, rlen);
        } else {
            uint32_t pool_base = ((lane & 1u) != 0u && lane < 22u) ? 48u : 0u;
            uint32_t best_pi = pool_base + mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), 48u);
            uint32_t best_pf = (uint32_t)(slot->u.t3.pop[best_pi].w3 >> 32);
            #pragma clang loop unroll(disable)
            for (uint32_t tc = 0u; tc < 2u; tc++) {
                uint32_t pi = pool_base + mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), 48u);
                uint32_t pf = (uint32_t)(slot->u.t3.pop[pi].w3 >> 32);
                if (pf < best_pf) { best_pf = pf; best_pi = pi; }
            }
            rw0 = slot->u.t3.pop[best_pi].w0;
            rw1 = slot->u.t3.pop[best_pi].w1;
            rw2 = slot->u.t3.pop[best_pi].w2 & 0x00FFFFFFFFFFFFFFULL;
            rw3 = slot->u.t3.pop[best_pi].w3 & 0x0FFFFFFFULL;
            rlen = (uint32_t)((rw0 >> 56) & 0xFFULL);
            if (rlen < 2u || rlen > R5_MAX_BV_INSTS) {
                gen_random_bv14(lrng, 2u, fresh_max, tgt_id, width, rw0, rw1, rw2, rw3, rlen);
            } else if (lane < 22u) {
                uint32_t nmut = (lane < 16u) ? 1u : 2u;
                #pragma clang loop unroll(disable)
                for (uint32_t m = 0u; m < nmut; m++) {
                    uint32_t gi = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), rlen);
                    set_bv14_inst(rw0, rw1, rw2, rw3, gi, gen_bv14_inst(lrng, gi, width));
                }
            } else if (lane < 27u) {
                uint32_t add_k = 1u + (uint32_t)(sm64_next(lrng) & 1ULL);
                if (rlen + add_k > R5_MAX_BV_INSTS) add_k = R5_MAX_BV_INSTS - rlen;
                if (add_k == 0u) {
                    uint32_t gi = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), rlen);
                    set_bv14_inst(rw0, rw1, rw2, rw3, gi, gen_bv14_inst(lrng, gi, width));
                } else {
                    #pragma clang loop unroll(disable)
                    for (uint32_t a = 0u; a < add_k; a++) {
                        uint32_t idx = rlen + a;
                        uint32_t inst = gen_bv14_inst(lrng, idx, width);
                        if ((sm64_next(lrng) & 1ULL) == 0ULL) {
                            uint32_t op = (inst >> 10) & 15u;
                            uint32_t v  = inst & 31u;
                            uint32_t u_prev = R5_BV_N_INPUT_WIRES + idx - 1u;
                            if ((op == 1u || op == 3u || op == 4u || op == 5u) && v == u_prev) v = 0u;
                            inst = (op << 10) | (u_prev << 5) | v;
                        }
                        set_bv14_inst(rw0, rw1, rw2, rw3, idx, inst);
                    }
                    rlen += add_k;
                }
            } else {
                if (rlen > 2u) {
                    uint32_t drop_i = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), rlen);
                    uint32_t drop_inst = get_bv14_inst(rw0, rw1, rw2, rw3, drop_i);
                    uint32_t repl_w = (drop_inst >> 5) & 31u;
                    uint32_t drop_w = R5_BV_N_INPUT_WIRES + drop_i;
                    uint64_t sw0 = 0ULL, sw1 = 0ULL, sw2 = 0ULL, sw3 = 0ULL;
                    uint32_t out_i = 0u;
                    #pragma clang loop unroll(disable)
                    for (uint32_t i = 0u; i < rlen; i++) {
                        if (i == drop_i) continue;
                        uint32_t c14 = get_bv14_inst(rw0, rw1, rw2, rw3, i);
                        uint32_t op = (c14 >> 10) & 15u;
                        uint32_t u  = (c14 >> 5) & 31u;
                        uint32_t v  = c14 & 31u;
                        if (u == drop_w) u = repl_w;
                        else if (u > drop_w) u -= 1u;
                        if (bv_is_unary_or_shift(op) == 0u) {
                            if (v == drop_w) v = repl_w;
                            else if (v > drop_w) v -= 1u;
                        }
                        set_bv14_inst(sw0, sw1, sw2, sw3, out_i, (op << 10) | (u << 5) | v);
                        out_i += 1u;
                    }
                    rw0 = sw0; rw1 = sw1; rw2 = sw2; rw3 = sw3;
                    rlen = out_i;
                    if ((sm64_next(lrng) & 1ULL) == 0ULL) {
                        uint32_t gi = mod_u32_small((uint32_t)(sm64_next(lrng) & 0xFFu), rlen);
                        set_bv14_inst(rw0, rw1, rw2, rw3, gi, gen_bv14_inst(lrng, gi, width));
                    }
                } else {
                    gen_random_bv14(lrng, 2u, 6u, tgt_id, width, rw0, rw1, rw2, rw3, rlen);
                }
            }
            rw0 = (rw0 & 0x00FFFFFFFFFFFFFFULL) | ((uint64_t)rlen << 56);
            rw1 = (rw1 & 0x00FFFFFFFFFFFFFFULL) | ((uint64_t)(tgt_id & 0xFFu) << 56);
        }

        uint32_t err16 = 0u, ex16 = 0u, plen = rlen;
        eval_bv14_fit16(rw0, rw1, rw2, rw3, rlen, tgt_id, cb, g_lds.u.bv.wires[warp_id][lane], err16, ex16, plen);
        evals += 512ULL;

        rw0 = (rw0 & 0x00FFFFFFFFFFFFFFULL) | ((uint64_t)plen << 56);
        rw2 = rw2 & 0x00FFFFFFFFFFFFFFULL;
        rw3 = rw3 & 0x0FFFFFFFULL;
        rlen = plen;
        uint32_t exact64_ok = 0u;
        uint32_t my_v64 = 0u;
        uint64_t dig64 = 0ULL;

        if (err16 == 0u) {
            uint64_t pw0 = 0ULL, pw1 = 0ULL, pw2 = 0ULL, pw3 = 0ULL;
            uint32_t pl = 0u, pc = 0u, pvm = 0u;
            prune_canon_bv14(rw0, rw1, rw2, rw3, plen, tgt_id, pw0, pw1, pw2, pw3, pl, pc, pvm);
            if (pl >= 1u && pl <= R5_MAX_BV_INSTS) {
                rw0 = pw0; rw1 = pw1; rw2 = pw2; rw3 = pw3; rlen = pl;
                my_v64 = 64u;
                if (verify_bv14_target_64(rw0, rw1, rw2, rw3, rlen, tgt_id, cb, g_lds.u.bv.wires[warp_id][lane], dig64)) {
                    exact64_ok = 1u;
                }
            }
        }
        evals += (uint64_t)w32_sum_u32(my_v64, lane);

        uint32_t fkey = err16 * 32u + (16u - ex16) * 8u + rlen;
        g_lds.u.bv.wires[warp_id][lane][0] = rw0;
        g_lds.u.bv.wires[warp_id][lane][1] = rw1;
        g_lds.u.bv.wires[warp_id][lane][2] = rw2;
        g_lds.u.bv.wires[warp_id][lane][3] = rw3;
        g_lds.u.bv.wires[warp_id][lane][4] = dig64;
        g_lds.u.bv.wires[warp_id][lane][5] = ((uint64_t)fkey << 32) | (uint64_t)err16;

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
            uint32_t ferr = (uint32_t)(f_st[5] & 0xFFFFFFFFULL);
            uint32_t dfkey = (uint32_t)(d_st[5] >> 32);

            uint32_t fkey_win = (uint32_t)(win_fit_key >> 32);
            uint32_t r1 = mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), 48u);
            uint32_t r2 = mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), 48u);
            uint32_t f1 = (uint32_t)(slot->u.t3.pop[r1].w3 >> 32);
            uint32_t f2 = (uint32_t)(slot->u.t3.pop[r2].w3 >> 32);
            uint32_t rep = (f1 >= f2) ? r1 : r2;
            uint32_t rep_f = (f1 >= f2) ? f1 : f2;
            if (fkey_win <= rep_f) {
                slot->u.t3.pop[rep].w0 = f_st[0];
                slot->u.t3.pop[rep].w1 = f_st[1];
                slot->u.t3.pop[rep].w2 = f_st[2];
                slot->u.t3.pop[rep].w3 = (f_st[3] & 0x0FFFFFFFULL) | ((uint64_t)fkey_win << 32);
                slot->aux_a += 1ULL;
            }
            if (ferr < slot->u.t3.best_err_bits) slot->u.t3.best_err_bits = ferr;

            uint32_t dslot = 48u + mod_u32_small((uint32_t)(sm64_next(rng) & 0xFFu), 48u);
            slot->u.t3.pop[dslot].w0 = d_st[0];
            slot->u.t3.pop[dslot].w1 = d_st[1];
            slot->u.t3.pop[dslot].w2 = d_st[2];
            slot->u.t3.pop[dslot].w3 = (d_st[3] & 0x0FFFFFFFULL) | ((uint64_t)dfkey << 32);

            if (win_ex_key != 0xFFFFFFFFFFFFFFFFULL) {
                uint64_t* e_st = g_lds.u.bv.wires[warp_id][win_ex_lane];
                uint64_t ex_w0 = e_st[0];
                uint64_t ex_w1 = e_st[1];
                uint64_t ex_w2 = e_st[2];
                uint64_t ex_w3 = e_st[3] & 0x0FFFFFFFULL;
                uint64_t ex_dig = e_st[4];
                uint32_t win_s = (uint32_t)(win_ex_key >> 32);
                uint32_t win_carry = (uint32_t)((ex_w2 >> 56) & 1ULL);
                uint32_t win_vm = (uint32_t)((ex_w2 >> 57) & 3ULL);
                hits += 1ULL;
                slot->aux_b += 1ULL;

                uint32_t es = (uint32_t)(slot->aux_b & 3ULL);
                slot->u.t3.pop[es].w0 = ex_w0;
                slot->u.t3.pop[es].w1 = ex_w1;
                slot->u.t3.pop[es].w2 = ex_w2;
                slot->u.t3.pop[es].w3 = ex_w3 | ((uint64_t)win_s << 32);

                uint64_t sc = ((uint64_t)(24u - win_s) * 1000ULL + (uint64_t)(width * 10u)) << 16;
                if (sc > max_sc) max_sc = sc;

                if (win_s < slot->u.t3.best_exact_s) {
                    slot->u.t3.best_exact_s = win_s;
                    slot->u.t3.best_w[0] = ex_w0;
                    slot->u.t3.best_w[1] = ex_w1;
                    slot->u.t3.best_w[2] = ex_w2;
                    slot->u.t3.best_w[3] = ex_w3;

                    uint64_t sig_lo = sm64_mix(0x4256544754353500ULL ^ ((uint64_t)tgt_id << 40) ^ ((uint64_t)win_s << 32) ^ ex_w0 ^ sm64_mix(ex_w1));
                    uint64_t sig_hi = sm64_mix(ex_dig ^ ex_w2 ^ ex_w3 ^ ((uint64_t)tgt_id << 24));
                    if (emitted_here == 0u && check_and_mark_seen(slot, sig_lo)) {
                        uint32_t out_i = claim_bucket_slot(quota_word, &stats->records_emitted, cfg, 4u);
                        if (out_i < cfg->max_out_records) {
                            R2CandidateRecord* rec = &out_records[out_i];
                            rec->seed_u64 = cfg->seed_u64;
                            rec->batch_seq = cfg->batch_seq;
                            rec->work_id = (warp_gid << 20) | (uint64_t)it;
                            rec->hunt_id = R5_HUNT_ID_ETP;
                            rec->kind_id = R5_KIND_BV_SUPEROPT;
                            rec->score_q16 = (int64_t)sc;
                            rec->secondary_metric = (int64_t)(((uint64_t)tgt_id << 32) | ((uint64_t)win_s << 16) | ((uint64_t)width << 8) | (uint64_t)win_carry);
                            rec->sig_lo = sig_lo;
                            rec->sig_hi = sig_hi;
                            rec->payload_u64[0] = (uint64_t)tgt_id | ((uint64_t)win_s << 8) | ((uint64_t)width << 16)
                                                | ((uint64_t)in_width << 24) | ((uint64_t)win_carry << 32) | ((uint64_t)win_vm << 40)
                                                | (5ULL << 56);
                            rec->payload_u64[1] = ex_w0;
                            rec->payload_u64[2] = ex_w1;
                            rec->payload_u64[3] = ex_w2;
                            rec->payload_u64[4] = ex_w3;
                            rec->payload_u64[5] = ex_dig;
                            #pragma clang loop unroll(disable)
                            for (uint32_t k = 6u; k < 24u; k++) rec->payload_u64[k] = 0ULL;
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

    const R5EtpConstBuf* cb = reinterpret_cast<const R5EtpConstBuf*>(const_buf);
    R5EtpWarpSlot* arena = reinterpret_cast<R5EtpWarpSlot*>(state_arena);
    R5EtpWarpSlot* slot = &arena[warp_gid];

    uint32_t kind = wgid_to_kind(wgid);
    if (kind == R5_KIND_EQ_THEORY) {
        init_track1_warp(slot, cb, cfg->seed_u64, warp_gid, lane);
    } else if (kind == R5_KIND_BOOL7_PARETO) {
        init_track2_b7_warp(slot, cb, cfg->seed_u64, warp_gid, warp_id, lane);
    } else {
        init_track3_warp(slot, cb, cfg->seed_u64, warp_gid, warp_id, lane);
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

    const R5EtpConstBuf* cb = reinterpret_cast<const R5EtpConstBuf*>(const_buf);
    R5EtpWarpSlot* arena = reinterpret_cast<R5EtpWarpSlot*>(state_arena);
    R5EtpWarpSlot* slot = &arena[warp_gid];
    uint32_t* quota_word = reinterpret_cast<uint32_t*>(&arena[0].u.raw[439]);

    uint32_t kind = wgid_to_kind(wgid);
    if (kind == R5_KIND_EQ_THEORY) {
        step_track1_warp(slot, quota_word, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
    } else if (kind == R5_KIND_BOOL7_PARETO) {
        step_track2_b7_warp(slot, quota_word, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
    } else {
        step_track3_warp(slot, quota_word, cb, cfg, stats, out_records, warp_gid, warp_id, lane);
    }

    reduce_warps_to_stats(lid, n_warps, stats);
}
