// ============================================================================
// Round-5 Slot-1 Dedicated Multi-Basis AES (<=107G/32A) & Cryptographic S-Box
// World-Record Harvester (`hunts_r5/sbox_wr/r5_sbox_wr.hip`)
// ============================================================================
// ABI: Frozen `R2_ABI_V1` (`hunts_r2/native/r2_abi.h`), Slot 1, `hunt_id = 2`.
// Target: AMD Radeon RX 7900 XTX (`gfx1100`, Wave32).
//
// 100% Dedicated S-Box Architecture (65% Multi-Basis AES + 35% 4/6-Bit S-Boxes):
//   * Multi-Basis AES Linear-SLP Minimizer (`kind_id = 1, cidx = 0, sub = 0`, 50%):
//       Sweeps ALL 64 mathematically distinct, exact-verified `GL(8, 2)` tower-field
//       bases `(W, Z, nu, Y, c_gauge, d_gauge)` (`b = 0..63`, `b = 0` = Boyar-Peralta
//       canonical basis, `b = 1..15` = top lowest-gate multiplicative-gauge bases).
//       Upgraded 32-lane exhaustive pair-scan with 8 algorithm modes (BP, RNBP, A1, A2,
//       Paar cancellation, XZLBZ norm+d2, d=2 bridge priority, perturbed RNBP),
//       exact 64-bit `rep[ti]` tracking, bloom-accelerated exact `d=0/1/2` checks,
//       and persistent per-warp `(basis_id, best_u, best_d, best_b)` tracking!
//   * Multi-Seed AES Full-Circuit Cross-Boundary Rewrite (`kind_id = 1, cidx = 0, sub = 1`, 15%):
//       Seeded directly from global-best verified AES circuits (`seed 0` <= 107G/32A,
//       `seed 1` runner-up distinct basis). 32-lane parallel 2-gate XOR/XNOR tree
//       re-association + 2-gate polarity-push/XNOR-cancel + operand substitution,
//       4x2-input bit-sliced screening, exact 256/256 ballot verify, persistent
//       multi-batch arena state, self-contained `mode_tag = 4` (<= 40 diffs) packing!
//   * 4-Bit Cryptographic S-Boxes (`kind_id = 2, cidx = 1, sub = 0..3`, 20%):
//       Seeded from Campaign 4A champions: SKINNY-4 (13G/4A -> hunting 12G/4A),
//       PRESENT (15G/4A -> hunting 14G/4A), PRINCE (21G/5A -> <= 19G/5A),
//       GF16-INV (19G/5A -> <= 17G/5A or 16G/4A). Dual Pareto warps (even: AND-first,
//       odd: gate-first), 32-lane steepest-descent + 2-gate peephole/re-association!
//   * 6-Bit GF64-INV & Hard Symmetrics (`kind_id = 3, cidx = 2, sub = 0..4`, 15%):
//       Seeded from improved multi-gauge GF64-INV (<= 69G/21A -> <= 68G/21A),
//       EXACT_3_6 (13G/3A), TH_3_6 dual Pareto seeds (16G/5A & 17G/4A), MOD3_0_6 (16G/4A).
//
// Pure-Silicon Hard Laws: ZERO FP/BF16, ZERO `v_div`, ZERO scratch spills,
// `VGPR <= 96`, `LDS = 14,848 B <= 16,384 B` (16 waves/SIMD max occupancy!),
// 100% bit-exact deterministic CPU replay (`replay_r5_sbox.py`).
// ============================================================================

#include "../../hunts_r2/native/r2_abi.h"

#define DEV static inline __attribute__((device))
#define DEV_INLINE static inline __attribute__((device, always_inline))
#define SHARED __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(64, 256)))

// ----------------------------------------------------------------------------
// Constant Buffer Layout (`17,280 B` exact, version 1, matches build_const)
// ----------------------------------------------------------------------------

static constexpr uint64_t R5_SBOX_CONST_MAGIC       = 0x523553424F584301ULL;
static constexpr uint32_t R5_SBOX_CONST_VERSION     = 1u;
static constexpr uint64_t R5_SBOX_CONST_TOTAL_BYTES = 17280ULL;

static constexpr uint32_t R5_HUNT_ID_SBOX           = 2u;
static constexpr uint32_t R5_KIND_AES_MULTI         = 1u;
static constexpr uint32_t R5_KIND_SBOX4             = 2u;
static constexpr uint32_t R5_KIND_SBOX6             = 3u;

static constexpr uint32_t R5_N_AES_BASES            = 64u;
static constexpr uint32_t R5_N_SBOX4                = 4u;
static constexpr uint32_t R5_N_SBOX6                = 5u;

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

struct R5SboxConstHeader {
    uint64_t magic;
    uint32_t version;
    uint32_t hunt_id;
    uint32_t n_aes_bases;
    uint32_t n_sbox4_targets;
    uint32_t n_sbox6_targets;
    uint32_t n_temp_levels;
    uint32_t best_aes_gates;
    uint32_t best_aes_ands;
    uint64_t total_bytes;
    uint64_t reserved[2];
};

struct R5AesGlobal {
    uint64_t target_tt[8][4];
    uint16_t seed_gates[2][128];
    uint8_t  seed_out_wires[2][8];
    uint8_t  seed_n_gates[2];
    uint8_t  seed_n_and[2];
    uint8_t  seed_basis_id[2];
    uint8_t  pad0[2];
    uint32_t reserved[26];
};

struct R5AesBasis {
    uint32_t basis_id;
    uint32_t params_packed;
    uint32_t c_gauge;
    uint32_t d_gauge;
    uint8_t  seed_u_gates;
    uint8_t  seed_d_gates;
    uint8_t  seed_b_gates;
    uint8_t  seed_tot_gates;
    uint32_t u_targets[22];
    uint32_t d_targets[6];
    uint32_t b_targets[8];
    uint32_t pad[7];
};

struct R5Sbox4Target {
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

struct R5Sbox6Target {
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
    uint64_t reserved[9];
};

struct R5SboxConstBuf {
    R5SboxConstHeader hdr;
    uint16_t          exp_lut[16][64];
    R5AesGlobal       aes_global;
    R5AesBasis        aes_bases[R5_N_AES_BASES];
    R5Sbox4Target     sbox4[R5_N_SBOX4];
    R5Sbox6Target     sbox6[R5_N_SBOX6];
};

static_assert(sizeof(R5SboxConstHeader) == 64u, "R5SboxConstHeader must be 64 B");
static_assert(sizeof(R5AesGlobal) == 896u, "R5AesGlobal must be 896 B");
static_assert(sizeof(R5AesBasis) == 192u, "R5AesBasis must be 192 B");
static_assert(sizeof(R5Sbox4Target) == 96u, "R5Sbox4Target must be 96 B");
static_assert(sizeof(R5Sbox6Target) == 320u, "R5Sbox6Target must be 320 B");
static_assert(sizeof(R5SboxConstBuf) == R5_SBOX_CONST_TOTAL_BYTES, "R5SboxConstBuf size mismatch");

// ----------------------------------------------------------------------------
// Persistent 512-Byte Warp Arena Slot (`8 MiB` @ 2048 blocks x 8 warps << 256 MiB)
// ----------------------------------------------------------------------------

struct alignas(64) R5ArenaSlot {
    uint64_t u64[64];
};

static_assert(sizeof(R5ArenaSlot) == ARENA_SLOT_BYTES, "R5ArenaSlot must be 512 B");

// ----------------------------------------------------------------------------
// Shared LDS (`14,848 B <= 16,384 B` -> 16 waves/SIMD max occupancy, ZERO Spills!)
// ----------------------------------------------------------------------------

struct R5LdsSboxLin {
    uint32_t base[MAX_WARPS_PER_BLK][64];
    uint16_t gates[MAX_WARPS_PER_BLK][48];
    uint8_t  dist[MAX_WARPS_PER_BLK][32];
    uint64_t rep[MAX_WARPS_PER_BLK][24];
    uint64_t bloom[MAX_WARPS_PER_BLK][8];
};

struct R5BlockLds {
    union {
        uint64_t     wbuf[MAX_WARPS_PER_BLK][6][32]; // 12,288 B unified 32-lane scratchpad
        uint64_t     wires1[MAX_WARPS_PER_BLK][128]; //  8,192 B exact 64-bit chunk wire eval
        R5LdsSboxLin lin;                            //  5,120 B exact 8-mode linear SLP state
    } scratch;
    uint16_t gates[MAX_WARPS_PER_BLK][128];          //  2,048 B
    uint8_t  out_w[MAX_WARPS_PER_BLK][8];            //     64 B
    uint64_t warp_red[MAX_WARPS_PER_BLK][7];         //    448 B
};

static_assert(sizeof(R5BlockLds) <= 16384u, "R5BlockLds must fit in 16 KiB LDS");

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
    uint32_t soft = is_priority ? MAX_EMIT_PER_BATCH : 24u;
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
    if (cfg->hunt_id != R5_HUNT_ID_SBOX) return ERR_BAD_HUNT_ID;
    if (cfg->block_threads < 32u || cfg->block_threads > 256u || (cfg->block_threads & 31u) != 0u) return ERR_BAD_BLOCK;
    uint64_t total_warps = (uint64_t)cfg->grid_blocks * (uint64_t)(cfg->block_threads >> 5);
    if (total_warps == 0ULL || cfg->arena_bytes < total_warps * (uint64_t)ARENA_SLOT_BYTES) return ERR_BAD_ARENA;
    if (const_buf == nullptr || cfg->const_bytes != R5_SBOX_CONST_TOTAL_BYTES) return ERR_BAD_CONST;
    const R5SboxConstHeader* h = reinterpret_cast<const R5SboxConstHeader*>(const_buf);
    if (h->magic != R5_SBOX_CONST_MAGIC || h->version != R5_SBOX_CONST_VERSION ||
        h->hunt_id != R5_HUNT_ID_SBOX || h->total_bytes != R5_SBOX_CONST_TOTAL_BYTES ||
        h->n_aes_bases != R5_N_AES_BASES) {
        return ERR_BAD_CONST;
    }
    return 0ULL;
}

// Round-5 Dedicated S-Box Block Schedule (EXACT 65% Multi-Basis AES + 35% 4/6-Bit S-Boxes):
//   Blocks 0..10 guarantee 100% baseline coverage of ALL 11 modes (ALL 9/9 S-Box targets!):
//     0: (0,0) AES-Multi-Linear, 1: (0,1) AES-Full, 2..5: (1,0..3) SBox4, 6..10: (2,0..4) SBox6
//   Blocks 11..19: 7x (0,0) + 2x (0,1)
//   Blocks >= 20 (period 100):
//     0..49  (50%): AES-Multi-Linear (0, 0)
//     50..64 (15%): AES-Full (0, 1)
//     65..84 (20%): SBox4 (1, (m-65)&3) [5% each for SKINNY-4, PRESENT, PRINCE, GF16-INV]
//     85..99 (15%): SBox6 (2, mod(m-85,5)) [3% each for GF64-INV, EXACT_3_6, TH_3_6_G, TH_3_6_A, MOD3_0_6]
DEV void sched_r5_block(uint32_t wgid, uint32_t& cidx, uint32_t& sub_id) {
    if (wgid < 20u) {
        if (wgid == 0u)       { cidx = 0u; sub_id = 0u; }
        else if (wgid == 1u)  { cidx = 0u; sub_id = 1u; }
        else if (wgid < 6u)   { cidx = 1u; sub_id = wgid - 2u; }
        else if (wgid < 11u)  { cidx = 2u; sub_id = wgid - 6u; }
        else if (wgid < 18u)  { cidx = 0u; sub_id = 0u; }
        else                  { cidx = 0u; sub_id = 1u; }
        return;
    }
    uint32_t m = mod_u32_small(wgid - 20u, 100u);
    if (m < 50u)      { cidx = 0u; sub_id = 0u; }
    else if (m < 65u) { cidx = 0u; sub_id = 1u; }
    else if (m < 85u) { cidx = 1u; sub_id = (m - 65u) & 3u; }
    else              { cidx = 2u; sub_id = mod_u32_small(m - 85u, 5u); }
}

// ----------------------------------------------------------------------------
// SLP Packing, Evaluation & Record Emission Helpers
// ----------------------------------------------------------------------------

DEV uint16_t pack_gate16(uint32_t op, uint32_t u, uint32_t v) {
    return (uint16_t)((op & 3u) | ((u & 127u) << 2) | ((v & 127u) << 9));
}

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

DEV uint32_t eval_slp_chunk64_lds(
    uint32_t n_in,
    uint32_t n_gates,
    uint32_t n_out,
    uint32_t chunk_id,
    const uint16_t* gates,
    const uint8_t* out_w,
    uint64_t* wires,
    const uint64_t* target_tt_stride,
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
        wires[n_in + g] = (op == OP_AND) ? (a & b) : ((op == OP_XNOR) ? ~(a ^ b) : (a ^ b));
    }
    uint32_t err = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t o = 0u; o < n_out; o++) {
        uint64_t got = wires[out_w[o]];
        uint64_t exp = stride4 ? target_tt_stride[o * 4u + chunk_id] : target_tt_stride[o];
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
    uint64_t live0 = 0ULL;
    uint64_t live1 = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t o = 0u; o < n_out; o++) {
        uint32_t w = (uint32_t)out_w[o];
        if (w >= n_in) {
            uint32_t g = w - n_in;
            if (g < 64u) live0 |= (1ULL << g);
            else if (g < 128u) live1 |= (1ULL << (g - 64u));
        }
    }
    uint32_t lg = 0u;
    uint32_t la = 0u;
    #pragma clang loop unroll(disable)
    for (int32_t g = (int32_t)n_gates - 1; g >= 0; g--) {
        uint32_t ug = (uint32_t)g;
        uint64_t is_l = (ug < 64u) ? ((live0 >> ug) & 1ULL) : ((live1 >> (ug - 64u)) & 1ULL);
        if (is_l) {
            lg += 1u;
            uint32_t pk = (uint32_t)gates[ug];
            if ((pk & 3u) == OP_AND) la += 1u;
            uint32_t u = (pk >> 2) & 127u;
            uint32_t v = (pk >> 9) & 127u;
            if (u >= n_in) {
                uint32_t gu = u - n_in;
                if (gu < 64u) live0 |= (1ULL << gu);
                else if (gu < 128u) live1 |= (1ULL << (gu - 64u));
            }
            if (v >= n_in) {
                uint32_t gv = v - n_in;
                if (gv < 64u) live0 |= (1ULL << gv);
                else if (gv < 128u) live1 |= (1ULL << (gv - 64u));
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
    uint32_t kind_id,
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
    uint32_t is_prio = (err_cnt == 0u || cfg->batch_seq == 1ULL) ? 1u : 0u;
    uint32_t os = claim_out_slot(&stats->records_emitted, cfg->max_out_records, is_prio);
    if (os >= cfg->max_out_records) return;

    R2CandidateRecord* r = &out_records[os];
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < R2_PAYLOAD_U64_COUNT; k++) r->payload_u64[k] = 0ULL;

    r->payload_u64[0] = (uint64_t)(cidx & 0xFFu)
                      | ((uint64_t)(sub_id & 0xFFu) << 8)
                      | ((uint64_t)(mode_tag & 0xFFu) << 16)
                      | ((uint64_t)(n_in & 0xFFu) << 24)
                      | ((uint64_t)(n_out & 0xFFu) << 32)
                      | ((uint64_t)(n_gates & 0xFFu) << 40)
                      | ((uint64_t)(live_gates & 0xFFu) << 48)
                      | ((uint64_t)(live_ands & 0xFFu) << 56);
    r->payload_u64[1] = (uint64_t)err_cnt | ((uint64_t)step_idx << 32);
    r->payload_u64[2] = traj_seed;
    uint64_t owp = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t o = 0u; o < 8u; o++) owp |= ((uint64_t)out_w[o] << (o << 3));
    r->payload_u64[3] = owp;

    if (gates_src != nullptr && pack_gates_cnt > 0u) {
        uint32_t capped = (pack_gates_cnt > 80u) ? 80u : pack_gates_cnt;
        #pragma clang loop unroll(disable)
        for (uint32_t g = 0u; g < capped; g++) {
            r->payload_u64[4u + (g >> 2)] |= ((uint64_t)gates_src[g] << ((g & 3u) << 4));
        }
    }

    uint64_t slo = sm64_mix(r->payload_u64[0] ^ r->payload_u64[2] ^ r->payload_u64[3]);
    uint64_t shi = sm64_mix(r->payload_u64[1] ^ 0x53424F5852353031ULL);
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
    r->hunt_id = R5_HUNT_ID_SBOX;
    r->kind_id = kind_id;
    r->score_q16 = (int64_t)((uint64_t)sc_raw << 8);
    r->secondary_metric = ((int64_t)live_ands << 16) | (int64_t)live_gates;
    r->sig_lo = slo;
    r->sig_hi = shi;
}

// Self-contained Multi-Seed AES full-circuit record emitter (`mode_tag = 0` baseline, `mode_tag = 4` <= 40 diffs)
// `payload_u64[1]`: bits 0..15 = 0 (err), bits 16..23 = basis_id, bits 24..31 = seed_idx, bits 32..63 = diff_cnt
DEV void emit_aes_full_record(
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t work_id,
    uint32_t mode_tag,
    uint32_t seed_idx,
    uint32_t basis_id,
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
    r->payload_u64[1] = ((uint64_t)(basis_id & 0xFFu) << 16)
                      | ((uint64_t)(seed_idx & 0xFFu) << 24)
                      | ((uint64_t)diff_cnt << 32);
    r->payload_u64[2] = traj_seed;
    uint64_t owp = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t o = 0u; o < 8u; o++) owp |= ((uint64_t)out_w[o] << (o << 3));
    r->payload_u64[3] = owp;

    uint64_t slo = sm64_mix(r->payload_u64[0] ^ r->payload_u64[2] ^ r->payload_u64[3]);
    uint64_t shi = sm64_mix(r->payload_u64[1] ^ 0x53424F5852353031ULL);
    #pragma clang loop unroll(disable)
    for (uint32_t k = 4u; k < 24u; k++) {
        slo = sm64_mix(slo ^ r->payload_u64[k]);
        shi = sm64_mix(shi + r->payload_u64[k] + 0x9E3779B97F4A7C15ULL);
    }

    uint32_t sc_raw = 16777216u - (la << 12) - lg;
    r->seed_u64 = cfg->seed_u64;
    r->batch_seq = cfg->batch_seq;
    r->work_id = work_id;
    r->hunt_id = R5_HUNT_ID_SBOX;
    r->kind_id = R5_KIND_AES_MULTI;
    r->score_q16 = (int64_t)((uint64_t)sc_raw << 8);
    r->secondary_metric = ((int64_t)la << 16) | (int64_t)lg;
    r->sig_lo = slo;
    r->sig_hi = shi;
}

// Bank-conflict-free 16-bit & 2-bit wire helpers on `wbuf[0..5][32]`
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

DEV uint32_t get_w2_buf(uint32_t idx, uint32_t lane, const uint64_t (*wbuf)[32]) {
    return (uint32_t)((wbuf[idx >> 5][lane] >> ((idx & 31u) << 1)) & 3ULL);
}

DEV void set_w2_buf(uint32_t idx, uint32_t val, uint32_t lane, uint64_t (*wbuf)[32]) {
    uint32_t q = idx >> 5;
    uint32_t sh = (idx & 31u) << 1;
    uint64_t cur = wbuf[q][lane] & ~(3ULL << sh);
    wbuf[q][lane] = cur | ((uint64_t)(val & 3u) << sh);
}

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

// ----------------------------------------------------------------------------
// Warp Initialization (`r2_init_state`)
// ----------------------------------------------------------------------------

DEV void init_r5_warp(
    R5ArenaSlot* slot,
    const R5SboxConstBuf* cb,
    uint64_t seed_u64,
    uint64_t warp_gid,
    uint32_t wgid,
    uint32_t warp_id,
    uint32_t cidx,
    uint32_t sub_id,
    uint32_t lane
) {
    if (lane != 0u) return;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 64u; k++) slot->u64[k] = 0ULL;

    uint64_t rng = sm64_mix(seed_u64 ^ 0x523553424F58494EULL ^ (warp_gid * 0x9E3779B97F4A7C15ULL));
    uint32_t temp_idx = (uint32_t)((warp_gid ^ (sm64_next(rng) >> 16)) & 15ULL);
    uint32_t is_base = (wgid >= 1u && wgid <= 10u && warp_id == 0u) ? 1u : 0u;

    slot->u64[0] = rng;
    slot->u64[1] = sm64_mix(rng ^ 0xA5A5A5A55A5A5A5AULL);
    slot->u64[2] = (uint64_t)cidx | ((uint64_t)sub_id << 32);

    if (cidx == 0u && sub_id == 0u) {
        // Multi-Basis AES Linear-SLP Minimizer across ALL 64 GL(8,2) tower bases!
        // First 64 linear warps sweep 0..63 deterministically; thereafter 50% top-16, 50% all 64!
        uint32_t basis_id = 0u;
        if (warp_gid < 64ULL) {
            basis_id = (uint32_t)(warp_gid & 63ULL);
        } else if ((warp_id & 1u) == 0u) {
            basis_id = (uint32_t)((warp_gid >> 1) & 15ULL);
        } else {
            basis_id = (uint32_t)((warp_gid >> 1) & 63ULL);
        }
        const R5AesBasis* ab = &cb->aes_bases[basis_id];
        slot->u64[27] = (uint64_t)ab->seed_u_gates
                      | ((uint64_t)ab->seed_d_gates << 16)
                      | ((uint64_t)ab->seed_b_gates << 32)
                      | ((uint64_t)basis_id << 48);
        slot->u64[5] = ((uint64_t)(temp_idx & 15u) << 40);
    } else if (cidx == 0u && sub_id == 1u) {
        // Multi-Seed AES Full-Circuit Local Rewrite (seed 0: global champion <=107G; seed 1: runner-up)
        uint32_t seed_idx = (wgid == 1u && warp_id == 0u) ? 0u : (warp_id & 1u);
        uint32_t ng = (uint32_t)cb->aes_global.seed_n_gates[seed_idx];
        uint32_t na = (uint32_t)cb->aes_global.seed_n_and[seed_idx];
        uint32_t best_m = (na << 8) | ng;
        uint64_t owp = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t o = 0u; o < 8u; o++) owp |= ((uint64_t)cb->aes_global.seed_out_wires[seed_idx][o] << (o << 3));
        slot->u64[6] = owp;
        #pragma clang loop unroll(disable)
        for (uint32_t g = 0u; g < ng; g++) {
            slot->u64[7u + (g >> 2)] |= ((uint64_t)cb->aes_global.seed_gates[seed_idx][g] << ((g & 3u) << 4));
        }
        slot->u64[3] = 0ULL | ((uint64_t)na << 32);
        slot->u64[4] = (uint64_t)ng | ((uint64_t)best_m << 32);
        uint32_t flags = (is_base & 1u) | ((seed_idx & 1u) << 4) | ((temp_idx & 15u) << 8);
        slot->u64[5] = ((uint64_t)flags << 32);
    } else if (cidx == 1u) {
        const R5Sbox4Target* t4 = &cb->sbox4[sub_id];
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
        slot->u64[38] = owp;
        uint32_t gate_first = (warp_id & 1u); // Even warps: AND-first; Odd warps: GATE-first!
        uint32_t best_m = gate_first ? ((sng << 8) | sna) : ((sna << 8) | sng);
        slot->u64[3] = 0ULL | ((uint64_t)sna << 32);
        slot->u64[4] = (uint64_t)sng | ((uint64_t)best_m << 32);
        uint32_t flags = (is_base & 1u) | ((gate_first & 1u) << 4) | ((temp_idx & 15u) << 8);
        slot->u64[5] = ((uint64_t)flags << 32);
        slot->u64[0] = rng;
    } else {
        const R5Sbox6Target* t6 = &cb->sbox6[sub_id];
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
        uint32_t gate_first = (sub_id == 2u) ? 1u : ((sub_id == 3u) ? 0u : (warp_id & 1u));
        uint32_t best_m = (sub_id == 0u) ? ((sna << 8) | sng)
                                         : (gate_first ? ((sng << 8) | sna) : ((sna << 8) | sng));
        slot->u64[3] = 0ULL | ((uint64_t)sna << 32);
        slot->u64[4] = (uint64_t)sng | ((uint64_t)best_m << 32);
        uint32_t flags = (is_base & 1u) | ((gate_first & 1u) << 4) | ((temp_idx & 15u) << 8);
        slot->u64[5] = ((uint64_t)flags << 32);
        slot->u64[0] = rng;
    }
}

// ----------------------------------------------------------------------------
// Bloom-Accelerated 8-Mode BP / RNBP / Paar / A1 / A2 / XZLBZ Multi-Basis AES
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

DEV void step_aes_linear_warp(
    R5ArenaSlot* slot,
    const R5SboxConstBuf* cb,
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
    uint32_t basis_id = (uint32_t)((slot->u64[27] >> 48) & 63ULL);

    const R5AesBasis* ab = &cb->aes_bases[basis_id];

    uint32_t* base   = g_lds.scratch.lin.base[wid_p];
    uint16_t* lgates = g_lds.scratch.lin.gates[wid_p];
    uint8_t*  dist   = g_lds.scratch.lin.dist[wid_p];
    uint64_t* rep    = g_lds.scratch.lin.rep[wid_p];
    uint64_t* bloom  = g_lds.scratch.lin.bloom[wid_p];
    uint8_t*  out_w  = g_lds.out_w[wid_p];

    uint64_t evals = 0ULL;
    uint64_t hits = 0ULL;
    uint32_t n_trials = (cfg->inner_iters + 15u) >> 4;
    if (n_trials == 0u) n_trials = 1u;

    #pragma clang loop unroll(disable)
    for (uint32_t tr = 0u; tr < n_trials; tr++) {
        // Weight U (40%) and B (40%) heavier than D (20%) across 5-step cycle!
        uint32_t cyc = mod_u32_small(step_cnt + wid_p, 5u);
        uint32_t layer = (cyc < 2u) ? 0u : ((cyc < 4u) ? 2u : 1u);
        uint32_t n_in  = (layer == 0u) ? 8u : ((layer == 1u) ? 13u : 18u);
        uint32_t n_tgt = (layer == 0u) ? 22u : ((layer == 1u) ? 6u : 8u);
        const uint32_t* tgts = (layer == 0u) ? ab->u_targets
                             : ((layer == 1u) ? ab->d_targets : ab->b_targets);
        uint32_t cur_best = (layer == 0u) ? best_u : ((layer == 1u) ? best_d : best_b);
        uint32_t max_g = (cur_best < 44u) ? cur_best : 44u;
        uint32_t algo_mode = (uint32_t)((warp_gid + (uint64_t)step_cnt) & 7ULL);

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
                uint32_t d1_cnt = (uint32_t)__builtin_popcount(d1_mask);
                uint32_t idx_sel = (d1_cnt > 1u)
                    ? mod_u32_small((uint32_t)(sm64_mix(tr_rng ^ ((uint64_t)iter << 40)) & 0xFFFFULL), d1_cnt)
                    : 0u;
                uint32_t d1_ti = nth_set_bit64((uint64_t)d1_mask, idx_sel);
                uint64_t rm = rep[d1_ti];
                pick_u = (uint32_t)__builtin_ctzll(rm);
                pick_v = (uint32_t)__builtin_ctzll(rm & (rm - 1ULL));
            } else {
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
                                uint32_t n_d2 = 0u;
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
                                    else if (d1 == 2u && d0 > 2u) n_d2 += 1u;
                                    s1 += d1;
                                    s2 += d1 * d1;
                                }
                                uint32_t tie = (uint32_t)(sm64_mix(tr_rng ^ ((uint64_t)iter << 40) ^ ((uint64_t)i << 16) ^ (uint64_t)j) & 0x3FFULL);
                                uint32_t s2_cl = (s2 > 4095u) ? 4095u : s2;
                                uint32_t score = 0u;
                                if (algo_mode == 0u) {
                                    score = (s1 << 22) | ((4095u - s2_cl) << 10) | tie;
                                } else if (algo_mode == 1u) {
                                    score = (s1 << 22) | (tie << 12) | (4095u - s2_cl);
                                } else if (algo_mode == 2u) {
                                    uint32_t m2 = s2 + (n_d1 << 3);
                                    if (m2 > 4095u) m2 = 4095u;
                                    score = (s1 << 22) | ((4095u - m2) << 10) | tie;
                                } else if (algo_mode == 3u) {
                                    uint32_t m2 = s2 + (n_d1 * 6u) + (sh_cnt << 2);
                                    if (m2 > 4095u) m2 = 4095u;
                                    score = (s1 << 22) | ((4095u - m2) << 10) | tie;
                                } else if (algo_mode == 4u) {
                                    // Paar / cancellation-first
                                    uint32_t m2 = (sh_cnt * 12u) + (n_d1 * 10u) + s2;
                                    if (m2 > 4095u) m2 = 4095u;
                                    score = (s1 << 22) | ((4095u - m2) << 10) | tie;
                                } else if (algo_mode == 5u) {
                                    // XZLBZ norm-weighted + d=2 bridge
                                    uint32_t m2 = s2 + s1 + (n_d1 * 10u) + (n_d2 * 6u);
                                    if (m2 > 4095u) m2 = 4095u;
                                    score = (s1 << 22) | ((4095u - m2) << 10) | tie;
                                } else if (algo_mode == 6u) {
                                    // d=2 bridge priority for wide B (18->8)
                                    uint32_t m2 = (n_d2 << 4) + (n_d1 * 12u) + s2;
                                    if (m2 > 4095u) m2 = 4095u;
                                    score = (s1 << 22) | ((4095u - m2) << 10) | tie;
                                } else {
                                    // Perturbed RNBP with relaxed tie-window
                                    uint32_t m2 = s2 + (sh_cnt << 3);
                                    if (m2 > 4095u) m2 = 4095u;
                                    score = (s1 << 22) | ((tie & 0x1FFu) << 13) | ((4095u - m2) << 1);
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
                // sub_id carries exact `basis_id` (0..63), mode_tag = 10+layer (10=U, 11=D, 12=B)!
                emit_sbox_record(
                    cfg, stats, out_records, warp_gid,
                    R5_KIND_AES_MULTI, 0u, basis_id, 10u + layer, n_in, n_tgt, ng, ng, 0u, 0u,
                    tr_rng, step_cnt, out_w, lgates, ng
                );
            }
        }
    }

    if (lane == 0u) {
        slot->u64[0] = rng;
        slot->u64[5] = (uint64_t)step_cnt | ((uint64_t)flags << 32);
        slot->u64[27] = (uint64_t)best_u | ((uint64_t)best_d << 16) | ((uint64_t)best_b << 32) | ((uint64_t)basis_id << 48);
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

// ----------------------------------------------------------------------------
// Fast 2-Input Pair Screener & Multi-Seed Full-Circuit AES Peephole Rewrite
// ----------------------------------------------------------------------------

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

DEV void step_aes_full_warp(
    R5ArenaSlot* slot,
    const R5SboxConstBuf* cb,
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
    uint32_t seed_idx = (flags >> 4) & 1u;
    uint32_t basis_id = (uint32_t)cb->aes_global.seed_basis_id[seed_idx];

    uint32_t ng = (uint32_t)cb->aes_global.seed_n_gates[seed_idx];
    const uint16_t* seed_g = cb->aes_global.seed_gates[seed_idx];
    uint16_t* gates = g_lds.gates[wid_p];
    uint8_t*  out_w = g_lds.out_w[wid_p];
    uint64_t (*wbuf)[32] = g_lds.scratch.wbuf[wid_p];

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
    uint32_t emit_lg = ng;
    uint32_t emit_la = (uint32_t)cb->aes_global.seed_n_and[seed_idx];

    uint32_t ep_steps = cfg->inner_iters >> 2;
    if (ep_steps == 0u) ep_steps = 1u;
    if (ep_steps > 16u) ep_steps = 16u;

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
        uint64_t ld = sm64_mix(sd ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x41455346554C4C35ULL);

        uint32_t g1 = mod_u32_small((uint32_t)(ld & 0xFFFFULL), ng);
        uint32_t g2 = 255u;
        uint32_t old1 = (uint32_t)gates[g1];
        uint32_t op = old1 & 3u;
        uint32_t u = (old1 >> 2) & 127u;
        uint32_t v = (old1 >> 9) & 127u;
        uint32_t avail = 8u + g1;
        uint32_t pk1 = old1;
        uint32_t pk2 = 0u;

        if (lane < 12u && op != OP_AND) {
            // Cross-boundary 2-gate XOR/XNOR tree re-association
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
                uint32_t c1 = ((ld >> 24) & 1ULL) ? cv : cu;
                if (a1 != other && c1 != ch) {
                    uint32_t na = (a1 < other) ? a1 : other;
                    uint32_t nb = (a1 < other) ? other : a1;
                    uint32_t ru = (ch < c1) ? ch : c1;
                    uint32_t rv = (ch < c1) ? c1 : ch;
                    g2 = cg;
                    pk2 = (uint32_t)pack_gate16(cop, na, nb);
                    pk1 = (uint32_t)pack_gate16(op, ru, rv);
                }
            }
        } else if (lane < 20u && op != OP_AND) {
            // 2-gate polarity push (flip g1 XOR<->XNOR and child XOR<->XNOR simultaneously!)
            uint32_t ch = (u >= 8u && ((uint32_t)gates[u - 8u] & 3u) != OP_AND) ? u
                        : ((v >= 8u && ((uint32_t)gates[v - 8u] & 3u) != OP_AND) ? v : 0u);
            if (ch >= 8u) {
                uint32_t cg = ch - 8u;
                uint32_t oldc = (uint32_t)gates[cg];
                uint32_t cop = oldc & 3u;
                uint32_t new_op = (op == OP_XOR) ? OP_XNOR : OP_XOR;
                uint32_t new_cop = (cop == OP_XOR) ? OP_XNOR : OP_XOR;
                g2 = cg;
                pk2 = (uint32_t)pack_gate16(new_cop, (oldc >> 2) & 127u, (oldc >> 9) & 127u);
                pk1 = (uint32_t)pack_gate16(new_op, u, v);
            }
        }
        if (pk1 == old1) {
            uint32_t nu = u, nv = v, nop = op;
            uint32_t mk = (uint32_t)((ld >> 16) & 3ULL);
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

        uint32_t pass2 = 0u;
        if (pk1 != old1 || g2 != 255u) {
            pass2 = 1u;
            #pragma clang loop unroll(disable)
            for (uint32_t ps = 0u; ps < 4u; ps++) {
                uint32_t ep = eval_slp_pair2_lane(
                    8u, ng, 8u, gates, out_w,
                    g1, pk1, g2, pk2, &cb->aes_global.target_tt[0][0], 1u, ps, lane, wbuf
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

            uint32_t err256 = 0u;
            if (lane == 0u) {
                #pragma clang loop unroll(disable)
                for (uint32_t ch = 0u; ch < 4u; ch++) {
                    err256 += eval_slp_chunk64_lds(8u, ng, 8u, ch, gates, out_w, g_lds.scratch.wires1[wid_p], &cb->aes_global.target_tt[0][0], 1u);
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
                    if (gates[gi] != seed_g[gi]) dcnt += 1u;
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
            emit_mode, seed_idx, basis_id, ng, emit_lg, emit_la, rng, out_w, gates, seed_g
        );
    }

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

// ----------------------------------------------------------------------------
// 4-Bit Cryptographic S-Boxes (`SKINNY-4`, `PRESENT`, `PRINCE`, `GF16-INV`)
// Dual-Pareto Warps (AND-first & Gate-first) + 32-Lane Steepest + 2-Gate Peephole
// ----------------------------------------------------------------------------

DEV_INLINE void step_sbox4_warp(
    R5ArenaSlot* slot,
    const R5SboxConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint32_t wid_p = pin_u32(warp_id);
    uint32_t sub_id = (uint32_t)(slot->u64[2] >> 32);
    const R5Sbox4Target* t4 = &cb->sbox4[sub_id];
    uint32_t ng = 24u;
    uint16_t* gates = g_lds.gates[wid_p];
    uint8_t*  out_w = g_lds.out_w[wid_p];
    uint64_t (*wbuf)[32] = g_lds.scratch.wbuf[wid_p];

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
    uint32_t gate_first = (flags >> 4) & 1u;
    uint32_t temp_idx = (flags >> 8) & 15u;
    uint32_t no_imp = (flags >> 20) & 0xFFFu;
    uint32_t cur_E = (cur_err << 12) + (((best_m >> 8) & 0xFFu) << 6) + (best_m & 0xFFu);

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
        uint64_t ld = sm64_mix(sd ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x5342344C414E4535ULL);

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
        uint32_t cand_E = (e << 12) + (gate_first ? ((lg << 6) + la) : ((la << 6) + lg));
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
            uint32_t met = (win_err << 16) | (gate_first ? ((win_lg << 8) | win_la) : ((win_la << 8) | win_lg));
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
            R5_KIND_SBOX4, 1u, sub_id, 2u, 4u, 4u, ng, emit_lg, emit_la, 0u,
            rng, emit_step, out_w, gates, ng
        );
    }

    if (lane == 0u) {
        slot->u64[0] = rng;
        uint32_t sv_a = gate_first ? (best_m & 0xFFu) : ((best_m >> 8) & 0xFFu);
        uint32_t sv_g = gate_first ? ((best_m >> 8) & 0xFFu) : (best_m & 0xFFu);
        slot->u64[3] = (uint64_t)cur_err | ((uint64_t)sv_a << 32);
        slot->u64[4] = (uint64_t)sv_g | ((uint64_t)best_m << 32);
        uint32_t nflags = (need_base & 1u) | ((gate_first & 1u) << 4) | ((temp_idx & 15u) << 8) | ((no_imp & 0xFFFu) << 20);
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

// ----------------------------------------------------------------------------
// 6-Bit `GF64-INV` (<= 69G/21A) & Hard Symmetrics (`EXACT_3_6`, `TH_3_6`, `MOD3_0_6`)
// ----------------------------------------------------------------------------

DEV_INLINE void step_sbox6_warp(
    R5ArenaSlot* slot,
    const R5SboxConstBuf* cb,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records,
    uint64_t warp_gid,
    uint32_t warp_id,
    uint32_t lane
) {
    uint32_t wid_p = pin_u32(warp_id);
    uint32_t sub_id = (uint32_t)(slot->u64[2] >> 32);
    const R5Sbox6Target* t6 = &cb->sbox6[sub_id];
    uint32_t n_in = 6u;
    uint32_t n_out = t6->n_out;
    uint32_t is_gf64 = (sub_id == 0u) ? 1u : 0u;
    uint32_t ng = is_gf64 ? t6->seed_n_gates : 24u;

    uint16_t* gates = g_lds.gates[wid_p];
    uint8_t*  out_w = g_lds.out_w[wid_p];
    uint64_t (*wbuf)[32] = g_lds.scratch.wbuf[wid_p];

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
    uint32_t gate_first = (flags >> 4) & 1u;
    uint32_t temp_idx = (flags >> 8) & 15u;
    uint32_t no_imp = (flags >> 20) & 0xFFFu;
    uint32_t cur_E = (cur_err << 12) + (((best_m >> 8) & 0xFFu) << 6) + (best_m & 0xFFu);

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
        #pragma clang loop unroll(disable)
        for (uint32_t st = 0u; st < n_steps; st++) {
            uint64_t sd = sm64_next(rng);
            uint64_t ld = sm64_mix(sd ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x474636344C414E46ULL);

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
                    err64 = eval_slp_chunk64_lds(n_in, ng, n_out, 0u, gates, out_w, g_lds.scratch.wires1[wid_p], t6->target_tt, 0u);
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
        uint64_t tgt64 = t6->target_tt[0];
        #pragma clang loop unroll(disable)
        for (uint32_t st = 0u; st < n_steps; st++) {
            uint64_t sd = sm64_next(rng);
            uint64_t ld = sm64_mix(sd ^ ((uint64_t)lane * 0x9E3779B97F4A7C15ULL) ^ 0x53594D364C414E46ULL);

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
            uint32_t cand_E = (e << 12) + (gate_first ? ((lg << 6) + la) : ((la << 6) + lg));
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
                uint32_t met = (win_err << 16) | (gate_first ? ((win_lg << 8) | win_la) : ((win_la << 8) | win_lg));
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
                cur_E = gate_first ? ((t6->seed_n_gates << 6) + t6->seed_n_and)
                                   : ((t6->seed_n_and << 6) + t6->seed_n_gates);
            }
        }
    }

    if (do_emit && lane == 0u) {
        emit_sbox_record(
            cfg, stats, out_records, warp_gid,
            R5_KIND_SBOX6, 2u, sub_id, 3u, n_in, n_out, ng, emit_lg, emit_la, 0u,
            rng, step_cnt, out_w, gates, ng
        );
    }

    if (lane == 0u) {
        slot->u64[0] = rng;
        uint32_t save_la = is_gf64 ? ((cur_m >> 8) & 0xFFu)
                                   : (gate_first ? (best_m & 0xFFu) : ((best_m >> 8) & 0xFFu));
        uint32_t save_lg = is_gf64 ? (cur_m & 0xFFu)
                                   : (gate_first ? ((best_m >> 8) & 0xFFu) : (best_m & 0xFFu));
        slot->u64[3] = (uint64_t)cur_err | ((uint64_t)save_la << 32);
        slot->u64[4] = (uint64_t)save_lg | ((uint64_t)best_m << 32);
        uint32_t nflags = (need_base & 1u) | ((gate_first & 1u) << 4) | ((temp_idx & 15u) << 8) | ((no_imp & 0xFFFu) << 20);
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

// ----------------------------------------------------------------------------
// Block-Level Reduction & Exported `R2_ABI_V1` Kernel Entry Points
// ----------------------------------------------------------------------------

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

    const R5SboxConstBuf* cb = reinterpret_cast<const R5SboxConstBuf*>(const_buf);
    R5ArenaSlot* arena = reinterpret_cast<R5ArenaSlot*>(state_arena);
    R5ArenaSlot* slot = &arena[warp_gid];

    uint32_t cidx = 0u, sub_id = 0u;
    sched_r5_block(wgid, cidx, sub_id);
    init_r5_warp(slot, cb, cfg->seed_u64, warp_gid, wgid, warp_id, cidx, sub_id, lane);

    if (lane == 0u) {
        __atomic_fetch_add(&stats->evals_completed, 1ULL, __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_lo, slot->u64[0], __ATOMIC_RELAXED);
        __atomic_fetch_xor(&stats->digest_xor_hi, sm64_mix(slot->u64[2] ^ warp_gid), __ATOMIC_RELAXED);
    }
}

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

    const R5SboxConstBuf* cb = reinterpret_cast<const R5SboxConstBuf*>(const_buf);
    R5ArenaSlot* arena = reinterpret_cast<R5ArenaSlot*>(state_arena);
    R5ArenaSlot* slot = &arena[warp_gid];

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

    reduce_warps_to_stats(lid, n_warps, stats);
}
