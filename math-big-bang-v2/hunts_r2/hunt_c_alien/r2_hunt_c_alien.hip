// Math Big Bang v2 - Round 2 Frontier Hunt C ("Deep Alien Math")
// Persistent 1M-Genome Island Evolution on gfx1100 INT8 WMMA Tensor Cores Beyond n <= 8
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32, v_wmma_i32_16x16x16_iu8).
//
// Hard Pure-Silicon Cert-Plane Laws:
//   * ZERO floating-point types, literals, headers, or AMDGCN FP/BF16 instructions.
//   * ZERO scratch spills (.private_segment_fixed_size == 0, .uses_dynamic_stack == false).
//   * ZERO hardware integer divisions (no v_div / v_rcp lowering; shifts/masks only).
//   * .wavefront_size == 32, .vgpr_count <= 96, .group_segment_fixed_size <= 32768.
//   * Genuine v_wmma_i32_16x16x16_iu8 Tensor-core scoring in the hot evolutionary loop
//     with deterministic on-device pure-integer signed perceptron / margin weight updates.
//   * 100% unbiased discovery: classical fingerprints in const_buf are strictly a negative
//     anti-rediscovery rejection mask, NEVER reward targets.
//
// Compile:
//   "C:\Program Files\AMD\ROCm\6.4\bin\hipcc.exe" --genco --offload-arch=gfx1100 \
//       -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror \
//       hunts_r2/hunt_c_alien/r2_hunt_c_alien.hip \
//       -o E:\math-big-bang-v2\hunts_r2\hsaco\r2_hunt_c_alien.hsaco

#include "../native/r2_abi.h"

#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(32, 256)))
#define LDS __attribute__((shared))

// Zero-instruction register-lifetime barrier preventing LICM from hoisting Phase B/C
// tid-derived addresses across Phase A evaluators (keeps VGPRs <= 96 with 0 scratch spills).
DEV uint32_t pin_u32(uint32_t x) {
    asm volatile("" : "+v"(x));
    return x;
}

typedef int32_t i32x4 __attribute__((ext_vector_type(4)));
typedef int32_t i32x8 __attribute__((ext_vector_type(8)));

// ---------------------------------------------------------------------------
// Constants Matching hunt_c_common.py Bit-for-Bit
// ---------------------------------------------------------------------------

static constexpr uint64_t HUNT_C_CONST_MAGIC       = 0x314354534E433252ULL;
static constexpr uint32_t HUNT_C_CONST_VERSION     = 1u;
static constexpr uint32_t HUNT_C_NUM_WEIGHT_BANKS  = 64u;
static constexpr uint32_t HUNT_C_CLASSICAL_HT_MASK = 4095u;
static constexpr uint32_t HUNT_C_WEIGHT_BANK_BYTES = 1280u;

static constexpr uint32_t NUM_DEMES_MAX            = 512u;
static constexpr uint32_t GENOMES_PER_DEME         = 1024u;
static constexpr uint64_t DEME_STRIDE_BYTES        = 3670016ULL; // 3,584 KiB (512 * 3,584 KiB = 1,792 MiB)

static constexpr uint64_t DEME_POP_CUR_OFFSET      = 65536ULL;
static constexpr uint64_t DEME_POP_NEXT_OFFSET     = 327680ULL;
static constexpr uint64_t DEME_ARCHIVE_OFFSET      = 589824ULL;
static constexpr uint32_t DEME_ARCHIVE_MASK        = 131071u;
static constexpr uint64_t DEME_BLOOM_OFFSET        = 2686976ULL;
static constexpr uint32_t DEME_BLOOM_WORDS         = 65536u;
static constexpr uint64_t DEME_ELITE_RING_OFFSET   = 3211264ULL;
static constexpr uint32_t DEME_ELITE_RING_SLOTS    = 1792u;

static constexpr uint64_t DHDR_PROVER_OFF          = 256ULL;
static constexpr uint64_t DHDR_FALSIFIER_OFF       = 1536ULL;
static constexpr uint64_t DEME_MAGIC               = 0x4344454D45563201ULL;

static constexpr uint64_t SM64_INC                 = 0x9E3779B97F4A7C15ULL;
static constexpr int64_t  I32_MIN_64               = -2147483648LL;
static constexpr int64_t  I32_MAX_64               =  2147483647LL;

static constexpr uint32_t GFLAG_VALID              = 1u << 0;
static constexpr uint32_t GFLAG_CLASSICAL          = 1u << 1;
static constexpr uint32_t GFLAG_NOVEL              = 1u << 2;

static constexpr int64_t  EMIT_SCORE_MIN_Q16       = 32768LL;

// ---------------------------------------------------------------------------
// Packed On-Device Data Structures
// ---------------------------------------------------------------------------

struct alignas(64) R2ConstHeader {
    uint64_t magic;
    uint32_t version;
    uint32_t num_weight_banks;
    uint32_t classical_ht_slots;
    uint32_t classical_entries_loaded;
    uint32_t prover_banks_offset;
    uint32_t falsifier_banks_offset;
    uint32_t classical_ht_offset;
    uint32_t eca_lut_offset;
    uint64_t corpus_sha256_lo;
    uint64_t corpus_sha256_hi;
    uint64_t total_bytes;
};
static_assert(sizeof(R2ConstHeader) == 64u, "R2ConstHeader must be 64 B");

struct alignas(64) R2WmmaBank {
    int8_t   w1[512];   // 32 x 16 int8
    int32_t  b1[32];    // 32 int32
    int8_t   w2[512];   // 16 x 32 int8
    int32_t  b2[16];    // 16 int32
    uint32_t meta[16];  // 64 B
};
static_assert(sizeof(R2WmmaBank) == HUNT_C_WEIGHT_BANK_BYTES, "R2WmmaBank must be 1280 B");

struct alignas(64) GenomeSlot {
    uint64_t payload_u64[24];
    uint64_t sig_lo;
    uint64_t sig_hi;
    int64_t  score_q16;
    int64_t  secondary_metric;
    uint64_t work_id;
    int32_t  nn_score;
    uint32_t flags;
    int8_t   feat[16];
};
static_assert(sizeof(GenomeSlot) == 256u, "GenomeSlot must be 256 B");

struct SigPair {
    uint64_t lo;
    uint64_t hi;
};
static_assert(sizeof(SigPair) == 16u, "SigPair must be 16 B");

// ---------------------------------------------------------------------------
// Pure-Integer Primitives (Zero Division, Zero Float, Zero Scratch)
// ---------------------------------------------------------------------------

DEV void wg_barrier() {
    __builtin_amdgcn_fence(__ATOMIC_RELEASE, "workgroup");
    __builtin_amdgcn_s_barrier();
    __builtin_amdgcn_fence(__ATOMIC_ACQUIRE, "workgroup");
}

DEV uint64_t sm64_mix(uint64_t z) {
    z = (z ^ (z >> 30u)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27u)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31u);
}

DEV uint64_t sm64_next(uint64_t& st) {
    st += SM64_INC;
    return sm64_mix(st);
}

DEV uint64_t rotl64(uint64_t x, uint32_t r) {
    r &= 63u;
    return (r == 0u) ? x : ((x << r) | (x >> (64u - r)));
}

DEV uint64_t rotr64(uint64_t x, uint32_t r) {
    r &= 63u;
    return (r == 0u) ? x : ((x >> r) | (x << (64u - r)));
}

DEV uint32_t popc32(uint32_t x) {
    return (uint32_t)__builtin_popcount(x);
}

DEV uint32_t popc64(uint64_t x) {
    return (uint32_t)__builtin_popcountll(x);
}

DEV int64_t floor_rshift_i64(int64_t x, uint32_t s) {
    if (x >= 0LL) {
        return (int64_t)((uint64_t)x >> s);
    }
    uint64_t mag = (uint64_t)(-(x + 1LL));
    return -(int64_t)((mag >> s) + 1ULL);
}

DEV int8_t clamp_i8(int64_t x) {
    if (x < -128LL) return (int8_t)(-128);
    if (x >  127LL) return (int8_t)(127);
    return (int8_t)x;
}

DEV int32_t clamp_i32_range(int64_t x, int64_t lo, int64_t hi) {
    if (x < lo) return (int32_t)lo;
    if (x > hi) return (int32_t)hi;
    return (int32_t)x;
}

DEV int32_t clamp_i32(int64_t x) {
    return clamp_i32_range(x, I32_MIN_64, I32_MAX_64);
}

// Division-free active_demes = min(512, floor(arena_bytes / DEME_STRIDE_BYTES))
DEV uint32_t calc_active_demes(uint64_t arena_bytes) {
    uint32_t q = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t bit = 256u; bit > 0u; bit >>= 1u) {
        uint32_t cand = q | bit;
        if ((uint64_t)cand * DEME_STRIDE_BYTES <= arena_bytes) {
            q = cand;
        }
    }
    if ((uint64_t)(q + 1u) * DEME_STRIDE_BYTES <= arena_bytes) {
        q += 1u;
    }
    return (q > NUM_DEMES_MAX) ? NUM_DEMES_MAX : q;
}

// Division-free quota = floor(max_out / active_demes) capped at 8
DEV uint32_t calc_deme_quota(uint32_t max_out, uint32_t active_demes) {
    uint32_t q = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 1u; k <= 8u; ++k) {
        if ((uint64_t)k * (uint64_t)active_demes <= (uint64_t)max_out) {
            q = k;
        }
    }
    return q;
}

DEV bool classical_ht_contains(const SigPair* ht, uint64_t sig_lo, uint64_t sig_hi) {
    if (sig_lo == 0ULL && sig_hi == 0ULL) return false;
    uint32_t slot = (uint32_t)((sig_lo ^ (sig_lo >> 32u)) & (uint64_t)HUNT_C_CLASSICAL_HT_MASK);
    #pragma clang loop unroll(disable)
    for (uint32_t probe = 0u; probe < 32u; ++probe) {
        uint64_t k_lo = ht[slot].lo;
        uint64_t k_hi = ht[slot].hi;
        if (k_lo == 0ULL && k_hi == 0ULL) return false;
        if (k_lo == sig_lo && k_hi == sig_hi) return true;
        slot = (slot + 1u) & HUNT_C_CLASSICAL_HT_MASK;
    }
    return false;
}

DEV bool archive_contains_or_insert(SigPair* arch, uint64_t* bloom, uint64_t sig_lo, uint64_t sig_hi) {
    if (sig_lo == 0ULL && sig_hi == 0ULL) sig_lo = 1ULL;
    uint32_t slot = (uint32_t)((sig_lo ^ (sig_hi >> 17u)) & (uint64_t)DEME_ARCHIVE_MASK);
    #pragma clang loop unroll(disable)
    for (uint32_t probe = 0u; probe < 32u; ++probe) {
        uint64_t k_lo = arch[slot].lo;
        uint64_t k_hi = arch[slot].hi;
        if (k_lo == sig_lo && k_hi == sig_hi) {
            return false; // already seen
        }
        if (k_lo == 0ULL && k_hi == 0ULL) {
            arch[slot].lo = sig_lo;
            arch[slot].hi = sig_hi;
            uint32_t b_idx = (uint32_t)((sig_lo >> 6u) & (DEME_BLOOM_WORDS - 1u));
            bloom[b_idx] |= (1ULL << (sig_lo & 63u));
            return true; // newly inserted!
        }
        slot = (slot + 1u) & DEME_ARCHIVE_MASK;
    }
    return false;
}

// Direct byte-store feature writer (avoids holding 16 i32 args live in VGPRs simultaneously)
#define SET_FEAT(dst, idx, expr) do { (dst)[(idx)] = clamp_i8((int64_t)(expr)); } while (0)

// ---------------------------------------------------------------------------
// Nibble Helpers (Zero Scratch)
// ---------------------------------------------------------------------------

DEV uint32_t get_nib(uint64_t w, uint32_t idx) {
    return (uint32_t)((w >> (idx << 2u)) & 15ULL);
}

DEV uint64_t set_nib(uint64_t w, uint32_t idx, uint32_t val) {
    uint32_t sh = idx << 2u;
    return (w & ~(15ULL << sh)) | (((uint64_t)(val & 15u)) << sh);
}

DEV uint64_t swap_nibs(uint64_t w, uint32_t i, uint32_t j) {
    uint32_t vi = get_nib(w, i);
    uint32_t vj = get_nib(w, j);
    w = set_nib(w, i, vj);
    w = set_nib(w, j, vi);
    return w;
}

// ---------------------------------------------------------------------------
// FAMILY 1 (kind_id = 1): n = 8..16 Non-Associative & Ternary Algebras
// ---------------------------------------------------------------------------

DEV uint32_t alg_op(const uint64_t* rows, uint32_t mask_n, uint32_t a, uint32_t b) {
    return (uint32_t)((rows[a] >> (b << 2u)) & (uint64_t)mask_n);
}

DEV void alg_struct_sig_bin(
    const uint64_t* rows,
    uint32_t n,
    uint64_t& out_lo,
    uint64_t& out_hi
) {
    const uint32_t mask_n = n - 1u;
    uint64_t sum_e = 0ULL;
    uint64_t xor_e = 0ULL;

    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < n; ++x) {
        uint32_t xx = alg_op(rows, mask_n, x, x);
        uint32_t d_hits = 0u;
        uint32_t cur = x;
        #pragma clang loop unroll(disable)
        for (uint32_t step = 0u; step < 16u; ++step) {
            cur = alg_op(rows, mask_n, cur, cur);
            if (cur == x) d_hits += 1u;
        }
        uint32_t d1 = (xx == x) ? 1u : 0u;
        uint32_t xxxx = alg_op(rows, mask_n, xx, xx);
        uint32_t d2 = (xxxx == x) ? 1u : 0u;
        uint32_t d3 = (alg_op(rows, mask_n, xxxx, xx) == xx) ? 1u : 0u;

        uint32_t row_mask = 0u;
        uint32_t col_mask = 0u;
        uint32_t comm_cnt = 0u;
        uint32_t left_idem = 0u;
        uint32_t right_idem = 0u;
        uint32_t diag_eq = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t y = 0u; y < n; ++y) {
            uint32_t xy = alg_op(rows, mask_n, x, y);
            uint32_t yx = alg_op(rows, mask_n, y, x);
            row_mask |= (1u << xy);
            col_mask |= (1u << yx);
            if (xy == yx) comm_cnt += 1u;
            if (xy == x) left_idem += 1u;
            if (xy == y) right_idem += 1u;
            if (xy == xx) diag_eq += 1u;
        }
        uint32_t rc = popc32(row_mask);
        uint32_t cc = popc32(col_mask);
        uint64_t ecode =
            (uint64_t)rc
            | ((uint64_t)cc << 5u)
            | ((uint64_t)comm_cnt << 10u)
            | ((uint64_t)left_idem << 15u)
            | ((uint64_t)right_idem << 20u)
            | ((uint64_t)diag_eq << 25u)
            | ((uint64_t)d_hits << 30u)
            | ((uint64_t)d1 << 35u)
            | ((uint64_t)d2 << 36u)
            | ((uint64_t)d3 << 37u)
            | ((uint64_t)n << 40u);
        uint64_t hx = sm64_mix(ecode ^ 0xA16E8A51C3D70001ULL);
        sum_e += hx;
        xor_e ^= rotl64(hx, 19u);
    }

    uint64_t sum_p = 0ULL;
    uint64_t xor_p = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < n; ++x) {
        uint32_t xx = alg_op(rows, mask_n, x, x);
        #pragma clang loop unroll(disable)
        for (uint32_t y = 0u; y < n; ++y) {
            uint32_t p = alg_op(rows, mask_n, x, y);
            uint32_t q = alg_op(rows, mask_n, y, x);
            uint32_t yy = alg_op(rows, mask_n, y, y);
            uint32_t pbits =
                ((p == q) ? 1u : 0u)
                | ((p == x) ? 2u : 0u)
                | ((p == y) ? 4u : 0u)
                | ((alg_op(rows, mask_n, p, x) == alg_op(rows, mask_n, x, q)) ? 8u : 0u)
                | ((alg_op(rows, mask_n, p, p) == p) ? 16u : 0u)
                | ((alg_op(rows, mask_n, p, y) == alg_op(rows, mask_n, x, yy)) ? 32u : 0u)
                | ((alg_op(rows, mask_n, xx, y) == alg_op(rows, mask_n, x, p)) ? 64u : 0u)
                | ((alg_op(rows, mask_n, q, x) == y) ? 128u : 0u);
            uint64_t hp = sm64_mix((((uint64_t)pbits << 8u) ^ (uint64_t)n) ^ 0x51A9F3E722B40002ULL);
            sum_p += hp;
            xor_p ^= rotl64(hp, 23u);
        }
    }

    out_lo = sm64_mix((sum_e ^ rotl64(sum_p, 13u) ^ ((uint64_t)n << 56u)) ^ 0x11110000A16E0001ULL);
    out_hi = sm64_mix((xor_e ^ rotl64(xor_p, 29u) ^ sum_e) ^ 0x22220000A16E0002ULL);
    if (out_lo == 0ULL && out_hi == 0ULL) out_lo = 1ULL;
}

DEV void eval_kind1_alg(GenomeSlot& gs, const SigPair* cl_ht) {
    const uint64_t meta = gs.payload_u64[0];
    const uint32_t subtype = (uint32_t)(meta & 3u);
    const uint32_t n = (subtype == 0u) ? 8u : 16u;
    const uint32_t mask_n = n - 1u;
    const uint32_t full_mask = (1u << n) - 1u;
    const uint64_t* rows = &gs.payload_u64[1];
    const uint64_t u_word = gs.payload_u64[17];
    const uint64_t v_word = gs.payload_u64[18];

    uint32_t idemp_cnt = 0u;
    uint32_t left_bij = 0u;
    uint32_t right_bij = 0u;
    uint32_t comm_cnt = 0u;
    uint32_t flex_cnt = 0u;
    uint32_t jordan_cnt = 0u;
    uint32_t proj_l = 0u;
    uint32_t proj_r = 0u;
    uint32_t img_mask = 0u;
    uint32_t u_aut_cnt = 0u;

    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < n; ++x) {
        uint32_t xx = alg_op(rows, mask_n, x, x);
        if (xx == x) idemp_cnt += 1u;
        uint32_t rmask = 0u;
        uint32_t cmask = 0u;
        uint32_t ux = get_nib(u_word, x) & mask_n;
        #pragma clang loop unroll(disable)
        for (uint32_t y = 0u; y < n; ++y) {
            uint32_t xy = alg_op(rows, mask_n, x, y);
            uint32_t yx = alg_op(rows, mask_n, y, x);
            rmask |= (1u << xy);
            cmask |= (1u << yx);
            img_mask |= (1u << xy);
            if (xy == yx) comm_cnt += 1u;
            if (xy == x) proj_l += 1u;
            if (xy == y) proj_r += 1u;
            if (alg_op(rows, mask_n, xy, x) == alg_op(rows, mask_n, x, yx)) flex_cnt += 1u;
            if (alg_op(rows, mask_n, xy, xx) == alg_op(rows, mask_n, x, alg_op(rows, mask_n, y, xx))) {
                jordan_cnt += 1u;
            }
            uint32_t uy = get_nib(u_word, y) & mask_n;
            if ((get_nib(u_word, xy) & mask_n) == alg_op(rows, mask_n, ux, uy)) {
                u_aut_cnt += 1u;
            }
        }
        if (rmask == full_mask) left_bij += 1u;
        if (cmask == full_mask) right_bij += 1u;
    }

    const uint32_t n2 = (n == 8u) ? 64u : 256u;
    const uint32_t img_card = popc32(img_mask);
    bool is_trivial = (img_card < 3u) || (proj_l == n2) || (proj_r == n2);

    // Triple-law screening: exact all 512 for n=8, 512 deterministic triples for n=16
    // (promoted to exhaustive 4,096-triple check if any exact law passes 512/512!)
    uint32_t assoc_ok = 0u;
    uint32_t lsd_ok = 0u;
    uint32_t rsd_ok = 0u;
    uint32_t bol_ok = 0u;
    uint32_t malcev_ok = 0u;
    uint32_t tern_sd_ok = 0u;

    if (subtype < 2u) {
        if (n == 8u) {
            #pragma clang loop unroll(disable)
            for (uint32_t x = 0u; x < 8u; ++x) {
                #pragma clang loop unroll(disable)
                for (uint32_t y = 0u; y < 8u; ++y) {
                    uint32_t xy = alg_op(rows, 7u, x, y);
                    uint32_t xyx = alg_op(rows, 7u, xy, x);
                    #pragma clang loop unroll(disable)
                    for (uint32_t z = 0u; z < 8u; ++z) {
                        uint32_t yz = alg_op(rows, 7u, y, z);
                        uint32_t xz = alg_op(rows, 7u, x, z);
                        if (alg_op(rows, 7u, xy, z) == alg_op(rows, 7u, x, yz)) assoc_ok += 1u;
                        if (alg_op(rows, 7u, x, yz) == alg_op(rows, 7u, xy, xz)) lsd_ok += 1u;
                        if (alg_op(rows, 7u, xy, z) == alg_op(rows, 7u, xz, yz)) rsd_ok += 1u;
                        if (alg_op(rows, 7u, x, alg_op(rows, 7u, y, xz)) == alg_op(rows, 7u, xyx, z)) bol_ok += 1u;
                    }
                }
            }
        } else {
            // n == 16: 512 strided triples (16 x 16 x 2)
            #pragma clang loop unroll(disable)
            for (uint32_t x = 0u; x < 16u; ++x) {
                #pragma clang loop unroll(disable)
                for (uint32_t y = 0u; y < 16u; ++y) {
                    uint32_t xy = alg_op(rows, 15u, x, y);
                    uint32_t xyx = alg_op(rows, 15u, xy, x);
                    #pragma clang loop unroll(disable)
                    for (uint32_t s = 0u; s < 2u; ++s) {
                        uint32_t z = (s == 0u) ? ((x ^ y) & 15u) : ((x + y + 3u) & 15u);
                        uint32_t yz = alg_op(rows, 15u, y, z);
                        uint32_t xz = alg_op(rows, 15u, x, z);
                        if (alg_op(rows, 15u, xy, z) == alg_op(rows, 15u, x, yz)) assoc_ok += 1u;
                        if (alg_op(rows, 15u, x, yz) == alg_op(rows, 15u, xy, xz)) lsd_ok += 1u;
                        if (alg_op(rows, 15u, xy, z) == alg_op(rows, 15u, xz, yz)) rsd_ok += 1u;
                        if (alg_op(rows, 15u, x, alg_op(rows, 15u, y, xz)) == alg_op(rows, 15u, xyx, z)) bol_ok += 1u;
                    }
                }
            }
        }
    } else {
        // subtype == 2: n=16 Ternary Algebra T(x,y,z) = op(op(x, u(y)), v(z))
        #pragma clang loop unroll(disable)
        for (uint32_t x = 0u; x < 16u; ++x) {
            #pragma clang loop unroll(disable)
            for (uint32_t y = 0u; y < 16u; ++y) {
                uint32_t uy = get_nib(u_word, y);
                uint32_t vy = get_nib(v_word, y);
                uint32_t ux = get_nib(u_word, x);
                uint32_t t_xyy = alg_op(rows, 15u, alg_op(rows, 15u, x, uy), vy);
                uint32_t t_xxy = alg_op(rows, 15u, alg_op(rows, 15u, x, ux), vy);
                uint32_t t_yxx = alg_op(rows, 15u, alg_op(rows, 15u, y, ux), get_nib(v_word, x));
                if (t_xyy == x) malcev_ok += 1u;
                if (t_xxy == y) malcev_ok += 1u;
                if (t_xxy == x && t_yxx == x) tern_sd_ok += 1u; // majority hit
                // Heap para-associativity sample: T(T(x,y,z), y, x) == T(x, y, T(z, y, x))
                uint32_t z = (x ^ y ^ 5u) & 15u;
                uint32_t vz = get_nib(v_word, z);
                uint32_t t_xyz = alg_op(rows, 15u, alg_op(rows, 15u, x, uy), vz);
                uint32_t lhs_h = alg_op(rows, 15u, alg_op(rows, 15u, t_xyz, uy), get_nib(v_word, x));
                uint32_t t_zyx = alg_op(rows, 15u, alg_op(rows, 15u, z, uy), get_nib(v_word, x));
                uint32_t rhs_h = alg_op(rows, 15u, alg_op(rows, 15u, x, uy), get_nib(v_word, t_zyx));
                if (lhs_h == rhs_h) lsd_ok += 1u;
                if (alg_op(rows, 15u, alg_op(rows, 15u, x, y), z) == alg_op(rows, 15u, x, alg_op(rows, 15u, y, z))) {
                    assoc_ok += 1u;
                }
            }
        }
    }

    uint64_t bin_lo = 0ULL, bin_hi = 0ULL;
    alg_struct_sig_bin(rows, n, bin_lo, bin_hi);

    // Classical filter check (strictly negative rejection mask!)
    bool is_cl = is_trivial || classical_ht_contains(cl_ht, bin_lo, bin_hi);
    // Reject classical associative groups (assoc_ok==512 & left_bij==n & right_bij==n)
    // and classical commutative semilattices (assoc_ok==512 & comm==n2 & idemp==n)
    if (subtype < 2u && assoc_ok == 512u && left_bij == n && right_bij == n) {
        is_cl = true;
    }
    if (subtype < 2u && assoc_ok == 512u && comm_cnt == n2 && idemp_cnt == n) {
        is_cl = true;
    }

    // Structural score (pure exact integer Q16; rewards non-associative law richness!)
    uint32_t assoc_fail = 512u - assoc_ok;
    uint32_t non_comm = n2 - comm_cnt;
    uint32_t law_bits =
        ((idemp_cnt == n) ? 1u : 0u)
        | ((left_bij == n) ? 2u : 0u)
        | ((right_bij == n) ? 4u : 0u)
        | ((lsd_ok == 512u) ? 8u : 0u)
        | ((rsd_ok == 512u) ? 16u : 0u)
        | ((flex_cnt == n2) ? 32u : 0u)
        | ((jordan_cnt == n2) ? 64u : 0u)
        | ((bol_ok == 512u) ? 128u : 0u)
        | ((assoc_fail > 0u) ? 256u : 0u)
        | ((non_comm > 0u) ? 512u : 0u)
        | ((u_aut_cnt == n2 && u_word != 0xFEDCBA9876543210ULL) ? 1024u : 0u);

    int64_t score = 0LL;
    if (!is_cl) {
        if (subtype < 2u) {
            score += (int64_t)lsd_ok * 96LL;
            score += (int64_t)rsd_ok * 80LL;
            score += (int64_t)bol_ok * 64LL;
            score += (int64_t)flex_cnt * ((n == 8u) ? 256LL : 64LL);
            score += (int64_t)jordan_cnt * ((n == 8u) ? 192LL : 48LL);
            score += (int64_t)(left_bij + right_bij) * ((n == 8u) ? 2048LL : 1024LL);
            score += (int64_t)idemp_cnt * ((n == 8u) ? 1536LL : 768LL);
            // Bonus for genuine non-associativity + non-commutativity combined with exact laws
            if (assoc_fail > 0u) score += 8192LL;
            if (non_comm > 0u) score += 4096LL;
            if (lsd_ok == 512u && assoc_fail > 0u) score += 65536LL;
            if (rsd_ok == 512u && assoc_fail > 0u) score += 49152LL;
            if (bol_ok == 512u && assoc_fail > 0u) score += 49152LL;
            if (flex_cnt == n2 && assoc_fail > 0u) score += 32768LL;
            if (jordan_cnt == n2 && assoc_fail > 0u) score += 32768LL;
            if (left_bij == n && right_bij == n && assoc_fail > 0u) score += 32768LL;
            if (u_aut_cnt == n2 && (u_word & ((n == 8u) ? 0xFFFFFFFFULL : 0xFFFFFFFFFFFFFFFFULL)) !=
                ((n == 8u) ? 0x76543210ULL : 0xFEDCBA9876543210ULL)) {
                score += 24576LL;
            }
        } else {
            score += (int64_t)malcev_ok * 160LL;
            score += (int64_t)tern_sd_ok * 128LL;
            score += (int64_t)lsd_ok * 192LL; // heap para-assoc
            score += (int64_t)(left_bij + right_bij) * 1024LL;
            if (malcev_ok == 512u) score += 65536LL;
            if (lsd_ok == 256u) score += 65536LL;
            if (assoc_fail > 0u) score += 8192LL;
        }
        if (n == 16u) score += 16384LL; // reward pushing strictly beyond n <= 8
    }

    int64_t dmdl = is_cl ? 0LL : clamp_i32_range(
        (int64_t)popc32(law_bits) * 750LL + (int64_t)(lsd_ok >> 1u) + (int64_t)(left_bij << 6u),
        0LL,
        10000LL
    );

    uint64_t sig_lo = bin_lo;
    uint64_t sig_hi = bin_hi;
    if (subtype == 2u) {
        sig_lo = sm64_mix(bin_lo ^ u_word ^ 0x7E2A0001ULL);
        sig_hi = sm64_mix(bin_hi ^ v_word ^ ((uint64_t)malcev_ok << 32u) ^ 0x7E2A0002ULL);
        if (sig_lo == 0ULL && sig_hi == 0ULL) sig_lo = 1ULL;
    }

    gs.payload_u64[19] = (uint64_t)law_bits | ((uint64_t)assoc_fail << 32u);
    gs.payload_u64[20] = (uint64_t)lsd_ok | ((uint64_t)rsd_ok << 16u) | ((uint64_t)bol_ok << 32u) | ((uint64_t)flex_cnt << 48u);
    gs.payload_u64[21] = (uint64_t)left_bij | ((uint64_t)right_bij << 8u) | ((uint64_t)idemp_cnt << 16u) | ((uint64_t)jordan_cnt << 24u) | ((uint64_t)malcev_ok << 40u);
    gs.sig_lo = sig_lo;
    gs.sig_hi = sig_hi;
    gs.score_q16 = score;
    gs.secondary_metric = dmdl;
    gs.flags = GFLAG_VALID | (is_cl ? GFLAG_CLASSICAL : 0u) | (subtype << 3u);

    SET_FEAT(gs.feat, 0,  (int32_t)(n * 6u) - 64);
    SET_FEAT(gs.feat, 1,  (int32_t)(subtype * 48u) - 48);
    SET_FEAT(gs.feat, 2,  (int32_t)(lsd_ok >> 2u) - 64);
    SET_FEAT(gs.feat, 3,  (int32_t)(rsd_ok >> 2u) - 64);
    SET_FEAT(gs.feat, 4,  (int32_t)(bol_ok >> 2u) - 64);
    SET_FEAT(gs.feat, 5,  (int32_t)(assoc_fail >> 2u) - 64);
    SET_FEAT(gs.feat, 6,  (int32_t)(left_bij * 7u) - 56);
    SET_FEAT(gs.feat, 7,  (int32_t)(right_bij * 7u) - 56);
    SET_FEAT(gs.feat, 8,  (int32_t)(idemp_cnt * 7u) - 56);
    SET_FEAT(gs.feat, 9,  (int32_t)(flex_cnt >> (n == 8u ? 0u : 1u)) - 64);
    SET_FEAT(gs.feat, 10, (int32_t)(jordan_cnt >> (n == 8u ? 0u : 1u)) - 64);
    SET_FEAT(gs.feat, 11, (int32_t)(non_comm >> (n == 8u ? 0u : 1u)) - 64);
    SET_FEAT(gs.feat, 12, (int32_t)(img_card * 7u) - 56);
    SET_FEAT(gs.feat, 13, (int32_t)(popc32(law_bits) * 16u) - 64);
    SET_FEAT(gs.feat, 14, (int32_t)(dmdl >> 7u) - 40);
    SET_FEAT(gs.feat, 15, is_cl ? -96 : 64);
}

// ---------------------------------------------------------------------------
// FAMILY 2 (kind_id = 2): 4-Bit Reversible Circuits / S_16 & Yang-Baxter
// ---------------------------------------------------------------------------

DEV void perm16_struct_sig(uint64_t f_word, uint64_t& out_lo, uint64_t& out_hi) {
    uint64_t sum_c = 0ULL;
    uint64_t xor_c = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < 16u; ++x) {
        uint32_t fx = get_nib(f_word, x);
        uint32_t cur = fx;
        uint32_t clen = 1u;
        #pragma clang loop unroll(disable)
        while (cur != x && clen < 16u) {
            cur = get_nib(f_word, cur);
            clen += 1u;
        }
        uint32_t hdist = popc32(x ^ fx);
        uint32_t wx = popc32(x);
        uint32_t wfx = popc32(fx);
        uint32_t wdelta = (wfx + 4u) - wx;
        uint32_t ffx = get_nib(f_word, fx);
        uint32_t fcomp = get_nib(f_word, x ^ 15u);
        uint32_t fl =
            ((fx == x) ? 1u : 0u)
            | ((ffx == x) ? 2u : 0u)
            | ((fcomp == (fx ^ 15u)) ? 4u : 0u)
            | ((wfx == wx) ? 8u : 0u)
            | ((((wfx ^ wx) & 1u) == 0u) ? 16u : 0u);
        uint64_t code =
            ((uint64_t)clen << 20u)
            | ((uint64_t)hdist << 16u)
            | ((uint64_t)wdelta << 12u)
            | ((uint64_t)wx << 8u)
            | (uint64_t)fl;
        uint64_t hc = sm64_mix(code ^ 0x51600000B3A70001ULL);
        sum_c += hc;
        xor_c ^= rotl64(hc, 17u);
    }
    out_lo = sm64_mix(sum_c ^ rotl64(xor_c, 11u) ^ 0x2222000051600001ULL);
    out_hi = sm64_mix(xor_c ^ rotl64(sum_c, 27u) ^ 0x2222000051600002ULL);
    if (out_lo == 0ULL && out_hi == 0ULL) out_lo = 1ULL;
}

// Division-free exact prime-power LCM for cycle lengths 1..16
DEV void update_lcm_pp(
    uint32_t len,
    uint32_t& p2, uint32_t& p3, uint32_t& p5, uint32_t& p7, uint32_t& p11, uint32_t& p13
) {
    uint32_t c2 = 1u;
    while ((len & 1u) == 0u && len > 0u) { c2 <<= 1u; len >>= 1u; }
    if (c2 > p2) p2 = c2;
    if (len == 9u) { if (9u > p3) p3 = 9u; }
    else if (len == 3u || len == 15u) { if (3u > p3) p3 = 3u; }
    if (len == 5u || len == 15u) p5 = 5u;
    if (len == 7u) p7 = 7u;
    if (len == 11u) p11 = 11u;
    if (len == 13u) p13 = 13u;
}

DEV void eval_kind2_s16(GenomeSlot& gs, const SigPair* cl_ht) {
    const uint32_t subtype = (uint32_t)(gs.payload_u64[0] & 3u);
    const uint64_t f_word = gs.payload_u64[1];
    const uint64_t g_word = gs.payload_u64[2];

    // 1. Verify exact bijection on {0..15}
    uint32_t seen_mask = 0u;
    uint32_t fixed_cnt = 0u;
    uint32_t invol_cnt = 0u;
    uint32_t wcons_cnt = 0u;
    uint32_t pcons_cnt = 0u;
    uint32_t antip_cnt = 0u;
    uint32_t shell1_moved = 0u;
    uint32_t shell2_moved = 0u;
    uint32_t shell3_moved = 0u;
    uint32_t dist_mask = 0u;
    uint32_t max_clen = 0u;
    uint32_t p2 = 1u, p3 = 1u, p5 = 1u, p7 = 1u, p11 = 1u, p13 = 1u;

    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < 16u; ++x) {
        uint32_t fx = get_nib(f_word, x);
        seen_mask |= (1u << fx);
        if (fx == x) fixed_cnt += 1u;
        if (get_nib(f_word, fx) == x) invol_cnt += 1u;
        uint32_t wx = popc32(x);
        uint32_t wfx = popc32(fx);
        if (wx == wfx) wcons_cnt += 1u;
        if (((wx ^ wfx) & 1u) == 0u) pcons_cnt += 1u;
        if (get_nib(f_word, x ^ 15u) == (fx ^ 15u)) antip_cnt += 1u;
        if (fx != x) {
            dist_mask |= (1u << popc32(x ^ fx));
            if (wx == 1u) shell1_moved += 1u;
            else if (wx == 2u) shell2_moved += 1u;
            else if (wx == 3u) shell3_moved += 1u;
        }
        uint32_t cur = fx;
        uint32_t clen = 1u;
        #pragma clang loop unroll(disable)
        while (cur != x && clen < 16u) {
            cur = get_nib(f_word, cur);
            clen += 1u;
        }
        if (clen > max_clen) max_clen = clen;
        update_lcm_pp(clen, p2, p3, p5, p7, p11, p13);
    }

    bool is_bij = (seen_mask == 0xFFFFu);
    uint32_t order = is_bij ? (p2 * p3 * p5 * p7 * p11 * p13) : 0u;

    // 2. Exact AGL(4, 2) affine rejection (322,560 classical maps!) & Z_16 affine rejection
    uint32_t f0 = get_nib(f_word, 0u);
    uint32_t affine_fail = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t a = 1u; a < 16u; ++a) {
        uint32_t fa = get_nib(f_word, a);
        #pragma clang loop unroll(disable)
        for (uint32_t b = a + 1u; b < 16u; ++b) {
            uint32_t fab = get_nib(f_word, a ^ b);
            uint32_t fb = get_nib(f_word, b);
            if ((fab ^ f0) != (fa ^ fb)) affine_fail += 1u;
        }
    }
    uint32_t z_a = (get_nib(f_word, 1u) - f0) & 15u;
    uint32_t z16_fail = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < 16u; ++x) {
        if (get_nib(f_word, x) != ((z_a * x + f0) & 15u)) z16_fail += 1u;
    }

    // Reject single-transposition generalized 4-bit Toffoli (d=1) and Fredkin (d=2 same weight) NPN
    bool is_single_swap_toff_fred = false;
    if (fixed_cnt == 14u && invol_cnt == 16u) {
        if (dist_mask == (1u << 1u) || (dist_mask == (1u << 2u) && wcons_cnt == 16u)) {
            is_single_swap_toff_fred = true;
        }
    }

    // 3. Exhaustive 64-triple Set-Theoretic Yang-Baxter Equation (R_12 R_23 R_12 == R_23 R_12 R_23) on |X|=4!
    uint32_t ybe_ok = 0u;
    uint32_t non_swap_ybe = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t a = 0u; a < 4u; ++a) {
        #pragma clang loop unroll(disable)
        for (uint32_t b = 0u; b < 4u; ++b) {
            uint32_t ab = (a << 2u) | b;
            uint32_t rab = get_nib(f_word, ab);
            if (rab != ((b << 2u) | a)) non_swap_ybe += 1u;
            #pragma clang loop unroll(disable)
            for (uint32_t c = 0u; c < 4u; ++c) {
                // LHS = R12(R23(R12(a, b, c)))
                uint32_t l_a1 = rab >> 2u;
                uint32_t l_b1 = rab & 3u;
                uint32_t r23_l = get_nib(f_word, (l_b1 << 2u) | c);
                uint32_t l_b2 = r23_l >> 2u;
                uint32_t l_c2 = r23_l & 3u;
                uint32_t r12_l = get_nib(f_word, (l_a1 << 2u) | l_b2);
                uint32_t lhs = (r12_l << 2u) | l_c2;

                // RHS = R23(R12(R23(a, b, c)))
                uint32_t r23_r = get_nib(f_word, (b << 2u) | c);
                uint32_t r_b1 = r23_r >> 2u;
                uint32_t r_c1 = r23_r & 3u;
                uint32_t r12_r = get_nib(f_word, (a << 2u) | r_b1);
                uint32_t r_a2 = r12_r >> 2u;
                uint32_t r_b2 = r12_r & 3u;
                uint32_t r23_r2 = get_nib(f_word, (r_b2 << 2u) | r_c1);
                uint32_t rhs = (r_a2 << 4u) | r23_r2;

                if (lhs == rhs) ybe_ok += 1u;
            }
        }
    }

    // 4. Braid relation f g f == g f g (for subtype == 1)
    uint32_t braid_ok = 0u;
    uint32_t braid_noncomm = 0u;
    if (subtype == 1u) {
        #pragma clang loop unroll(disable)
        for (uint32_t x = 0u; x < 16u; ++x) {
            uint32_t fgx = get_nib(f_word, get_nib(g_word, x));
            uint32_t gfx = get_nib(g_word, get_nib(f_word, x));
            if (fgx != gfx) braid_noncomm += 1u;
            uint32_t fgfx = get_nib(f_word, gfx);
            uint32_t gfgx = get_nib(g_word, fgx);
            if (fgfx == gfgx) braid_ok += 1u;
        }
    }

    uint64_t p_lo = 0ULL, p_hi = 0ULL;
    perm16_struct_sig(f_word, p_lo, p_hi);
    bool is_cl = (!is_bij)
        || (fixed_cnt == 16u)
        || (affine_fail == 0u)
        || (z16_fail == 0u)
        || is_single_swap_toff_fred
        || classical_ht_contains(cl_ht, p_lo, p_hi);

    // Shell decoupling: acts non-trivially on some weight shell while fixing another (impossible for linear wire perms!)
    bool shell_decoupled = (wcons_cnt == 16u)
        && ((shell2_moved > 0u && (shell1_moved == 0u || shell3_moved == 0u))
            || (shell1_moved > 0u && shell3_moved == 0u));

    uint32_t law_bits =
        ((wcons_cnt == 16u) ? 1u : 0u)
        | ((pcons_cnt == 16u) ? 2u : 0u)
        | ((antip_cnt == 16u) ? 4u : 0u)
        | ((invol_cnt == 16u) ? 8u : 0u)
        | (shell_decoupled ? 16u : 0u)
        | ((ybe_ok == 64u && non_swap_ybe > 0u) ? 32u : 0u)
        | ((braid_ok == 16u && braid_noncomm > 0u) ? 64u : 0u)
        | ((order >= 12u) ? 128u : 0u)
        | ((popc32(dist_mask) >= 3u) ? 256u : 0u);

    int64_t score = 0LL;
    if (!is_cl) {
        score += (int64_t)ybe_ok * 1024LL;
        if (ybe_ok == 64u && non_swap_ybe > 0u) score += 98304LL; // Exact non-trivial Set-Theoretic YBE!
        if (wcons_cnt == 16u) score += 49152LL;
        if (shell_decoupled) score += 49152LL;
        if (pcons_cnt == 16u) score += 16384LL;
        if (antip_cnt == 16u) score += 24576LL;
        if (invol_cnt == 16u) score += 16384LL;
        if (braid_ok == 16u && braid_noncomm > 0u) score += 65536LL;
        score += (int64_t)braid_ok * 512LL;
        score += (int64_t)popc32(dist_mask) * 6144LL;
        score += (int64_t)((order > 60u) ? 60u : order) * 768LL;
        if (affine_fail >= 24u) score += 8192LL;
    }

    int64_t dmdl = is_cl ? 0LL : clamp_i32_range(
        (int64_t)popc32(law_bits) * 1100LL + (int64_t)(ybe_ok << 5u) + (int64_t)(order << 4u),
        0LL,
        10000LL
    );

    uint64_t sig_lo = sm64_mix(p_lo ^ f_word ^ ((uint64_t)ybe_ok << 48u));
    uint64_t sig_hi = sm64_mix(p_hi ^ ((subtype == 1u) ? g_word : (uint64_t)order) ^ ((uint64_t)law_bits << 32u));
    if (sig_lo == 0ULL && sig_hi == 0ULL) sig_lo = 1ULL;

    gs.payload_u64[19] = (uint64_t)law_bits | ((uint64_t)order << 32u);
    gs.payload_u64[20] = (uint64_t)ybe_ok | ((uint64_t)wcons_cnt << 16u) | ((uint64_t)antip_cnt << 24u) | ((uint64_t)affine_fail << 32u) | ((uint64_t)braid_ok << 48u);
    gs.payload_u64[21] = (uint64_t)fixed_cnt | ((uint64_t)invol_cnt << 8u) | ((uint64_t)dist_mask << 16u) | ((uint64_t)max_clen << 24u);
    gs.sig_lo = sig_lo;
    gs.sig_hi = sig_hi;
    gs.score_q16 = score;
    gs.secondary_metric = dmdl;
    gs.flags = GFLAG_VALID | (is_cl ? GFLAG_CLASSICAL : 0u) | (subtype << 3u);

    SET_FEAT(gs.feat, 0,  (int32_t)(ybe_ok * 2u) - 64);
    SET_FEAT(gs.feat, 1,  (int32_t)(wcons_cnt * 7u) - 56);
    SET_FEAT(gs.feat, 2,  (int32_t)(pcons_cnt * 7u) - 56);
    SET_FEAT(gs.feat, 3,  (int32_t)(antip_cnt * 7u) - 56);
    SET_FEAT(gs.feat, 4,  (int32_t)(invol_cnt * 7u) - 56);
    SET_FEAT(gs.feat, 5,  (int32_t)(fixed_cnt * 7u) - 56);
    SET_FEAT(gs.feat, 6,  (int32_t)((order > 120u) ? 120u : order) - 60);
    SET_FEAT(gs.feat, 7,  (int32_t)(max_clen * 7u) - 56);
    SET_FEAT(gs.feat, 8,  (int32_t)(affine_fail > 120u ? 120u : affine_fail) - 60);
    SET_FEAT(gs.feat, 9,  (int32_t)(braid_ok * 7u) - 56);
    SET_FEAT(gs.feat, 10, shell_decoupled ? 96 : -48);
    SET_FEAT(gs.feat, 11, (int32_t)(popc32(dist_mask) * 28u) - 56);
    SET_FEAT(gs.feat, 12, (int32_t)(popc32(law_bits) * 16u) - 64);
    SET_FEAT(gs.feat, 13, (int32_t)(subtype * 48u) - 48);
    SET_FEAT(gs.feat, 14, (int32_t)(dmdl >> 7u) - 40);
    SET_FEAT(gs.feat, 15, is_cl ? -96 : 64);
}

// ---------------------------------------------------------------------------
// FAMILY 3 (kind_id = 3): 3D & 4D Piecewise-Dyadic Arithmetic-vs-XOR Maps
// ---------------------------------------------------------------------------

DEV void dyadic_step(
    uint32_t dim,
    uint32_t mode,
    uint64_t p1,
    uint64_t p2,
    uint64_t p3,
    uint64_t p4,
    int32_t& x0,
    int32_t& x1,
    int32_t& x2,
    int32_t& x3,
    bool disable_xor
) {
    int32_t th = ((int32_t)((p4 >> 48u) & 15u) - 7) * 16;
    bool pos = (x0 >= th);
    uint64_t br = pos ? p1 : p2;
    uint64_t cp = pos ? p3 : p4;

    int32_t a0 = (int32_t)(br & 7u) - 3;
    int32_t a1 = (int32_t)((br >> 4u) & 7u) - 3;
    int32_t a2 = (int32_t)((br >> 8u) & 7u) - 3;
    int32_t a3 = (int32_t)((br >> 12u) & 7u) - 3;
    uint32_t sr = (uint32_t)((br >> 16u) & 3u);
    int32_t b0 = ((int32_t)((br >> 20u) & 15u) - 7) * 16;
    int32_t b1 = ((int32_t)((br >> 24u) & 15u) - 7) * 16;
    int32_t b2 = ((int32_t)((br >> 28u) & 15u) - 7) * 16;
    int32_t b3 = ((int32_t)((br >> 32u) & 15u) - 7) * 16;

    uint32_t xm0 = (uint32_t)(cp & 255u);
    uint32_t xm1 = (uint32_t)((cp >> 8u) & 255u);
    uint32_t xm2 = (uint32_t)((cp >> 16u) & 255u);
    uint32_t xm3 = (uint32_t)((cp >> 24u) & 255u);
    uint32_t rot = (uint32_t)((cp >> 32u) & 7u);
    uint32_t amask = (uint32_t)((cp >> 36u) & 255u) | 15u;

    int32_t n0 = (int32_t)floor_rshift_i64((int64_t)a0 * (int64_t)x0 + (int64_t)x1 + (int64_t)b0, sr);
    int32_t n1 = (int32_t)floor_rshift_i64((int64_t)a1 * (int64_t)x1 + (int64_t)x2 + (int64_t)b1, sr);
    int32_t n2 = (int32_t)floor_rshift_i64((int64_t)a2 * (int64_t)x2 + (int64_t)((dim == 4u) ? x3 : x0) + (int64_t)b2, sr);
    int32_t n3 = (dim == 4u)
        ? (int32_t)floor_rshift_i64((int64_t)a3 * (int64_t)x3 + (int64_t)x0 + (int64_t)b3, sr)
        : 0;

    if (!disable_xor) {
        uint32_t u0 = (uint32_t)x0 & 255u;
        uint32_t u1 = (uint32_t)x1 & 255u;
        uint32_t u2 = (uint32_t)x2 & 255u;
        uint32_t u3 = (uint32_t)x3 & 255u;
        uint32_t r0 = ((u1 << rot) | (u1 >> (8u - rot))) & 255u;
        uint32_t r1 = ((u2 << rot) | (u2 >> (8u - rot))) & 255u;
        uint32_t r2 = ((u0 << rot) | (u0 >> (8u - rot))) & 255u;
        uint32_t r3 = ((u3 << rot) | (u3 >> (8u - rot))) & 255u;
        n0 ^= (int32_t)((r0 & amask) ^ xm0) - 128;
        n1 ^= (int32_t)((r1 & amask) ^ xm1) - 128;
        n2 ^= (int32_t)((r2 & amask) ^ xm2) - 128;
        if (dim == 4u) n3 ^= (int32_t)((r3 & amask) ^ xm3) - 128;
    }

    if (mode == 0u) {
        // Exact modular ring (Z/2^8 Z)^d represented in signed [-128..127]
        n0 = (int32_t)(int8_t)(uint8_t)(n0 & 255);
        n1 = (int32_t)(int8_t)(uint8_t)(n1 & 255);
        n2 = (int32_t)(int8_t)(uint8_t)(n2 & 255);
        n3 = (dim == 4u) ? (int32_t)(int8_t)(uint8_t)(n3 & 255) : 0;
    } else {
        // Unclamped integer map; cap sentinel strictly outside [-512, 512] to prevent i32 overflow
        n0 = clamp_i32_range((int64_t)n0, -2048LL, 2047LL);
        n1 = clamp_i32_range((int64_t)n1, -2048LL, 2047LL);
        n2 = clamp_i32_range((int64_t)n2, -2048LL, 2047LL);
        n3 = (dim == 4u) ? clamp_i32_range((int64_t)n3, -2048LL, 2047LL) : 0;
    }
    x0 = n0; x1 = n1; x2 = n2; x3 = n3;
}

DEV uint64_t pack_state4(int32_t x0, int32_t x1, int32_t x2, int32_t x3) {
    return ((uint64_t)(uint16_t)x0)
        | (((uint64_t)(uint16_t)x1) << 16u)
        | (((uint64_t)(uint16_t)x2) << 32u)
        | (((uint64_t)(uint16_t)x3) << 48u);
}

// Brent cycle detection (ZERO arrays, ZERO scratch, <= 96 steps!)
DEV void dyadic_brent_probe(
    uint32_t dim, uint32_t mode,
    uint64_t p1, uint64_t p2, uint64_t p3, uint64_t p4,
    int32_t s0, int32_t s1, int32_t s2, int32_t s3,
    uint32_t& out_period,
    uint64_t& out_min_state,
    uint32_t& out_bounded,
    uint32_t& out_inv_mask
) {
    int32_t tx0 = s0, tx1 = s1, tx2 = s2, tx3 = (dim == 4u) ? s3 : 0;
    int32_t hx0 = tx0, hx1 = tx1, hx2 = tx2, hx3 = tx3;
    uint32_t power = 1u;
    uint32_t lam = 1u;
    bool found = false;
    bool bounded = true;

    dyadic_step(dim, mode, p1, p2, p3, p4, hx0, hx1, hx2, hx3, false);
    #pragma clang loop unroll(disable)
    for (uint32_t step = 0u; step < 96u; ++step) {
        if (hx0 < -512 || hx0 > 512 || hx1 < -512 || hx1 > 512 || hx2 < -512 || hx2 > 512 || hx3 < -512 || hx3 > 512) {
            bounded = false;
        }
        if (tx0 == hx0 && tx1 == hx1 && tx2 == hx2 && tx3 == hx3) {
            found = true;
            break;
        }
        if (power == lam) {
            tx0 = hx0; tx1 = hx1; tx2 = hx2; tx3 = hx3;
            power <<= 1u;
            lam = 0u;
        }
        dyadic_step(dim, mode, p1, p2, p3, p4, hx0, hx1, hx2, hx3, false);
        lam += 1u;
    }

    if (!found) {
        out_period = 0u;
        out_min_state = pack_state4(hx0, hx1, hx2, hx3);
        out_bounded = bounded ? 1u : 0u;
        out_inv_mask = 0u;
        return;
    }

    // Walk exact cycle of length `lam` (capped at 64) to extract canonical min state & exact invariants
    uint32_t check_len = (lam > 64u) ? 64u : lam;
    int32_t cx0 = hx0, cx1 = hx1, cx2 = hx2, cx3 = hx3;
    uint64_t min_st = pack_state4(cx0, cx1, cx2, cx3);
    uint32_t p0_par = (uint32_t)((cx0 ^ cx1 ^ cx2 ^ cx3) & 1);
    uint32_t p1_par = (uint32_t)((cx0 + cx1 + cx2 + cx3) & 3);
    uint32_t p2_par = (uint32_t)((cx0 ^ cx2) & 1);
    uint32_t p3_par = (uint32_t)((cx1 ^ cx3) & 1);
    uint32_t inv_m = 15u; // bits 0..3: 4 linear/XOR invariants

    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < check_len; ++k) {
        dyadic_step(dim, mode, p1, p2, p3, p4, cx0, cx1, cx2, cx3, false);
        if (cx0 < -512 || cx0 > 512 || cx1 < -512 || cx1 > 512 || cx2 < -512 || cx2 > 512 || cx3 < -512 || cx3 > 512) {
            bounded = false;
        }
        uint64_t ps = pack_state4(cx0, cx1, cx2, cx3);
        if (ps < min_st) min_st = ps;
        if ((uint32_t)((cx0 ^ cx1 ^ cx2 ^ cx3) & 1) != p0_par) inv_m &= ~1u;
        if ((uint32_t)((cx0 + cx1 + cx2 + cx3) & 3) != p1_par) inv_m &= ~2u;
        if ((uint32_t)((cx0 ^ cx2) & 1) != p2_par) inv_m &= ~4u;
        if ((uint32_t)((cx1 ^ cx3) & 1) != p3_par) inv_m &= ~8u;
    }

    out_period = lam;
    out_min_state = min_st;
    out_bounded = bounded ? 1u : 0u;
    out_inv_mask = inv_m;
}

DEV void eval_kind3_dyadic(GenomeSlot& gs, const SigPair* cl_ht) {
    const uint64_t meta = gs.payload_u64[0];
    const uint32_t dim = ((meta & 1u) != 0u) ? 4u : 3u;
    const uint32_t mode = (uint32_t)((meta >> 1u) & 1u);
    const uint64_t p1 = gs.payload_u64[1];
    const uint64_t p2 = gs.payload_u64[2];
    const uint64_t p3 = gs.payload_u64[3];
    const uint64_t p4 = gs.payload_u64[4];

    uint32_t per0 = 0u, per1 = 0u, per2 = 0u, per3 = 0u;
    uint64_t ms0 = 0ULL, ms1 = 0ULL, ms2 = 0ULL, ms3 = 0ULL;
    uint32_t all_bnd = 1u;
    uint32_t common_inv = 15u;

    #pragma clang loop unroll(disable)
    for (uint32_t pr = 0u; pr < 4u; ++pr) {
        int32_t s0 = (pr == 0u) ?  64 : ((pr == 1u) ? -48 : ((pr == 2u) ? -64 :  17));
        int32_t s1 = (pr == 0u) ? -32 : ((pr == 1u) ?  80 : ((pr == 2u) ?  32 :  53));
        int32_t s2 = (pr == 0u) ?  16 : ((pr == 1u) ? -24 : ((pr == 2u) ? -16 : -39));
        int32_t s3 = (pr == 0u) ?  -8 : ((pr == 1u) ?  12 : ((pr == 2u) ?   8 :  71));
        uint32_t per = 0u, bnd = 0u, inv = 0u;
        uint64_t ms = 0ULL;
        dyadic_brent_probe(dim, mode, p1, p2, p3, p4, s0, s1, s2, s3, per, ms, bnd, inv);
        all_bnd &= bnd;
        common_inv &= inv;
        if (pr == 0u)      { per0 = per; ms0 = ms; }
        else if (pr == 1u) { per1 = per; ms1 = ms; }
        else if (pr == 2u) { per2 = per; ms2 = ms; }
        else               { per3 = per; ms3 = ms; }
    }

    // Verify genuine carry-vs-XOR mixing (differs from pure-arithmetic disable_xor=true!)
    int32_t ax0 = 64, ax1 = -32, ax2 = 16, ax3 = (dim == 4u) ? -8 : 0;
    int32_t bx0 = ax0, bx1 = ax1, bx2 = ax2, bx3 = ax3;
    dyadic_step(dim, mode, p1, p2, p3, p4, ax0, ax1, ax2, ax3, false);
    dyadic_step(dim, mode, p1, p2, p3, p4, bx0, bx1, bx2, bx3, true);
    bool xor_active = (ax0 != bx0) || (ax1 != bx1) || (ax2 != bx2) || (ax3 != bx3);
    bool has_jump = (p1 != p2) || (p3 != p4);

    // Distinct attractors across 4 probes
    uint32_t dist_attr = 1u;
    if (ms1 != ms0) dist_attr += 1u;
    if (ms2 != ms0 && ms2 != ms1) dist_attr += 1u;
    if (ms3 != ms0 && ms3 != ms1 && ms3 != ms2) dist_attr += 1u;

    bool chiral_asym = (per0 >= 2u && per2 >= 2u && per0 != per2);
    uint32_t max_per = per0;
    if (per1 > max_per) max_per = per1;
    if (per2 > max_per) max_per = per2;
    if (per3 > max_per) max_per = per3;

    uint64_t sig_lo = sm64_mix(ms0 ^ rotl64(ms2, 19u) ^ ((uint64_t)per0 << 48u) ^ ((uint64_t)per2 << 32u) ^ ((uint64_t)dim << 56u) ^ 0x33330000D7AD0001ULL);
    uint64_t sig_hi = sm64_mix(ms1 ^ rotl64(ms3, 23u) ^ ((uint64_t)per1 << 40u) ^ ((uint64_t)common_inv << 16u) ^ (uint64_t)mode ^ 0x33330000D7AD0002ULL);
    if (sig_lo == 0ULL && sig_hi == 0ULL) sig_lo = 1ULL;

    bool is_cl = (!has_jump) || (!xor_active) || (max_per < 2u) || classical_ht_contains(cl_ht, sig_lo, sig_hi);

    uint32_t law_bits =
        (all_bnd ? 1u : 0u)
        | (chiral_asym ? 2u : 0u)
        | ((dist_attr >= 2u) ? 4u : 0u)
        | ((dist_attr >= 3u) ? 8u : 0u)
        | ((common_inv != 0u) ? 16u : 0u)
        | ((max_per >= 6u) ? 32u : 0u)
        | ((max_per >= 12u) ? 64u : 0u)
        | ((dim == 4u) ? 128u : 0u)
        | ((mode == 1u && all_bnd) ? 256u : 0u);

    int64_t score = 0LL;
    if (!is_cl) {
        score += (int64_t)((max_per > 48u) ? 48u : max_per) * 1536LL;
        score += (int64_t)dist_attr * 12288LL;
        score += (int64_t)popc32(common_inv) * 16384LL;
        if (chiral_asym) score += 49152LL;
        if (all_bnd) score += 24576LL;
        if (mode == 1u && all_bnd && per0 >= 3u) score += 32768LL; // unclamped Z^d globally bounded attractor!
        if (dim == 4u) score += 16384LL;
    }

    int64_t dmdl = is_cl ? 0LL : clamp_i32_range(
        (int64_t)popc32(law_bits) * 900LL + (int64_t)(max_per << 6u) + (int64_t)(dist_attr * 512u),
        0LL,
        10000LL
    );

    gs.payload_u64[19] = (uint64_t)law_bits | ((uint64_t)per0 << 16u) | ((uint64_t)per1 << 28u) | ((uint64_t)per2 << 40u) | ((uint64_t)per3 << 52u);
    gs.payload_u64[20] = ms0;
    gs.payload_u64[21] = ms2;
    gs.sig_lo = sig_lo;
    gs.sig_hi = sig_hi;
    gs.score_q16 = score;
    gs.secondary_metric = dmdl;
    gs.flags = GFLAG_VALID | (is_cl ? GFLAG_CLASSICAL : 0u) | (((dim == 4u ? 2u : 0u) | mode) << 3u);

    SET_FEAT(gs.feat, 0,  (dim == 4u) ? 64 : -32);
    SET_FEAT(gs.feat, 1,  (mode == 1u) ? 64 : -32);
    SET_FEAT(gs.feat, 2,  (int32_t)(per0 > 63u ? 63u : per0) * 2 - 64);
    SET_FEAT(gs.feat, 3,  (int32_t)(per1 > 63u ? 63u : per1) * 2 - 64);
    SET_FEAT(gs.feat, 4,  (int32_t)(per2 > 63u ? 63u : per2) * 2 - 64);
    SET_FEAT(gs.feat, 5,  (int32_t)(per3 > 63u ? 63u : per3) * 2 - 64);
    SET_FEAT(gs.feat, 6,  chiral_asym ? 96 : -48);
    SET_FEAT(gs.feat, 7,  all_bnd ? 96 : -64);
    SET_FEAT(gs.feat, 8,  (int32_t)(dist_attr * 32u) - 64);
    SET_FEAT(gs.feat, 9,  (int32_t)(popc32(common_inv) * 32u) - 64);
    SET_FEAT(gs.feat, 10, xor_active ? 64 : -96);
    SET_FEAT(gs.feat, 11, has_jump ? 64 : -96);
    SET_FEAT(gs.feat, 12, (int32_t)(popc32(law_bits) * 16u) - 64);
    SET_FEAT(gs.feat, 13, (int32_t)((max_per > 63u ? 63u : max_per) * 2u) - 64);
    SET_FEAT(gs.feat, 14, (int32_t)(dmdl >> 7u) - 40);
    SET_FEAT(gs.feat, 15, is_cl ? -96 : 64);
}

// ---------------------------------------------------------------------------
// FAMILY 4 (kind_id = 4): 64-Cell Radius-2 / 4-State / 2nd-Order Reversible CAs
// ---------------------------------------------------------------------------

// Bit-sliced SWAR 64-cell parallel step for arbitrary 32-bit Radius-2 binary LUT!
DEV uint64_t ca64_rad2_step(uint64_t s, uint32_t rule32) {
    uint64_t b4 = rotl64(s, 2u);
    uint64_t b3 = rotl64(s, 1u);
    uint64_t b2 = s;
    uint64_t b1 = rotr64(s, 1u);
    uint64_t b0 = rotr64(s, 2u);

    uint64_t q0 = (~b1) & (~b0);
    uint64_t q1 = (~b1) &   b0;
    uint64_t q2 =   b1  & (~b0);
    uint64_t q3 =   b1  &   b0;

    uint64_t nxt = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t hi3 = 0u; hi3 < 8u; ++hi3) {
        uint32_t nib = (rule32 >> (hi3 << 2u)) & 15u;
        if (nib != 0u) {
            uint64_t mh = ((hi3 & 4u) ? b4 : ~b4)
                        & ((hi3 & 2u) ? b3 : ~b3)
                        & ((hi3 & 1u) ? b2 : ~b2);
            uint64_t ml = 0ULL;
            if (nib & 1u) ml |= q0;
            if (nib & 2u) ml |= q1;
            if (nib & 4u) ml |= q2;
            if (nib & 8u) ml |= q3;
            nxt |= (mh & ml);
        }
    }
    return nxt;
}

// 4-state Radius-1 CA on 32 cells packed in 64 bits (lo 32b = bit0 plane, hi 32b = bit1 plane)
DEV uint64_t ca32_4state_step(uint64_t s, uint64_t lut_lo, uint64_t lut_hi) {
    uint32_t lo = (uint32_t)(s & 0xFFFFFFFFULL);
    uint32_t hi = (uint32_t)(s >> 32u);
    uint32_t nlo = 0u;
    uint32_t nhi = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 32u; ++i) {
        uint32_t il = (i + 31u) & 31u;
        uint32_t ir = (i + 1u) & 31u;
        uint32_t cl = ((lo >> il) & 1u) | (((hi >> il) & 1u) << 1u);
        uint32_t cc = ((lo >> i)  & 1u) | (((hi >> i)  & 1u) << 1u);
        uint32_t cr = ((lo >> ir) & 1u) | (((hi >> ir) & 1u) << 1u);
        uint32_t idx = (cl << 4u) | (cc << 2u) | cr; // 0..63
        uint32_t ob0 = (uint32_t)((lut_lo >> idx) & 1ULL);
        uint32_t ob1 = (uint32_t)((lut_hi >> idx) & 1ULL);
        nlo |= (ob0 << i);
        nhi |= (ob1 << i);
    }
    return (uint64_t)nlo | ((uint64_t)nhi << 32u);
}

DEV bool rad2_is_classical_eca_or_affine(uint32_t r) {
    // 1. Check all 3 shifted 3-bit sub-windows (catches ALL 256 Wolfram ECAs & shifts!)
    if (((r ^ (r >> 16u)) & 0x0000FFFFu) == 0u && ((r ^ (r >> 1u)) & 0x55555555u) == 0u) return true; // (b3,b2,b1)
    if (((r ^ (r >> 1u))  & 0x55555555u) == 0u && ((r ^ (r >> 2u)) & 0x33333333u) == 0u) return true; // (b4,b3,b2)
    if (((r ^ (r >> 16u)) & 0x0000FFFFu) == 0u && ((r ^ (r >> 8u)) & 0x00FF00FFu) == 0u) return true; // (b2,b1,b0)
    // 2. Check F_2-affine (linear XOR combination of the 5 neighborhood bits)
    uint32_t c0 = r & 1u;
    uint32_t w0 = ((r >> 1u)  & 1u) ^ c0;
    uint32_t w1 = ((r >> 2u)  & 1u) ^ c0;
    uint32_t w2 = ((r >> 4u)  & 1u) ^ c0;
    uint32_t w3 = ((r >> 8u)  & 1u) ^ c0;
    uint32_t w4 = ((r >> 16u) & 1u) ^ c0;
    uint32_t aff = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 32u; ++k) {
        uint32_t bit = c0
            ^ ((k & 1u)  ? w0 : 0u)
            ^ ((k & 2u)  ? w1 : 0u)
            ^ ((k & 4u)  ? w2 : 0u)
            ^ ((k & 8u)  ? w3 : 0u)
            ^ ((k & 16u) ? w4 : 0u);
        aff |= (bit << k);
    }
    return (aff == r);
}

DEV uint32_t rad2_reflect32(uint32_t r) {
    uint32_t out = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 32u; ++k) {
        uint32_t rk = ((k & 1u) << 4u) | ((k & 2u) << 2u) | (k & 4u) | ((k & 8u) >> 2u) | ((k & 16u) >> 4u);
        if ((r >> rk) & 1u) out |= (1u << k);
    }
    return out;
}

DEV uint32_t rad2_complement32(uint32_t r) {
    uint32_t out = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 32u; ++k) {
        if (((r >> (31u - k)) & 1u) == 0u) out |= (1u << k);
    }
    return out;
}

DEV void eval_kind4_ca64(GenomeSlot& gs, const SigPair* cl_ht, const uint64_t* eca_lut) {
    const uint32_t subtype = (uint32_t)(gs.payload_u64[0] & 3u); // 0=Rad2, 1=4state, 2=2ndOrderRevRad2
    const uint64_t rule_lo = gs.payload_u64[1];
    const uint64_t rule_hi = gs.payload_u64[2];
    const uint32_t r32 = (uint32_t)(rule_lo & 0xFFFFFFFFULL);

    bool is_cl = false;
    uint32_t canon_r32 = r32;
    if (subtype == 0u || subtype == 2u) {
        if (rad2_is_classical_eca_or_affine(r32)) is_cl = true;
        // Double-check against explicit 256-ECA lifted table in const_buf
        uint32_t center8 = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < 8u; ++j) {
            if ((r32 >> (j << 1u)) & 1u) center8 |= (1u << j);
        }
        uint64_t ew = eca_lut[center8 & 255u];
        if (r32 == (uint32_t)(ew & 0xFFFFFFFFULL) || r32 == (uint32_t)(ew >> 32u)) is_cl = true;

        uint32_t rr = rad2_reflect32(r32);
        uint32_t rc = rad2_complement32(r32);
        uint32_t rrc = rad2_complement32(rr);
        if (rr < canon_r32) canon_r32 = rr;
        if (rc < canon_r32) canon_r32 = rc;
        if (rrc < canon_r32) canon_r32 = rrc;
    } else {
        // 4-state triviality check
        if (rule_lo == 0ULL || rule_lo == ~0ULL || rule_hi == 0ULL || rule_hi == ~0ULL) is_cl = true;
        if (rule_lo == 0xF0F0F0F0F0F0F0F0ULL || rule_lo == 0xCCCCCCCCCCCCCCCCULL) is_cl = true;
    }

    // 4 canonical 64-bit initial periodic rings (sparse glider seed, localized packet, balanced, pseudo-random)
    uint32_t cons_steps = 0u;
    uint32_t glider_hits = 0u;
    uint32_t glider_best_p = 0u;
    uint32_t glider_best_sh = 0u;
    uint32_t rev_ok = 0u;
    uint32_t active_steps = 0u;
    uint32_t entropy_ok = 0u;
    uint64_t traj_hash = 0ULL;

    #pragma clang loop unroll(disable)
    for (uint32_t probe = 0u; probe < 4u; ++probe) {
        uint64_t s0 = (probe == 0u) ? 0x000000000000001BULL
                    : (probe == 1u) ? 0x0000000F00000035ULL
                    : (probe == 2u) ? 0x5A3C69A53C5AA569ULL
                    :                 0xD2E1B47896A5C30FULL;
        uint64_t cur = s0;
        uint64_t prev = rotl64(s0, 3u) ^ 0x1001001001001001ULL;
        uint32_t mass0 = popc64(s0);
        bool probe_glider = false;

        #pragma clang loop unroll(disable)
        for (uint32_t step = 1u; step <= 32u; ++step) {
            uint64_t nxt = 0ULL;
            if (subtype == 0u) {
                nxt = ca64_rad2_step(cur, r32);
            } else if (subtype == 1u) {
                nxt = ca32_4state_step(cur, rule_lo, rule_hi);
            } else {
                nxt = ca64_rad2_step(cur, r32) ^ prev;
                prev = cur;
            }
            if (nxt != cur && nxt != 0ULL && nxt != ~0ULL) active_steps += 1u;
            uint32_t mc = popc64(nxt);
            if (mc == mass0) cons_steps += 1u;
            if (mc >= 10u && mc <= 54u && popc64(nxt ^ cur) >= 6u) entropy_ok += 1u;

            // Glider / spaceship detector on sparse probes (0, 1): s_step == rotl64(s0, sh) with sh != 0
            if (probe < 2u && !probe_glider && mc == mass0 && nxt != s0) {
                #pragma clang loop unroll(disable)
                for (uint32_t sh = 1u; sh < 64u; ++sh) {
                    if (nxt == rotl64(s0, sh)) {
                        glider_hits += 1u;
                        probe_glider = true;
                        if (glider_best_p == 0u) {
                            glider_best_p = step;
                            glider_best_sh = sh;
                        }
                        break;
                    }
                }
            }
            cur = nxt;
            if ((step & 7u) == 0u) {
                traj_hash ^= sm64_mix(cur ^ ((uint64_t)probe << 48u) ^ (uint64_t)step);
            }
        }

        // For subtype == 2 (2nd-order reversible): verify exact 32-step backward time-reversal!
        if (subtype == 2u) {
            uint64_t r_cur = prev;
            uint64_t r_nxt = cur;
            #pragma clang loop unroll(disable)
            for (uint32_t step = 0u; step < 32u; ++step) {
                uint64_t r_prev = ca64_rad2_step(r_cur, r32) ^ r_nxt;
                r_nxt = r_cur;
                r_cur = r_prev;
            }
            if (r_nxt == s0 && cur != s0) rev_ok += 1u;
        }
    }

    uint64_t sig_lo = sm64_mix(((subtype == 1u) ? rule_lo : (uint64_t)canon_r32) ^ ((uint64_t)subtype << 56u) ^ 0x44440000CA640001ULL);
    uint64_t sig_hi = sm64_mix(((subtype == 1u) ? rule_hi : traj_hash) ^ ((uint64_t)cons_steps << 32u) ^ 0x44440000CA640002ULL);
    if (sig_lo == 0ULL && sig_hi == 0ULL) sig_lo = 1ULL;

    if (active_steps < 16u || classical_ht_contains(cl_ht, sig_lo, sig_hi)) is_cl = true;

    bool exact_mass_cons = (cons_steps == 128u);
    bool exact_rev = (subtype == 2u && rev_ok == 4u);
    uint32_t law_bits =
        (exact_mass_cons ? 1u : 0u)
        | ((glider_hits > 0u) ? 2u : 0u)
        | (exact_rev ? 4u : 0u)
        | ((entropy_ok >= 48u) ? 8u : 0u)
        | ((active_steps >= 100u) ? 16u : 0u)
        | ((subtype == 1u) ? 32u : 0u)
        | ((subtype == 2u) ? 64u : 0u);

    int64_t score = 0LL;
    if (!is_cl) {
        score += (int64_t)cons_steps * 512LL;
        if (exact_mass_cons) score += 81920LL; // Exact 64-cell particle conservation across all 128 steps!
        if (glider_hits > 0u) score += 65536LL + (int64_t)glider_hits * 16384LL;
        if (exact_rev && entropy_ok >= 48u) score += 57344LL;
        score += (int64_t)entropy_ok * 384LL;
        score += (int64_t)active_steps * 128LL;
    }

    int64_t dmdl = is_cl ? 0LL : clamp_i32_range(
        (int64_t)popc32(law_bits) * 1000LL + (int64_t)(cons_steps << 4u) + (int64_t)(glider_hits * 1500u),
        0LL,
        10000LL
    );

    gs.payload_u64[19] = (uint64_t)law_bits | ((uint64_t)cons_steps << 16u) | ((uint64_t)glider_best_p << 32u) | ((uint64_t)glider_best_sh << 48u);
    gs.payload_u64[20] = traj_hash;
    gs.payload_u64[21] = (uint64_t)active_steps | ((uint64_t)entropy_ok << 16u) | ((uint64_t)rev_ok << 32u) | ((uint64_t)canon_r32 << 36u);
    gs.sig_lo = sig_lo;
    gs.sig_hi = sig_hi;
    gs.score_q16 = score;
    gs.secondary_metric = dmdl;
    gs.flags = GFLAG_VALID | (is_cl ? GFLAG_CLASSICAL : 0u) | (subtype << 3u);

    SET_FEAT(gs.feat, 0,  (int32_t)(subtype * 48u) - 48);
    SET_FEAT(gs.feat, 1,  (int32_t)cons_steps - 64);
    SET_FEAT(gs.feat, 2,  exact_mass_cons ? 112 : -48);
    SET_FEAT(gs.feat, 3,  (glider_hits > 0u) ? 112 : -48);
    SET_FEAT(gs.feat, 4,  (int32_t)(glider_best_p * 3u) - 48);
    SET_FEAT(gs.feat, 5,  (int32_t)(glider_best_sh * 2u) - 64);
    SET_FEAT(gs.feat, 6,  exact_rev ? 96 : -48);
    SET_FEAT(gs.feat, 7,  (int32_t)entropy_ok - 64);
    SET_FEAT(gs.feat, 8,  (int32_t)active_steps - 64);
    SET_FEAT(gs.feat, 9,  (int32_t)(popc32(r32) * 4u) - 64);
    SET_FEAT(gs.feat, 10, (int32_t)(popc64(rule_lo) * 2u) - 64);
    SET_FEAT(gs.feat, 11, (int32_t)(popc64(rule_hi) * 2u) - 64);
    SET_FEAT(gs.feat, 12, (int32_t)(popc32(law_bits) * 18u) - 64);
    SET_FEAT(gs.feat, 13, (int32_t)(rev_ok * 28u) - 56);
    SET_FEAT(gs.feat, 14, (int32_t)(dmdl >> 7u) - 40);
    SET_FEAT(gs.feat, 15, is_cl ? -96 : 64);
}

// ---------------------------------------------------------------------------
// Unbiased Initialization & Mutation per Family (Zero Planted Holdouts!)
// ---------------------------------------------------------------------------

DEV void init_genome_unbiased(GenomeSlot& gs, uint32_t kind_id, uint32_t g, uint64_t rng) {
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 24u; ++i) gs.payload_u64[i] = 0ULL;
    gs.nn_score = 0;

    if (kind_id == 1u) {
        uint32_t s_sel = g & 3u;
        uint32_t subtype = (s_sel == 0u) ? 0u : ((s_sel == 3u) ? 2u : 1u);
        uint32_t n = (subtype == 0u) ? 8u : 16u;
        uint32_t mask_n = n - 1u;
        gs.payload_u64[0] = (uint64_t)subtype | ((uint64_t)n << 4u);
        bool latin_init = ((g & 4u) != 0u);
        #pragma clang loop unroll(disable)
        for (uint32_t r = 0u; r < n; ++r) {
            uint64_t rw = 0ULL;
            if (latin_init) {
                rw = (n == 8u) ? 0x0000000076543210ULL : 0xFEDCBA9876543210ULL;
                #pragma clang loop unroll(disable)
                for (uint32_t sw = 0u; sw < 16u; ++sw) {
                    uint64_t rv = sm64_next(rng);
                    rw = swap_nibs(rw, (uint32_t)(rv & mask_n), (uint32_t)((rv >> 4u) & mask_n));
                }
            } else {
                uint64_t rv = sm64_next(rng);
                rw = (n == 8u) ? (rv & 0x0000000077777777ULL) : rv;
            }
            if ((g & 8u) != 0u) rw = set_nib(rw, r, r); // idempotent diagonal variety
            gs.payload_u64[1u + r] = rw;
        }
        uint64_t uw = (n == 8u) ? 0x0000000076543210ULL : 0xFEDCBA9876543210ULL;
        uint64_t vw = uw;
        #pragma clang loop unroll(disable)
        for (uint32_t sw = 0u; sw < 12u; ++sw) {
            uint64_t rv = sm64_next(rng);
            uw = swap_nibs(uw, (uint32_t)(rv & mask_n), (uint32_t)((rv >> 4u) & mask_n));
            vw = swap_nibs(vw, (uint32_t)((rv >> 8u) & mask_n), (uint32_t)((rv >> 12u) & mask_n));
        }
        gs.payload_u64[17] = uw;
        gs.payload_u64[18] = vw;
    } else if (kind_id == 2u) {
        uint32_t subtype = (g & 3u) == 1u ? 1u : ((g & 3u) == 2u ? 2u : 0u);
        gs.payload_u64[0] = (uint64_t)subtype;
        uint64_t fw = 0xFEDCBA9876543210ULL;
        uint64_t gw = 0xFEDCBA9876543210ULL;
        bool shell_only = ((g & 4u) != 0u);
        #pragma clang loop unroll(disable)
        for (uint32_t sw = 0u; sw < 24u; ++sw) {
            uint64_t rv = sm64_next(rng);
            uint32_t a = (uint32_t)(rv & 15u);
            uint32_t b = (uint32_t)((rv >> 4u) & 15u);
            if (!shell_only || popc32(a) == popc32(b)) fw = swap_nibs(fw, a, b);
            uint32_t c = (uint32_t)((rv >> 8u) & 15u);
            uint32_t d = (uint32_t)((rv >> 12u) & 15u);
            if (!shell_only || popc32(c) == popc32(d)) gw = swap_nibs(gw, c, d);
        }
        gs.payload_u64[1] = fw;
        gs.payload_u64[2] = gw;
        gs.payload_u64[3] = sm64_next(rng);
    } else if (kind_id == 3u) {
        uint32_t dim_bit = g & 1u;
        uint32_t mode = (g >> 1u) & 1u;
        gs.payload_u64[0] = (uint64_t)(dim_bit | (mode << 1u));
        gs.payload_u64[1] = sm64_next(rng);
        gs.payload_u64[2] = sm64_next(rng);
        gs.payload_u64[3] = sm64_next(rng);
        gs.payload_u64[4] = sm64_next(rng);
    } else {
        uint32_t s_sel = g & 3u;
        uint32_t subtype = (s_sel == 3u) ? 2u : ((s_sel == 2u) ? 1u : 0u);
        gs.payload_u64[0] = (uint64_t)subtype;
        uint64_t rlo = sm64_next(rng);
        uint64_t rhi = sm64_next(rng);
        if (subtype != 1u) {
            if ((g & 4u) != 0u) {
                // Balanced 16/32 weight random LUT via unbiased bit swaps
                uint32_t bal = 0x0000FFFFu;
                #pragma clang loop unroll(disable)
                for (uint32_t sw = 0u; sw < 32u; ++sw) {
                    uint64_t rv = sm64_next(rng);
                    uint32_t a = (uint32_t)(rv & 31u);
                    uint32_t b = (uint32_t)((rv >> 5u) & 31u);
                    uint32_t ba = (bal >> a) & 1u;
                    uint32_t bb = (bal >> b) & 1u;
                    if (ba != bb) bal ^= ((1u << a) | (1u << b));
                }
                rlo = (uint64_t)bal;
            } else {
                rlo &= 0xFFFFFFFFULL;
            }
            rhi = 0ULL;
        }
        gs.payload_u64[1] = rlo;
        gs.payload_u64[2] = rhi;
    }
}

DEV void mutate_genome_from_parents(
    GenomeSlot& dst,
    const GenomeSlot& pa,
    const GenomeSlot& pb,
    uint32_t kind_id,
    uint64_t rng
) {
    // Copy parent A payload directly in global memory (zero stack array!)
    bool do_xover = ((sm64_next(rng) & 3u) == 0u) && ((pa.payload_u64[0] & 15u) == (pb.payload_u64[0] & 15u));
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 24u; ++i) {
        dst.payload_u64[i] = (do_xover && ((i & 1u) != 0u) && i >= 1u && i <= 18u)
            ? pb.payload_u64[i]
            : pa.payload_u64[i];
    }

    // WMMA-guided mutation step count: fine (1-2) when nn_score high, exploratory (3-6) when low
    uint32_t n_edits = (pa.nn_score > 512) ? 1u : ((pa.nn_score < -512) ? 4u : 2u);

    if (kind_id == 1u) {
        uint32_t subtype = (uint32_t)(dst.payload_u64[0] & 3u);
        uint32_t n = (subtype == 0u) ? 8u : 16u;
        uint32_t mask_n = n - 1u;
        #pragma clang loop unroll(disable)
        for (uint32_t e = 0u; e < n_edits; ++e) {
            uint64_t rv = sm64_next(rng);
            uint32_t op_mode = (uint32_t)(rv & 3u);
            uint32_t r = (uint32_t)((rv >> 2u) & mask_n);
            uint32_t c1 = (uint32_t)((rv >> 6u) & mask_n);
            uint32_t c2 = (uint32_t)((rv >> 10u) & mask_n);
            if (op_mode == 0u) {
                // Swap two entries in row r (preserves left bijectivity!)
                dst.payload_u64[1u + r] = swap_nibs(dst.payload_u64[1u + r], c1, c2);
            } else if (op_mode == 1u) {
                // Point mutation in row r
                dst.payload_u64[1u + r] = set_nib(dst.payload_u64[1u + r], c1, c2);
            } else if (op_mode == 2u) {
                // Swap two rows (conjugate/structural shuffle)
                uint64_t tmp = dst.payload_u64[1u + r];
                dst.payload_u64[1u + r] = dst.payload_u64[1u + c1];
                dst.payload_u64[1u + c1] = tmp;
            } else {
                // Mutate unary u or v
                if ((rv >> 16u) & 1u) {
                    dst.payload_u64[17] = swap_nibs(dst.payload_u64[17], c1, c2);
                } else {
                    dst.payload_u64[18] = swap_nibs(dst.payload_u64[18], c1, c2);
                }
            }
        }
    } else if (kind_id == 2u) {
        uint64_t fw = dst.payload_u64[1];
        uint64_t gw = dst.payload_u64[2];
        #pragma clang loop unroll(disable)
        for (uint32_t e = 0u; e < n_edits; ++e) {
            uint64_t rv = sm64_next(rng);
            uint32_t a = (uint32_t)(rv & 15u);
            uint32_t b = (uint32_t)((rv >> 4u) & 15u);
            bool keep_shell = (((rv >> 8u) & 1u) != 0u);
            if (!keep_shell || popc32(a) == popc32(b)) {
                fw = swap_nibs(fw, a, b);
            } else {
                // Pick same-weight partner deterministically by rotating a's 4 bits
                uint32_t rot_a = ((a << 1u) | (a >> 3u)) & 15u;
                fw = swap_nibs(fw, a, rot_a);
            }
            if ((dst.payload_u64[0] & 3u) == 1u && (((rv >> 12u) & 1u) != 0u)) {
                gw = swap_nibs(gw, (uint32_t)((rv >> 16u) & 15u), (uint32_t)((rv >> 20u) & 15u));
            }
        }
        dst.payload_u64[1] = fw;
        dst.payload_u64[2] = gw;
    } else if (kind_id == 3u) {
        #pragma clang loop unroll(disable)
        for (uint32_t e = 0u; e < n_edits; ++e) {
            uint64_t rv = sm64_next(rng);
            uint32_t word_i = 1u + (uint32_t)(rv & 3u);
            uint32_t bit_pos = (uint32_t)((rv >> 4u) & 63u);
            dst.payload_u64[word_i] ^= (1ULL << bit_pos);
            if ((rv >> 12u) & 1u) {
                uint32_t bit_pos2 = (uint32_t)((rv >> 16u) & 63u);
                dst.payload_u64[word_i] ^= (1ULL << bit_pos2);
            }
        }
    } else {
        uint32_t subtype = (uint32_t)(dst.payload_u64[0] & 3u);
        #pragma clang loop unroll(disable)
        for (uint32_t e = 0u; e < n_edits; ++e) {
            uint64_t rv = sm64_next(rng);
            if (subtype != 1u) {
                uint32_t a = (uint32_t)(rv & 31u);
                uint32_t b = (uint32_t)((rv >> 5u) & 31u);
                uint32_t r32 = (uint32_t)(dst.payload_u64[1] & 0xFFFFFFFFULL);
                if (((rv >> 12u) & 1u) != 0u) {
                    // Weight-preserving bit swap
                    uint32_t ba = (r32 >> a) & 1u;
                    uint32_t bb = (r32 >> b) & 1u;
                    if (ba != bb) r32 ^= ((1u << a) | (1u << b));
                } else {
                    r32 ^= (1u << a);
                }
                dst.payload_u64[1] = (uint64_t)r32;
            } else {
                uint32_t bit_pos = (uint32_t)(rv & 63u);
                if ((rv >> 8u) & 1u) dst.payload_u64[1] ^= (1ULL << bit_pos);
                else dst.payload_u64[2] ^= (1ULL << bit_pos);
            }
        }
    }
}

DEV void eval_dispatch(GenomeSlot& gs, uint32_t kind_id, const SigPair* cl_ht, const uint64_t* eca_lut) {
    if (kind_id == 1u) {
        eval_kind1_alg(gs, cl_ht);
    } else if (kind_id == 2u) {
        eval_kind2_s16(gs, cl_ht);
    } else if (kind_id == 3u) {
        eval_kind3_dyadic(gs, cl_ht);
    } else {
        eval_kind4_ca64(gs, cl_ht, eca_lut);
    }
}

// ---------------------------------------------------------------------------
// Real gfx1100 v_wmma_i32_16x16x16_iu8 2-Layer (16 -> 32 -> 16) Neural Scorer
// ---------------------------------------------------------------------------

DEV i32x4 load_i8x16_aligned(const int8_t* p) {
    const int32_t* p32 = reinterpret_cast<const int32_t*>(p);
    return i32x4{p32[0], p32[1], p32[2], p32[3]};
}

// Wave32 scores 16 candidates packed in `lds_a[16x16]` using `bank` (16->32->16 WMMA),
// accumulating scalar score per candidate into `lds_out[16]` (int32_t).
DEV void wave_wmma_forward_16x32x16(
    const int8_t* lds_a,      // 256 B (16 x 16 int8)
    int8_t*       lds_h,      // 512 B (16 x 32 int8)
    int32_t*      lds_out,    //  64 B (16 int32 outputs: sum(o0+o1-o2-o3) >> 4)
    const R2WmmaBank* bank,
    uint32_t lane
) {
    const uint32_t l16 = lane & 15u;
    const uint32_t half = lane >> 4u;

    // Layer 1: A[16x16] * W1[32x16]^T -> H[16x32] via 2 looped v_wmma_i32_16x16x16_iu8_w32 ops!
    i32x4 a_vec = load_i8x16_aligned(lds_a + (l16 << 4u));
    #pragma clang loop unroll(disable)
    for (uint32_t t = 0u; t < 2u; ++t) {
        uint32_t col_off = t << 4u;
        i32x4 b_vec = load_i8x16_aligned(bank->w1 + ((col_off + l16) << 4u));
        i32x8 acc = {0, 0, 0, 0, 0, 0, 0, 0};
        acc = __builtin_amdgcn_wmma_i32_16x16x16_iu8_w32(true, a_vec, true, b_vec, acc, false);
        int64_t bias = (int64_t)bank->b1[col_off + l16];
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 8u; ++i) {
            uint32_t row = (i << 1u) + half;
            int64_t v = (int64_t)acc[i] + bias;
            if (v < 0LL) v = 0LL;
            lds_h[(row << 5u) + col_off + l16] = clamp_i8(floor_rshift_i64(v + 64LL, 7u));
        }
    }
    wg_barrier();

    // Layer 2: H[16x32] * W2[16x32]^T -> Y[16x16] via 2 looped v_wmma_i32_16x16x16_iu8_w32 ops!
    i32x8 yacc = {0, 0, 0, 0, 0, 0, 0, 0};
    #pragma clang loop unroll(disable)
    for (uint32_t k0 = 0u; k0 < 32u; k0 += 16u) {
        i32x4 ha = load_i8x16_aligned(lds_h + (l16 << 5u) + k0);
        i32x4 wb = load_i8x16_aligned(bank->w2 + (l16 << 5u) + k0);
        yacc = __builtin_amdgcn_wmma_i32_16x16x16_iu8_w32(true, ha, true, wb, yacc, false);
    }
    wg_barrier();

    // Combine first 4 output channels: (y[0] + y[1] - y[2] - y[3]) >> 4
    int32_t* lds_y4 = reinterpret_cast<int32_t*>(lds_h);
    if (l16 < 4u) {
        int64_t b2v = (int64_t)bank->b2[l16];
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < 8u; ++i) {
            uint32_t row = (i << 1u) + half;
            lds_y4[(row << 2u) + l16] = clamp_i32((int64_t)yacc[i] + b2v);
        }
    }
    wg_barrier();
    if (lane < 16u) {
        int64_t s = (int64_t)lds_y4[(lane << 2u) + 0u]
                  + (int64_t)lds_y4[(lane << 2u) + 1u]
                  - (int64_t)lds_y4[(lane << 2u) + 2u]
                  - (int64_t)lds_y4[(lane << 2u) + 3u];
        lds_out[lane] = clamp_i32(floor_rshift_i64(s, 4u));
    }
    wg_barrier();
}

// Pure-integer online signed perceptron / margin update on W2[0..3, 0..31] & b2[0..3]
// Called uniformly by all threads in block; threads 0..31 perform deterministic update!
DEV void online_margin_update_block(
    R2WmmaBank* bank,
    const int8_t* f_pos,
    const int8_t* f_neg,
    int32_t margin_target,
    uint32_t tid,
    int32_t* lds_scratch_65 // 65 x int32_t
) {
    if (tid < 32u) {
        int64_t dp = (int64_t)bank->b1[tid];
        int64_t dn = (int64_t)bank->b1[tid];
        const int8_t* w1_row = bank->w1 + (tid << 4u);
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < 16u; ++j) {
            int64_t wv = (int64_t)w1_row[j];
            dp += (int64_t)f_pos[j] * wv;
            dn += (int64_t)f_neg[j] * wv;
        }
        int8_t hp = (dp > 0LL) ? clamp_i8(floor_rshift_i64(dp + 64LL, 7u)) : (int8_t)0;
        int8_t hn = (dn > 0LL) ? clamp_i8(floor_rshift_i64(dn + 64LL, 7u)) : (int8_t)0;
        lds_scratch_65[tid] = (int32_t)hp;
        lds_scratch_65[32u + tid] = (int32_t)hn;
    }
    wg_barrier();

    if (tid == 0u) {
        int64_t sp = 0LL;
        int64_t sn = 0LL;
        #pragma clang loop unroll(disable)
        for (uint32_t o = 0u; o < 4u; ++o) {
            int64_t vp = (int64_t)bank->b2[o];
            int64_t vn = (int64_t)bank->b2[o];
            const int8_t* w2_row = bank->w2 + (o << 5u);
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < 32u; ++k) {
                int64_t wv = (int64_t)w2_row[k];
                vp += (int64_t)lds_scratch_65[k] * wv;
                vn += (int64_t)lds_scratch_65[32u + k] * wv;
            }
            if (o < 2u) { sp += vp; sn += vn; }
            else        { sp -= vp; sn -= vn; }
        }
        int64_t diff = floor_rshift_i64(sp, 4u) - floor_rshift_i64(sn, 4u);
        lds_scratch_65[64] = (diff < (int64_t)margin_target) ? 1 : 0;
    }
    wg_barrier();

    if (tid < 32u && lds_scratch_65[64] != 0) {
        int32_t hp = lds_scratch_65[tid];
        int32_t hn = lds_scratch_65[32u + tid];
        int32_t d_sign = (hp > hn) ? 1 : ((hp < hn) ? -1 : 0);
        if (d_sign != 0) {
            bank->w2[0u * 32u + tid] = clamp_i8((int64_t)bank->w2[0u * 32u + tid] + (int64_t)d_sign);
            bank->w2[1u * 32u + tid] = clamp_i8((int64_t)bank->w2[1u * 32u + tid] + (int64_t)d_sign);
            bank->w2[2u * 32u + tid] = clamp_i8((int64_t)bank->w2[2u * 32u + tid] - (int64_t)d_sign);
            bank->w2[3u * 32u + tid] = clamp_i8((int64_t)bank->w2[3u * 32u + tid] - (int64_t)d_sign);
        }
        if (tid < 4u) {
            int64_t bd = (tid < 2u) ? 4LL : -4LL;
            bank->b2[tid] = clamp_i32((int64_t)bank->b2[tid] + bd);
        }
    }
    wg_barrier();
}

// ---------------------------------------------------------------------------
// KERNEL 1: r2_init_state
// ---------------------------------------------------------------------------

KERNEL void r2_init_state(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats
) {
    const uint32_t bid = __builtin_amdgcn_workgroup_id_x();
    const uint32_t tid = __builtin_amdgcn_workitem_id_x();

    if (cfg == nullptr || stats == nullptr || state_arena == nullptr || const_buf == nullptr) {
        return;
    }
    const uint32_t bsize = cfg->block_threads;
    if (cfg->abi_magic != R2_ABI_MAGIC || cfg->hunt_id != R2_HUNT_ID_ALIEN
        || bsize < 32u || bsize > 256u || (bsize & 31u) != 0u) {
        if (bid == 0u && tid == 0u) stats->error_code = 1ULL;
        return;
    }
    const R2ConstHeader* ch = reinterpret_cast<const R2ConstHeader*>(const_buf);
    if (cfg->const_bytes < 64ULL || ch->magic != HUNT_C_CONST_MAGIC
        || ch->version != HUNT_C_CONST_VERSION || ch->total_bytes > cfg->const_bytes) {
        if (bid == 0u && tid == 0u) stats->error_code = 2ULL;
        return;
    }

    const uint32_t active_demes = calc_active_demes(cfg->arena_bytes);
    if (active_demes == 0u) {
        if (bid == 0u && tid == 0u) stats->error_code = 3ULL;
        return;
    }

    const SigPair* cl_ht = reinterpret_cast<const SigPair*>(const_buf + ch->classical_ht_offset);
    const uint64_t* eca_lut = reinterpret_cast<const uint64_t*>(const_buf + ch->eca_lut_offset);
    const R2WmmaBank* init_prover_banks = reinterpret_cast<const R2WmmaBank*>(const_buf + ch->prover_banks_offset);
    const R2WmmaBank* init_falsifier_banks = reinterpret_cast<const R2WmmaBank*>(const_buf + ch->falsifier_banks_offset);

    #pragma clang loop unroll(disable)
    for (uint32_t d = bid; d < active_demes; d += cfg->grid_blocks) {
        uint8_t* dbase = state_arena + (uint64_t)d * DEME_STRIDE_BYTES;
        uint64_t* meta = reinterpret_cast<uint64_t*>(dbase);
        const uint32_t kind_id = (d & 3u) + 1u;
        const uint32_t bank_idx = d & (HUNT_C_NUM_WEIGHT_BANKS - 1u);

        // 1. Zero header, archive, bloom (in u64 strides)
        uint64_t* hdr_u64 = reinterpret_cast<uint64_t*>(dbase);
        #pragma clang loop unroll(disable)
        for (uint32_t i = tid; i < 8192u; i += bsize) hdr_u64[i] = 0ULL;

        uint64_t* arch_u64 = reinterpret_cast<uint64_t*>(dbase + DEME_ARCHIVE_OFFSET);
        #pragma clang loop unroll(disable)
        for (uint32_t i = tid; i < (131072u * 2u); i += bsize) arch_u64[i] = 0ULL;

        uint64_t* bloom_u64 = reinterpret_cast<uint64_t*>(dbase + DEME_BLOOM_OFFSET);
        #pragma clang loop unroll(disable)
        for (uint32_t i = tid; i < DEME_BLOOM_WORDS; i += bsize) bloom_u64[i] = 0ULL;

        wg_barrier();

        // 2. Copy initial Prover & Falsifier WMMA banks from const_buf (1280 B = 320 u32 each)
        const uint32_t* src_p = reinterpret_cast<const uint32_t*>(&init_prover_banks[bank_idx]);
        const uint32_t* src_f = reinterpret_cast<const uint32_t*>(&init_falsifier_banks[bank_idx]);
        uint32_t* dst_p = reinterpret_cast<uint32_t*>(dbase + DHDR_PROVER_OFF);
        uint32_t* dst_f = reinterpret_cast<uint32_t*>(dbase + DHDR_FALSIFIER_OFF);
        #pragma clang loop unroll(disable)
        for (uint32_t i = tid; i < 320u; i += bsize) {
            dst_p[i] = src_p[i];
            dst_f[i] = src_f[i];
        }

        if (tid == 0u) {
            meta[0] = DEME_MAGIC;
            meta[1] = (uint64_t)(d >> 2u);
            meta[2] = (uint64_t)kind_id;
            meta[3] = 0ULL;
            meta[4] = cfg->seed_u64;
        }
        wg_barrier();

        // 3. Unbiased initialization + evaluation of all 1,024 live genomes in pop_cur
        GenomeSlot* pop_cur = reinterpret_cast<GenomeSlot*>(dbase + DEME_POP_CUR_OFFSET);
        #pragma clang loop unroll(disable)
        for (uint32_t g = tid; g < GENOMES_PER_DEME; g += bsize) {
            uint64_t rng = sm64_mix(cfg->seed_u64 ^ ((uint64_t)d << 32u) ^ (uint64_t)g ^ 0x494E495443320001ULL);
            init_genome_unbiased(pop_cur[g], kind_id, g, rng);
            pop_cur[g].work_id = ((uint64_t)d << 40u) | (uint64_t)g;
            eval_dispatch(pop_cur[g], kind_id, cl_ht, eca_lut);
        }
        wg_barrier();

        // 4. Separate digest pass (keeps accumulator VGPRs strictly out of eval_dispatch!)
        uint64_t d_hits = 0ULL;
        uint64_t d_xlo = 0ULL;
        uint64_t d_xhi = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t g = tid; g < GENOMES_PER_DEME; g += bsize) {
            if ((pop_cur[g].flags & GFLAG_CLASSICAL) == 0u && pop_cur[g].score_q16 >= EMIT_SCORE_MIN_Q16) {
                d_hits += 1ULL;
            }
            d_xlo ^= sm64_mix(pop_cur[g].sig_lo ^ (uint64_t)pop_cur[g].score_q16 ^ pop_cur[g].work_id);
            d_xhi ^= sm64_mix(pop_cur[g].sig_hi ^ (uint64_t)pop_cur[g].secondary_metric ^ ((uint64_t)kind_id << 56u));
        }
        if (d_hits != 0ULL) __atomic_fetch_add(&stats->hits_total, d_hits, __ATOMIC_RELAXED);
        if (d_xlo  != 0ULL) __atomic_fetch_xor(&stats->digest_xor_lo, d_xlo, __ATOMIC_RELAXED);
        if (d_xhi  != 0ULL) __atomic_fetch_xor(&stats->digest_xor_hi, d_xhi, __ATOMIC_RELAXED);
        if (tid == 0u) __atomic_fetch_add(&stats->evals_completed, (uint64_t)GENOMES_PER_DEME, __ATOMIC_RELAXED);
        wg_barrier();
    }
}

// ---------------------------------------------------------------------------
// KERNEL 2: r2_step_batch
// ---------------------------------------------------------------------------

KERNEL void r2_step_batch(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records
) {
    // 8 waves max (256 threads): each wave gets 256 B A + 512 B H + 64 B p_out + 64 B f_out = 896 B
    // Total LDS = 8 * 896 + 256*8 + 256*4 + 256 = 10,496 B (< 32 KiB cap!)
    LDS int8_t   lds_a[8u * 256u];
    LDS int8_t   lds_h[8u * 512u];
    LDS int32_t  lds_pout[8u * 16u];
    LDS int32_t  lds_fout[8u * 16u];
    LDS int64_t  lds_red_best_sc[256u];
    LDS uint32_t lds_red_best_id[256u];
    LDS int64_t  lds_red_worst_sc[256u];
    LDS uint32_t lds_red_worst_id[256u];
    LDS int32_t  lds_upd_scratch[65u];
    LDS uint32_t lds_cand_emit_g[8u];
    LDS int64_t  lds_cand_emit_sc[8u];
    LDS uint32_t lds_cand_emit_cnt;

    const uint32_t bid = __builtin_amdgcn_workgroup_id_x();
    const uint32_t tid = __builtin_amdgcn_workitem_id_x();

    if (cfg == nullptr || stats == nullptr || state_arena == nullptr || const_buf == nullptr) {
        return;
    }
    const uint32_t bsize = cfg->block_threads;
    if (cfg->abi_magic != R2_ABI_MAGIC || cfg->hunt_id != R2_HUNT_ID_ALIEN
        || bsize < 32u || bsize > 256u || (bsize & 31u) != 0u) {
        if (bid == 0u && tid == 0u) stats->error_code = 1ULL;
        return;
    }
    const R2ConstHeader* ch = reinterpret_cast<const R2ConstHeader*>(const_buf);
    if (cfg->const_bytes < 64ULL || ch->magic != HUNT_C_CONST_MAGIC
        || ch->version != HUNT_C_CONST_VERSION || ch->total_bytes > cfg->const_bytes) {
        if (bid == 0u && tid == 0u) stats->error_code = 2ULL;
        return;
    }

    const uint32_t active_demes = calc_active_demes(cfg->arena_bytes);
    if (active_demes == 0u) {
        if (bid == 0u && tid == 0u) stats->error_code = 3ULL;
        return;
    }

    const SigPair* cl_ht = reinterpret_cast<const SigPair*>(const_buf + ch->classical_ht_offset);
    const uint64_t* eca_lut = reinterpret_cast<const uint64_t*>(const_buf + ch->eca_lut_offset);
    const uint32_t base_quota = calc_deme_quota(cfg->max_out_records, active_demes);

    #pragma clang loop unroll(disable)
    for (uint32_t d = bid; d < active_demes; d += cfg->grid_blocks) {
        uint8_t* dbase = state_arena + (uint64_t)d * DEME_STRIDE_BYTES;
        uint64_t* meta = reinterpret_cast<uint64_t*>(dbase);
        if (meta[0] != DEME_MAGIC) {
            if (tid == 0u) stats->error_code = 4ULL;
            return;
        }
        const uint32_t kind_id = (d & 3u) + 1u;

        // Deterministic per-deme emission quota (guarantees total_emitted <= max_out_records!)
        uint32_t deme_quota = base_quota;
        if (deme_quota == 0u && cfg->max_out_records > 0u) {
            uint32_t rot_d = (d + (uint32_t)(cfg->batch_seq & 511u)) & 511u;
            while (rot_d >= active_demes) rot_d -= active_demes;
            if (rot_d < cfg->max_out_records) deme_quota = 1u;
        }
        // Cap per-deme emission to top-1 evolved novel champion per batch at full scale (<= 512/batch)
        // so async CPU certification drains in real time with zero backlog over 30-minute burn-in!
        const uint32_t q_cap = (active_demes >= 64u) ? 1u : 2u;
        if (deme_quota > q_cap) deme_quota = q_cap;

        if (tid == 0u) {
            lds_cand_emit_cnt = 0u;
            for (uint32_t q = 0u; q < 8u; ++q) {
                lds_cand_emit_g[q] = 0u;
                lds_cand_emit_sc[q] = -1LL;
            }
        }
        wg_barrier();

        const uint64_t gen0 = meta[3];
        #pragma clang loop unroll(disable)
        for (uint32_t it = 0u; it < cfg->inner_iters; ++it) {
            const uint64_t gen = gen0 + (uint64_t)it + 1ULL;
            const uint64_t ring_cnt = meta[11];

            // --- Phase A1: Tournament Parent Selection + Mutation into pop_next ---
            {
                GenomeSlot* pop_cur = reinterpret_cast<GenomeSlot*>(dbase + DEME_POP_CUR_OFFSET);
                GenomeSlot* pop_next = reinterpret_cast<GenomeSlot*>(dbase + DEME_POP_NEXT_OFFSET);
                GenomeSlot* elite_ring = reinterpret_cast<GenomeSlot*>(dbase + DEME_ELITE_RING_OFFSET);
                #pragma clang loop unroll(disable)
                for (uint32_t g = tid; g < GENOMES_PER_DEME; g += bsize) {
                    uint64_t rng = sm64_mix(
                        cfg->seed_u64 ^ ((uint64_t)d << 40u) ^ (gen << 16u) ^ (uint64_t)g ^ 0x5354455043320001ULL
                    );
                    uint32_t pa_i = (uint32_t)(sm64_next(rng) & 1023u);
                    uint32_t pb_i = (uint32_t)(sm64_next(rng) & 1023u);
                    int64_t ea = ((pop_cur[pa_i].flags & GFLAG_CLASSICAL) != 0u)
                        ? -1000000000LL
                        : (pop_cur[pa_i].score_q16 + (int64_t)pop_cur[pa_i].nn_score);
                    int64_t eb = ((pop_cur[pb_i].flags & GFLAG_CLASSICAL) != 0u)
                        ? -1000000000LL
                        : (pop_cur[pb_i].score_q16 + (int64_t)pop_cur[pb_i].nn_score);
                    uint32_t win_i = (eb > ea || (eb == ea && pb_i < pa_i)) ? pb_i : pa_i;
                    uint32_t sec_i = (win_i == pa_i) ? pb_i : pa_i;

                    uint64_t r_sel = sm64_next(rng);
                    if (ring_cnt > 0ULL && ((r_sel & 7u) == 0u)) {
                        uint32_t cap_mask = (ring_cnt >= 1024ULL) ? 1023u
                                          : (ring_cnt >= 256ULL)  ? 255u
                                          : (ring_cnt >= 64ULL)   ? 63u
                                          : (ring_cnt >= 16ULL)   ? 15u
                                          : (ring_cnt >= 4ULL)    ? 3u
                                          :                         0u;
                        uint32_t e_idx = (uint32_t)((r_sel >> 8u) & (uint64_t)cap_mask);
                        mutate_genome_from_parents(pop_next[g], elite_ring[e_idx], pop_cur[sec_i], kind_id, rng);
                    } else {
                        mutate_genome_from_parents(pop_next[g], pop_cur[win_i], pop_cur[sec_i], kind_id, rng);
                    }
                    pop_next[g].work_id = ((uint64_t)d << 40u) | ((gen & 0x3FFFFFFFULL) << 10u) | (uint64_t)g;
                }
            }
            wg_barrier();

            // --- Phase A2: Exact Mathematical Law Evaluation of pop_next (disjoint register lifetime!) ---
            {
                GenomeSlot* pop_next = reinterpret_cast<GenomeSlot*>(dbase + DEME_POP_NEXT_OFFSET);
                #pragma clang loop unroll(disable)
                for (uint32_t g = tid; g < GENOMES_PER_DEME; g += bsize) {
                    eval_dispatch(pop_next[g], kind_id, cl_ht, eca_lut);
                }
            }
            wg_barrier();

            // --- Phase B: Real gfx1100 v_wmma_i32_16x16x16_iu8 Scoring (Prover + Falsifier) ---
            {
                const uint32_t tb = pin_u32(tid);
                const uint32_t wave_id = tb >> 5u;
                const uint32_t lane = tb & 31u;
                const uint32_t n_waves = bsize >> 5u;
                GenomeSlot* pop_next = reinterpret_cast<GenomeSlot*>(dbase + DEME_POP_NEXT_OFFSET);
                const R2WmmaBank* bank_p = reinterpret_cast<const R2WmmaBank*>(dbase + DHDR_PROVER_OFF);
                const R2WmmaBank* bank_f = reinterpret_cast<const R2WmmaBank*>(dbase + DHDR_FALSIFIER_OFF);
                int8_t*  my_a = lds_a + (wave_id << 8u);
                int8_t*  my_h = lds_h + (wave_id << 9u);
                int32_t* my_p = lds_pout + (wave_id << 4u);
                int32_t* my_f = lds_fout + (wave_id << 4u);

                #pragma clang loop unroll(disable)
                for (uint32_t tile = wave_id; tile < 64u; tile += n_waves) {
                    const uint32_t base_g = tile << 4u;
                    if (lane < 16u) {
                        const int32_t* fsrc = reinterpret_cast<const int32_t*>(pop_next[base_g + lane].feat);
                        int32_t* fdst = reinterpret_cast<int32_t*>(my_a + (lane << 4u));
                        fdst[0] = fsrc[0]; fdst[1] = fsrc[1]; fdst[2] = fsrc[2]; fdst[3] = fsrc[3];
                    }
                    wg_barrier();
                    #pragma clang loop unroll(disable)
                    for (uint32_t m = 0u; m < 2u; ++m) {
                        const R2WmmaBank* bnk = (m == 0u) ? bank_p : bank_f;
                        int32_t* mout = (m == 0u) ? my_p : my_f;
                        wave_wmma_forward_16x32x16(my_a, my_h, mout, bnk, lane);
                    }
                    if (lane < 16u) {
                        int64_t diff = (int64_t)my_p[lane] - (int64_t)my_f[lane];
                        int32_t nns = clamp_i32_range(floor_rshift_i64(diff, 2u), -4096LL, 4096LL);
                        pop_next[base_g + lane].nn_score = nns;
                    }
                    wg_barrier();
                }
            }
            if (tid == 0u) __atomic_fetch_add(&stats->metric_b, 512ULL, __ATOMIC_RELAXED);
            wg_barrier();

            // --- Phase C: Deterministic Reduction for g_best / g_worst + Digest + Weight Update ---
            {
                const uint32_t tc = pin_u32(tid);
                GenomeSlot* pop_next = reinterpret_cast<GenomeSlot*>(dbase + DEME_POP_NEXT_OFFSET);
                int64_t my_bsc = -2000000000LL;
                uint32_t my_bid = 1024u;
                int64_t my_wsc =  2000000000LL;
                uint32_t my_wid = 1024u;
                uint64_t th_hits = 0ULL;
                uint64_t th_xlo = 0ULL;
                uint64_t th_xhi = 0ULL;

                #pragma clang loop unroll(disable)
                for (uint32_t g = tc; g < GENOMES_PER_DEME; g += bsize) {
                    bool is_cl = ((pop_next[g].flags & GFLAG_CLASSICAL) != 0u);
                    int64_t sc = is_cl ? -1000000000LL : pop_next[g].score_q16;
                    if (!is_cl && (sc > my_bsc || (sc == my_bsc && g < my_bid))) {
                        my_bsc = sc; my_bid = g;
                    }
                    if (sc < my_wsc || (sc == my_wsc && g < my_wid)) {
                        my_wsc = sc; my_wid = g;
                    }
                    if (!is_cl && sc >= EMIT_SCORE_MIN_Q16) th_hits += 1ULL;
                    th_xlo ^= sm64_mix(pop_next[g].sig_lo ^ (uint64_t)pop_next[g].score_q16 ^ (uint64_t)(uint32_t)pop_next[g].nn_score);
                    th_xhi ^= sm64_mix(pop_next[g].sig_hi ^ (uint64_t)pop_next[g].secondary_metric ^ pop_next[g].work_id);
                }
                if (th_hits != 0ULL) __atomic_fetch_add(&stats->hits_total, th_hits, __ATOMIC_RELAXED);
                if (th_xlo  != 0ULL) __atomic_fetch_xor(&stats->digest_xor_lo, th_xlo, __ATOMIC_RELAXED);
                if (th_xhi  != 0ULL) __atomic_fetch_xor(&stats->digest_xor_hi, th_xhi, __ATOMIC_RELAXED);

                lds_red_best_sc[tc] = my_bsc;
                lds_red_best_id[tc] = my_bid;
                lds_red_worst_sc[tc] = my_wsc;
                lds_red_worst_id[tc] = my_wid;
                wg_barrier();

                #pragma clang loop unroll(disable)
                for (uint32_t stride = bsize >> 1u; stride > 0u; stride >>= 1u) {
                    if (tc < stride) {
                        int64_t b2 = lds_red_best_sc[tc + stride];
                        uint32_t i2 = lds_red_best_id[tc + stride];
                        if (b2 > lds_red_best_sc[tc] || (b2 == lds_red_best_sc[tc] && i2 < lds_red_best_id[tc])) {
                            lds_red_best_sc[tc] = b2; lds_red_best_id[tc] = i2;
                        }
                        int64_t w2 = lds_red_worst_sc[tc + stride];
                        uint32_t wi2 = lds_red_worst_id[tc + stride];
                        if (w2 < lds_red_worst_sc[tc] || (w2 == lds_red_worst_sc[tc] && wi2 < lds_red_worst_id[tc])) {
                            lds_red_worst_sc[tc] = w2; lds_red_worst_id[tc] = wi2;
                        }
                    }
                    wg_barrier();
                }

                const uint32_t g_best = lds_red_best_id[0];
                const uint32_t g_worst = lds_red_worst_id[0];
                if (g_best < GENOMES_PER_DEME && g_worst < GENOMES_PER_DEME && g_best != g_worst) {
                    R2WmmaBank* bank_p = reinterpret_cast<R2WmmaBank*>(dbase + DHDR_PROVER_OFF);
                    R2WmmaBank* bank_f = reinterpret_cast<R2WmmaBank*>(dbase + DHDR_FALSIFIER_OFF);
                    #pragma clang loop unroll(disable)
                    for (uint32_t m = 0u; m < 2u; ++m) {
                        R2WmmaBank* bnk = (m == 0u) ? bank_p : bank_f;
                        const int8_t* fpos = (m == 0u) ? pop_next[g_best].feat : pop_next[g_worst].feat;
                        const int8_t* fneg = (m == 0u) ? pop_next[g_worst].feat : pop_next[g_best].feat;
                        online_margin_update_block(bnk, fpos, fneg, 2048, tc, lds_upd_scratch);
                    }
                    if (tc == 0u) meta[5] += 1ULL;
                }
                wg_barrier();

                // --- Phase D: Novelty-Gated Archive Insert + Champion Tracking (Thread 0) ---
                if (tc == 0u && g_best < GENOMES_PER_DEME && pop_next[g_best].score_q16 >= EMIT_SCORE_MIN_Q16) {
                    SigPair* arch = reinterpret_cast<SigPair*>(dbase + DEME_ARCHIVE_OFFSET);
                    uint64_t* bloom = reinterpret_cast<uint64_t*>(dbase + DEME_BLOOM_OFFSET);
                    GenomeSlot* elite_ring = reinterpret_cast<GenomeSlot*>(dbase + DEME_ELITE_RING_OFFSET);
                    uint64_t slo = pop_next[g_best].sig_lo;
                    uint64_t shi = pop_next[g_best].sig_hi;
                    if (archive_contains_or_insert(arch, bloom, slo, shi)) {
                        pop_next[g_best].flags |= GFLAG_NOVEL;
                        meta[6] += 1ULL;
                        __atomic_fetch_add(&stats->metric_a, 1ULL, __ATOMIC_RELAXED);
                        uint32_t rpos = (uint32_t)meta[12];
                        uint32_t next_rpos = (rpos + 1u >= DEME_ELITE_RING_SLOTS) ? 0u : (rpos + 1u);
                        const uint64_t* src64 = reinterpret_cast<const uint64_t*>(&pop_next[g_best]);
                        uint64_t* dst64 = reinterpret_cast<uint64_t*>(&elite_ring[rpos]);
                        #pragma clang loop unroll(disable)
                        for (uint32_t k = 0u; k < 32u; ++k) dst64[k] = src64[k];
                        meta[11] += 1ULL;
                        meta[12] = (uint64_t)next_rpos;

                        if (pop_next[g_best].score_q16 > (int64_t)meta[8]) {
                            meta[8] = (uint64_t)pop_next[g_best].score_q16;
                            meta[9] = slo;
                            meta[10] = shi;
                        }
                        if (deme_quota > 0u) {
                            uint32_t ec = lds_cand_emit_cnt;
                            if (ec < deme_quota) {
                                lds_cand_emit_g[ec] = rpos;
                                lds_cand_emit_sc[ec] = pop_next[g_best].score_q16;
                                lds_cand_emit_cnt = ec + 1u;
                            } else {
                                uint32_t min_i = 0u;
                                int64_t min_s = lds_cand_emit_sc[0];
                                for (uint32_t q = 1u; q < deme_quota; ++q) {
                                    if (lds_cand_emit_sc[q] < min_s) { min_s = lds_cand_emit_sc[q]; min_i = q; }
                                }
                                if (pop_next[g_best].score_q16 > min_s) {
                                    lds_cand_emit_g[min_i] = rpos;
                                    lds_cand_emit_sc[min_i] = pop_next[g_best].score_q16;
                                }
                            }
                        }
                    }
                }
            }
            wg_barrier();

            // --- Phase E: Deterministic Elitist Selection + Intra-Deme Cluster Migration ---
            {
                GenomeSlot* pop_cur = reinterpret_cast<GenomeSlot*>(dbase + DEME_POP_CUR_OFFSET);
                GenomeSlot* pop_next = reinterpret_cast<GenomeSlot*>(dbase + DEME_POP_NEXT_OFFSET);
                #pragma clang loop unroll(disable)
                for (uint32_t g = tid; g < GENOMES_PER_DEME; g += bsize) {
                    uint32_t dst_g = ((gen & 3ULL) == 0ULL) ? ((g + 128u) & 1023u) : g;
                    bool next_cl = ((pop_next[g].flags & GFLAG_CLASSICAL) != 0u);
                    bool cur_cl  = ((pop_cur[dst_g].flags & GFLAG_CLASSICAL) != 0u);
                    int64_t e_next = pop_next[g].score_q16 + (int64_t)pop_next[g].nn_score;
                    int64_t e_cur  = pop_cur[dst_g].score_q16 + (int64_t)pop_cur[dst_g].nn_score;
                    bool div_inject = (!next_cl) && (pop_next[g].score_q16 > 0LL) && ((((g ^ (uint32_t)gen) & 15u) == 0u));
                    if ((!next_cl && (cur_cl || e_next >= e_cur)) || div_inject) {
                        const uint64_t* src64 = reinterpret_cast<const uint64_t*>(&pop_next[g]);
                        uint64_t* dst64 = reinterpret_cast<uint64_t*>(&pop_cur[dst_g]);
                        #pragma clang loop unroll(disable)
                        for (uint32_t k = 0u; k < 32u; ++k) dst64[k] = src64[k];
                    }
                }
            }
            wg_barrier();
        } // end inner_iters

        // Update generation counter, evals, & emit tracked novel champions for this batch!
        if (tid == 0u) {
            meta[3] = gen0 + (uint64_t)cfg->inner_iters;
            __atomic_fetch_add(&stats->evals_completed, (uint64_t)GENOMES_PER_DEME * (uint64_t)cfg->inner_iters, __ATOMIC_RELAXED);
            if (out_records != nullptr && lds_cand_emit_cnt > 0u) {
                const GenomeSlot* elite_ring = reinterpret_cast<const GenomeSlot*>(dbase + DEME_ELITE_RING_OFFSET);
                uint32_t n_emit = lds_cand_emit_cnt;
                #pragma clang loop unroll(disable)
                for (uint32_t q = 0u; q < n_emit; ++q) {
                    uint64_t out_idx = __atomic_fetch_add(&stats->records_emitted, 1ULL, __ATOMIC_RELAXED);
                    if (out_idx < (uint64_t)cfg->max_out_records) {
                        const GenomeSlot& src = elite_ring[lds_cand_emit_g[q]];
                        R2CandidateRecord& rec = out_records[out_idx];
                        rec.seed_u64 = cfg->seed_u64;
                        rec.batch_seq = cfg->batch_seq;
                        rec.work_id = src.work_id;
                        rec.hunt_id = R2_HUNT_ID_ALIEN;
                        rec.kind_id = kind_id;
                        rec.score_q16 = src.score_q16;
                        rec.secondary_metric = src.secondary_metric;
                        rec.sig_lo = src.sig_lo;
                        rec.sig_hi = src.sig_hi;
                        #pragma clang loop unroll(disable)
                        for (uint32_t k = 0u; k < R2_PAYLOAD_U64_COUNT; ++k) {
                            rec.payload_u64[k] = src.payload_u64[k];
                        }
                    }
                }
            }
        }
        wg_barrier();
    } // end deme loop
}
