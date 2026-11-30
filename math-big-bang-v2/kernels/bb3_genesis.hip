// SILICON-GENESIS Phase 2B — 5-Family 100% Unbiased Evolutionary Discovery + Real 4-Lane SemSig-v3 + 2-Tier G-PSYNC
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO floating-point types/ops, ZERO scratch spills, ZERO integer divisions.
//
// Anti-Leakage & Honesty Invariants:
//   * ZERO holdout templates, ZERO holdout constants, ZERO holdout-specific depth bonuses.
//   * filter_mode=0 (Guided Genesis), filter_mode=1 (Uniform Random Ablation), and
//     filter_mode=2 (Scrambled-Noise Null Control) execute the EXACT SAME unbiased decoder,
//     algebraic/dynamical evaluator, generic soft_fitness_q10, Gate_T, and real SemSig-v3 probes.
//   * filter_mode ONLY controls candidate input stream: ProposalSlot evolutionary mutations (0),
//     uniform random raw draws (1), or XOR-scrambled uniform random raw draws (2).
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//       -std=c++17 -Wall -Wextra -Werror kernels/bb3_genesis.hip \
//       -o E:\math-big-bang-v2\hsaco\bb3_genesis.hsaco

#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef int int32_t;

// ---------------------------------------------------------------------------
// Exact 7-Round BLAKE3_u64("SG3:RNG", seed || epoch || kernel_id || work_id)
// Precomputed derive_key_context("SG3:RNG") chaining value:
//   [0xb0bb084d, 0x18ff7d38, 0x2cd78624, 0x0b2c4d4d,
//    0xdb3cb07d, 0x3be5b9a6, 0xed9143b9, 0xb6e75813]
// ---------------------------------------------------------------------------

DEV uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

#define B3_G(a, b, c, d, mx, my)            \
    do {                                    \
        a = a + b + (mx);                   \
        d = rotr32(d ^ a, 16u);             \
        c = c + d;                          \
        b = rotr32(b ^ c, 12u);             \
        a = a + b + (my);                   \
        d = rotr32(d ^ a, 8u);              \
        c = c + d;                          \
        b = rotr32(b ^ c, 7u);              \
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

DEV uint64_t bb3_sg3_rng_seed(uint64_t seed, uint64_t epoch, uint64_t kernel_id, uint64_t work_id) {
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
    uint32_t v14 = 32u;   // block_len = 32 bytes (4 x u64)
    uint32_t v15 = 75u;   // CHUNK_START(1)|CHUNK_END(2)|ROOT(8)|DERIVE_KEY_MATERIAL(64)

    uint32_t w0 = (uint32_t)(seed & 0xFFFFFFFFULL);
    uint32_t w1 = (uint32_t)(seed >> 32);
    uint32_t w2 = (uint32_t)(epoch & 0xFFFFFFFFULL);
    uint32_t w3 = (uint32_t)(epoch >> 32);
    uint32_t w4 = (uint32_t)(kernel_id & 0xFFFFFFFFULL);
    uint32_t w5 = (uint32_t)(kernel_id >> 32);
    uint32_t w6 = (uint32_t)(work_id & 0xFFFFFFFFULL);
    uint32_t w7 = (uint32_t)(work_id >> 32);
    uint32_t z  = 0u;

    // 7 rounds with exact BLAKE3 message permutation [2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]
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

// ---------------------------------------------------------------------------
// Zero-Division Pure-Integer Modulo Helpers (Zero v_rcp_f32 Lowering!)
// ---------------------------------------------------------------------------

DEV uint32_t rem3_u32(uint32_t x) {
    uint32_t q = (uint32_t)(((uint64_t)x * 0xAAAAAAABULL) >> 33);
    return x - q * 3u;
}

DEV uint32_t rem5_u32(uint32_t x) {
    uint32_t q = (uint32_t)(((uint64_t)x * 0xCCCCCCCDULL) >> 34);
    return x - q * 5u;
}

DEV uint32_t rem7_u16(uint32_t x) {
    uint32_t v = x & 0xFFFFu;
    uint32_t q = (uint32_t)(((uint64_t)v * 0x92492493ULL) >> 34);
    uint32_t r = v - q * 7u;
    return (r >= 7u) ? (r - 7u) : r;
}

DEV uint32_t rem9_u16(uint32_t x) {
    uint32_t v = x & 0xFFFFu;
    uint32_t q = (uint32_t)(((uint64_t)v * 0x38E38E39ULL) >> 33);
    uint32_t r = v - q * 9u;
    return (r >= 9u) ? (r - 9u) : r;
}

// Exact modulo for 1 <= m <= 16384 (zero divisions; O(1) for power-of-2 m)
DEV uint32_t mod_u14(uint64_t x, uint32_t m) {
    if (m <= 1u) return 0u;
    if ((m & (m - 1u)) == 0u) return (uint32_t)(x & (uint64_t)(m - 1u));
    uint32_t r = (uint32_t)(x & 0x3FFFFFFFULL);
    #pragma clang loop unroll(disable)
    for (int32_t bit = 16; bit >= 0; bit--) {
        uint32_t sub = m << (uint32_t)bit;
        if (r >= sub) r -= sub;
    }
    return r;
}

// Exact modulo for small divisor 1 <= m <= 16 on small x <= 63
DEV uint32_t mod_small(uint32_t x, uint32_t m) {
    if (m <= 1u) return 0u;
    uint32_t r = x & 63u;
    #pragma clang loop unroll(disable)
    for (int32_t bit = 5; bit >= 0; bit--) {
        uint32_t sub = m << (uint32_t)bit;
        if (r >= sub) r -= sub;
    }
    return r;
}

// ---------------------------------------------------------------------------
// Frozen Binary ABI Layouts (64 B ProposalSlot, 256 B GenesisCandidate)
// ---------------------------------------------------------------------------

struct alignas(64) ProposalSlot {
    uint64_t proposal_id;
    uint64_t parent_slot_hash;
    uint32_t epoch;
    uint8_t  family_id;
    uint8_t  stratum;
    uint8_t  op_mode;
    uint8_t  flags;
    uint32_t def_mask;
    uint32_t param_shape;
    uint64_t seed_mix;
    uint64_t target_anchor_mask;
    uint32_t priority_q10;
    uint32_t budget_steps;
    uint64_t reserved;
};

struct alignas(64) GenesisCandidate {
    uint64_t canon_key;
    uint32_t work_id;
    uint32_t local_idx;
    uint8_t  family_id;
    uint8_t  stratum;
    uint16_t flags;
    uint32_t def_mask;
    uint32_t param_shape;
    uint32_t dyn_desc;
    uint32_t sat_popcount;
    uint32_t raw_complexity_q10;
    uint32_t eff_depth_q10;
    uint32_t gpsync_lag_qmin;
    uint64_t semsig[16];
    uint64_t anchor_lsh64;
    uint64_t neg_inv_lsh0;
    uint64_t payload[8];
};

static_assert(sizeof(ProposalSlot) == 64, "ProposalSlot must be 64 B");
static_assert(sizeof(GenesisCandidate) == 256, "GenesisCandidate must be 256 B");

static constexpr uint16_t FL_GPSYNC_T1   = 1u << 0;
static constexpr uint16_t FL_GPSYNC_T2   = 1u << 1;
static constexpr uint16_t FL_MODEL_GE2   = 1u << 2;
static constexpr uint16_t FL_REVERSIBLE  = 1u << 3;
static constexpr uint16_t FL_CONFLUENT   = 1u << 4;
static constexpr uint16_t FL_SAT_GE_64   = 1u << 5;
static constexpr uint16_t FL_GATE_T_DYN  = 1u << 6;

static constexpr uint32_t AISLOT_FLAG_OCCUPIED = 1u << 5;

// Packed bit-field helpers
DEV uint32_t get2(uint64_t tab, uint32_t idx) { return (uint32_t)((tab >> (idx << 1)) & 3ULL); }
DEV uint32_t get3(uint64_t tab, uint32_t idx) { return (uint32_t)((tab >> (idx * 3u)) & 7ULL); }
DEV uint32_t get4(uint64_t tab, uint32_t idx) { return (uint32_t)((tab >> (idx << 2)) & 15ULL); }

DEV uint64_t set2(uint64_t tab, uint32_t idx, uint32_t val) {
    uint32_t sh = idx << 1;
    return (tab & ~(3ULL << sh)) | ((uint64_t)(val & 3u) << sh);
}

DEV uint64_t set3(uint64_t tab, uint32_t idx, uint32_t val) {
    uint32_t sh = idx * 3u;
    return (tab & ~(7ULL << sh)) | ((uint64_t)(val & 7u) << sh);
}

DEV uint64_t set4(uint64_t tab, uint32_t idx, uint32_t val) {
    uint32_t sh = idx << 2;
    return (tab & ~(15ULL << sh)) | ((uint64_t)(val & 15u) << sh);
}

DEV uint64_t swap3(uint64_t tab, uint32_t i, uint32_t j) {
    uint32_t vi = get3(tab, i);
    uint32_t vj = get3(tab, j);
    tab = set3(tab, i, vj);
    return set3(tab, j, vi);
}

DEV uint64_t swap4(uint64_t tab, uint32_t i, uint32_t j) {
    uint32_t vi = get4(tab, i);
    uint32_t vj = get4(tab, j);
    tab = set4(tab, i, vj);
    return set4(tab, j, vi);
}

// Lookup occupied AISlot matching (family_id, stratum).
// AISlot layout (256 B = 32 x u64):
//   u64[25] = param_shape(lo32) | dyn_desc(hi32)  [param_shape bits 28..29 = stratum]
//   u64[26] = family_id(16b) | archive_flags(16b) | deg_in(16b) | deg_out(16b)
//   u64[27..29] = compact_payload[0..24] = parent (p1, p2, p3)
DEV bool load_ai_parent(
    const uint64_t* ai_slots_raw,
    uint32_t ai_slot_count,
    uint64_t slot_hash,
    uint32_t family_id,
    uint32_t stratum,
    uint64_t& out_p1,
    uint64_t& out_p2,
    uint64_t& out_p3,
    uint32_t& out_pshape
) {
    if (ai_slots_raw == nullptr || ai_slot_count == 0u) return false;
    uint32_t idx = mod_u14(slot_hash, ai_slot_count);
    uint32_t base = idx * 32u;
    uint64_t w26 = ai_slots_raw[base + 26u];
    uint32_t p_fam = (uint32_t)(w26 & 0xFFFFULL);
    uint32_t p_aflags = (uint32_t)((w26 >> 16) & 0xFFFFULL);
    if ((p_aflags & AISLOT_FLAG_OCCUPIED) == 0u) return false;
    uint32_t p_pshape = (uint32_t)(ai_slots_raw[base + 25u] & 0xFFFFFFFFULL);
    uint32_t p_strat = (p_pshape >> 28) & 3u;
    if (p_fam != family_id || p_strat != stratum) return false;
    out_p1 = ai_slots_raw[base + 27u];
    out_p2 = ai_slots_raw[base + 28u];
    out_p3 = ai_slots_raw[base + 29u];
    out_pshape = p_pshape;
    return true;
}

// ---------------------------------------------------------------------------
// Generic Family Evaluators (100% Identical Across filter_mode = 0, 1, 2!)
// ---------------------------------------------------------------------------

// Family 1 S1: Execute 12-bit sequential LSB/MSB transducer rollout on x_in
DEV uint32_t eval_transducer_12(
    uint32_t q_cnt,
    uint32_t dir_flag,
    uint64_t t_b0,
    uint64_t t_b1,
    uint32_t o_b0,
    uint32_t o_b1,
    uint32_t x_in,
    uint32_t& vis_mask
) {
    uint32_t q = 0u;
    uint32_t y = 0u;
    vis_mask |= 1u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 12u; i++) {
        uint32_t bit_pos = (dir_flag == 0u) ? i : (11u - i);
        uint32_t b = (x_in >> bit_pos) & 1u;
        uint32_t ob = (b == 0u) ? ((o_b0 >> q) & 1u) : ((o_b1 >> q) & 1u);
        uint32_t qn = (b == 0u) ? get4(t_b0, q) : get4(t_b1, q);
        qn = mod_small(qn, q_cnt);
        y |= (ob << bit_pos);
        q = qn;
        vis_mask |= (1u << q);
    }
    return y;
}

// Family 2: Apply 8-bit 1D ECA neighborhood function on 64-cell ring
DEV uint64_t eval_eca8_ring(uint32_t eca, uint64_t st) {
    uint64_t L = (st << 1) | (st >> 63);
    uint64_t R = (st >> 1) | (st << 63);
    uint64_t nl = ~L, ns = ~st, nr = ~R;
    uint64_t f = 0ULL;
    if (eca & (1u << 0)) f |= (nl & ns & nr);
    if (eca & (1u << 1)) f |= (nl & ns &  R);
    if (eca & (1u << 2)) f |= (nl & st & nr);
    if (eca & (1u << 3)) f |= (nl & st &  R);
    if (eca & (1u << 4)) f |= ( L & ns & nr);
    if (eca & (1u << 5)) f |= ( L & ns &  R);
    if (eca & (1u << 6)) f |= ( L & st & nr);
    if (eca & (1u << 7)) f |= ( L & st &  R);
    return f;
}

// Family 3: Symmetric upper-triangular active-pair index for 0 <= a <= b < n
DEV uint32_t inet_pair_idx(uint32_t a, uint32_t b, uint32_t n) {
    if (a > b) { uint32_t t = a; a = b; b = t; }
    return ((a * (2u * n - a + 1u)) >> 1) + (b - a);
}

DEV uint32_t inet_mk_tok(uint32_t d, uint32_t a, uint32_t b) {
    if (a > b) { uint32_t t = a; a = b; b = t; }
    return ((d & 3u) << 6) | ((a & 7u) << 3) | (b & 7u);
}

DEV bool inet_push(uint64_t& net, uint32_t d, uint32_t x, uint32_t y) {
    uint32_t tok = inet_mk_tok(d, x, y);
    #pragma clang loop unroll(disable)
    for (uint32_t s = 0u; s < 8u; s++) {
        uint32_t sh = s << 3;
        if (((net >> sh) & 0xFFULL) == 0ULL) {
            net |= ((uint64_t)tok << sh);
            return true;
        }
    }
    return false;
}

// Genuine 8-slot active-pair reduction simulator (2 strategies: pick_hi=false lowest-slot vs pick_hi=true highest-slot)
// Rules: 0=ANNIH, 1=COMM, 2=ERASE, 3=DUP, 4=SWAP. Overflow or 24-step timeout = DIVERGENCE!
DEV bool inet_simulate(
    uint64_t rtable,
    uint32_t n,
    uint64_t init_net,
    bool pick_hi,
    uint32_t& out_steps,
    uint32_t& out_used_acts,
    uint64_t& out_nf_sum,
    uint32_t& out_nf_cnt
) {
    uint64_t net = init_net;
    uint32_t used = 0u;
    uint32_t steps = 0u;
    uint64_t nf_sum = 0ULL;
    uint32_t nf_cnt = 0u;

    #pragma clang loop unroll(disable)
    for (uint32_t iter = 0u; iter < 24u; iter++) {
        if (net == 0ULL) {
            out_steps = steps;
            out_used_acts = used;
            out_nf_sum = nf_sum;
            out_nf_cnt = nf_cnt;
            return true;
        }
        uint32_t slot = 8u;
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < 8u; k++) {
            uint32_t s = pick_hi ? (7u - k) : k;
            if (((net >> (s << 3)) & 0xFFULL) != 0ULL) {
                slot = s;
                break;
            }
        }
        if (slot >= 8u) break;
        uint32_t sh = slot << 3;
        uint32_t tok = (uint32_t)((net >> sh) & 0xFFULL);
        net &= ~(0xFFULL << sh);
        uint32_t d = (tok >> 6) & 3u;
        uint32_t a = (tok >> 3) & 7u;
        uint32_t b = tok & 7u;
        if (a >= n || b >= n || d == 0u) {
            out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
            return false;
        }
        uint32_t pi = inet_pair_idx(a, b, n);
        if (pi >= 16u) {
            out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
            return false;
        }
        uint32_t act = get4(rtable, pi);
        if (act >= 5u) {
            out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
            return false;
        }
        used |= (1u << act);
        steps++;
        uint32_t aux_a = (a + 1u == n) ? 0u : (a + 1u);
        uint32_t aux_b = (b + 1u == n) ? 0u : (b + 1u);

        if (act == 0u) {
            // ANNIH: identical agents cancel cleanly; distinct agents connect aux wires at d-1
            if (a != b && d > 1u) {
                if (!inet_push(net, d - 1u, aux_a, aux_b)) {
                    out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
                    return false;
                }
            } else {
                nf_sum += sm64_mix(((uint64_t)a << 8) | (uint64_t)b | ((uint64_t)act << 16));
                nf_cnt++;
            }
        } else if (act == 1u) {
            // COMM: self-commutation loops; distinct agents spawn 2 crossed aux pairs at d-1
            if (a == b) {
                if (!inet_push(net, d, a, b)) {
                    out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
                    return false;
                }
            } else if (d > 1u) {
                if (!inet_push(net, d - 1u, a, aux_b) || !inet_push(net, d - 1u, b, aux_a)) {
                    out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
                    return false;
                }
            } else {
                nf_sum += sm64_mix(((uint64_t)a << 8) | (uint64_t)b | ((uint64_t)act << 16));
                nf_cnt++;
            }
        } else if (act == 2u) {
            // ERASE: eraser absorbs partner and propagates to aux_b at d-1
            if (a != b && d > 1u) {
                if (!inet_push(net, d - 1u, a, aux_b)) {
                    out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
                    return false;
                }
            } else {
                nf_sum += sm64_mix(((uint64_t)a << 8) | (uint64_t)b | ((uint64_t)act << 16));
                nf_cnt++;
            }
        } else if (act == 3u) {
            // DUP: self-duplication diverges exponentially; distinct agents duplicate at d-1
            if (a == b) {
                if (!inet_push(net, d, a, b) || !inet_push(net, d, a, b)) {
                    out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
                    return false;
                }
            } else if (d > 1u) {
                if (!inet_push(net, d - 1u, a, a) || !inet_push(net, d - 1u, b, b)) {
                    out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
                    return false;
                }
            } else {
                if (!inet_push(net, 1u, a, a)) {
                    out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
                    return false;
                }
            }
        } else {
            // SWAP: preserves depth d (cycles diverge unless reaching an annihilating/erasing pair)
            if (a == b) {
                if (!inet_push(net, d, a, b)) {
                    out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
                    return false;
                }
            } else {
                if (!inet_push(net, d, aux_a, aux_b)) {
                    out_steps = steps; out_used_acts = used; out_nf_sum = nf_sum; out_nf_cnt = nf_cnt;
                    return false;
                }
            }
        }
    }
    out_steps = steps;
    out_used_acts = used;
    out_nf_sum = nf_sum;
    out_nf_cnt = nf_cnt;
    return (net == 0ULL);
}

// ---------------------------------------------------------------------------
// Real Mathematical/Dynamical Candidate Probe Evaluator for SemSig-v3 (Zero Hash-Coins!)
// Evaluates the actual finite operation / transducer / CA / INET / PL map on (x, y)
// ---------------------------------------------------------------------------

DEV uint32_t eval_cand_op(
    uint32_t family_id,
    uint32_t stratum,
    uint32_t param_shape,
    uint64_t p1,
    uint64_t p2,
    uint64_t p3,
    uint32_t x,
    uint32_t y
) {
    if (family_id == 0u) {
        if (stratum == 3u) {
            return get3(p1, (x ^ y) & 7u);
        }
        uint32_t n = (stratum == 1u) ? 4u : 3u;
        uint32_t a = (n == 4u) ? (x & 3u) : rem3_u32(x & 15u);
        uint32_t b = (n == 4u) ? (y & 3u) : rem3_u32(y & 15u);
        uint32_t v1 = get2(p1, a * n + b);
        uint32_t v2 = get2(p2, a * n + b);
        uint32_t ua = (uint32_t)((p3 >> (a << 1)) & 3ULL);
        return (v1 ^ (v2 << 2) ^ (ua << 4)) & 63u;
    }
    if (family_id == 1u) {
        if (stratum == 0u) {
            return get2(p1, (x ^ (y << 1)) & 7u);
        }
        if (stratum == 1u) {
            uint32_t q_cnt = (param_shape >> 16) & 0xFFu;
            if (q_cnt < 2u || q_cnt > 8u) q_cnt = 2u;
            uint32_t q = mod_small(y & 15u, q_cnt);
            uint32_t o0 = (uint32_t)(p3 & 0xFFFFULL);
            uint32_t o1 = (uint32_t)((p3 >> 16) & 0xFFFFULL);
            uint32_t out4 = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t t = 0u; t < 4u; t++) {
                uint32_t b = (x >> t) & 1u;
                uint32_t ob = (b == 0u) ? ((o0 >> q) & 1u) : ((o1 >> q) & 1u);
                uint32_t qn = (b == 0u) ? get4(p1, q) : get4(p2, q);
                q = mod_small(qn, q_cnt);
                out4 |= (ob << t);
            }
            return out4 | (q << 4);
        }
        if (stratum == 2u) {
            uint32_t a = rem3_u32(x & 15u);
            uint32_t b = rem3_u32(y & 15u);
            uint32_t tv = get2(p1, a * 3u + b);
            uint32_t wv = get2(p2, a * 3u + b);
            return tv | (wv << 2);
        }
        return get3(p1, (x ^ y) & 7u);
    }
    if (family_id == 2u) {
        if (stratum == 0u) {
            uint32_t idx = (x ^ y) & 7u;
            return (uint32_t)((p1 >> idx) & 1ULL);
        }
        if (stratum == 1u) {
            uint32_t idx = ((x & 7u) | ((y & 1u) << 3));
            return (uint32_t)((p1 >> idx) & 1ULL);
        }
        if (stratum == 2u) {
            return get4(p1, (x ^ y) & 15u);
        }
        return get3(p1, (x ^ y) & 7u);
    }
    if (family_id == 3u) {
        uint32_t n = 3u + stratum;
        uint32_t a = mod_small(x & 15u, n);
        uint32_t b = mod_small(y & 15u, n);
        uint32_t pi = inet_pair_idx(a, b, n);
        return (pi < 16u) ? get4(p1, pi) : 0u;
    }
    // Family 4: PL_DYADIC 1-step integer evaluation (matches exact Fam 4 encoding!)
    int32_t ap = (int32_t)(p1 & 7ULL) - 3;
    int32_t an = (int32_t)((p1 >> 4) & 7ULL) - 3;
    uint32_t sr = (uint32_t)((p1 >> 8) & 3ULL);
    int32_t bp = ((int32_t)((p1 >> 12) & 15ULL) - 7) * 32;
    int32_t bn = ((int32_t)((p1 >> 16) & 15ULL) - 7) * 32;
    int32_t th = ((int32_t)((p1 >> 20) & 7ULL) - 3) * 32;
    int32_t xv = ((int32_t)((x ^ (y << 2)) & 127u) - 64) * 4;
    int32_t yv = (xv >= th) ? (((xv * ap) >> sr) + bp) : (((xv * an) >> sr) + bn);
    return (uint32_t)(yv + 1024) & 0x7FFu;
}

// ---------------------------------------------------------------------------
// Kernel 1: bb3_genesis_generate
// ---------------------------------------------------------------------------

KERNEL void bb3_genesis_generate(
    uint64_t seed,
    uint64_t epoch,
    uint64_t kernel_id,
    uint32_t work_start,
    uint32_t work_count,
    const ProposalSlot* proposals,
    uint32_t proposal_count,
    const uint64_t* ai_slots_raw,
    uint32_t ai_slot_count,
    const uint64_t* anchor_probes,
    const uint64_t* dynamic_probes,
    uint32_t out_cap,
    uint32_t filter_mode,
    GenesisCandidate* out_candidates,
    uint32_t* out_counters
) {
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (gid >= work_count) return;

    uint32_t work_id = work_start + gid;
    uint64_t rng = bb3_sg3_rng_seed(seed, epoch, kernel_id, (uint64_t)work_id);

    // Decode ProposalSlot (strictly keyed by logical work_id for chunk-invariance!)
    uint32_t family_id = 0u;
    uint32_t stratum = 0u;
    uint32_t op_mode = 0u;
    uint32_t def_mask = 0xFFFFFFFFu;
    uint64_t parent_h1 = 0ULL;
    uint64_t parent_h2 = 0ULL;
    if (proposals != nullptr && work_id < proposal_count) {
        const ProposalSlot ps = proposals[work_id];
        family_id = rem5_u32((uint32_t)ps.family_id);
        stratum = (uint32_t)(ps.stratum & 3u);
        op_mode = (uint32_t)ps.op_mode;
        def_mask = ps.def_mask;
        parent_h1 = ps.parent_slot_hash;
        parent_h2 = ps.target_anchor_mask;
        rng ^= sm64_mix(ps.seed_mix ^ parent_h1 ^ ((uint64_t)op_mode << 56));
    } else {
        stratum = work_id & 3u;
        family_id = rem5_u32(work_id >> 2);
    }

    // filter_mode ONLY controls input stream:
    //   0 = Guided Genesis (honors ProposalSlot op_mode 0..4)
    //   1 = Matched-Budget Uniform Random Ablation (forces op_mode = 0)
    //   2 = Null-Control Scrambled Noise (forces op_mode = 0 + pre-evaluator noise scramble)
    if (filter_mode != 0u) {
        op_mode = 0u;
    }

    uint64_t r0 = sm64_next(rng);
    uint64_t r1 = sm64_next(rng);
    uint64_t r2 = sm64_next(rng);
    uint64_t r3 = sm64_next(rng);
    uint64_t r4 = sm64_next(rng);

    // Load parent(s) from L2 AISlot mirror when op_mode in {1..4}
    uint64_t par1_p1 = 0ULL, par1_p2 = 0ULL, par1_p3 = 0ULL;
    uint32_t par1_ps = 0u;
    bool has_par1 = false;
    uint64_t par2_p1 = 0ULL, par2_p2 = 0ULL, par2_p3 = 0ULL;
    uint32_t par2_ps = 0u;
    bool has_par2 = false;
    if (op_mode >= 1u && op_mode <= 4u && ai_slots_raw != nullptr && ai_slot_count > 0u) {
        has_par1 = load_ai_parent(ai_slots_raw, ai_slot_count, parent_h1, family_id, stratum,
                                  par1_p1, par1_p2, par1_p3, par1_ps);
        if (op_mode == 3u && has_par1) {
            has_par2 = load_ai_parent(ai_slots_raw, ai_slot_count, parent_h2, family_id, stratum,
                                      par2_p1, par2_p2, par2_p3, par2_ps);
        }
    }
    if (!has_par1) op_mode = 0u;

    uint64_t p0 = 0ULL, p1 = 0ULL, p2 = 0ULL, p3 = 0ULL;
    uint64_t p4 = 0ULL, p5 = 0ULL, p6 = 0ULL, p7 = 0ULL;
    uint16_t flags = 0u;
    uint32_t param_shape = 0u;
    uint32_t dyn_desc = 0u;
    uint32_t raw_comp_q10 = 1024u;
    uint32_t eff_depth_q10 = 2048u;
    uint32_t lag_qmin = 0u;
    uint32_t inv_lo = 0u;
    uint32_t soft_fitness_q10 = 0u;
    uint64_t trace_acc0 = 0ULL;
    uint64_t trace_acc1 = 0ULL;

    // -----------------------------------------------------------------------
    // FAMILY 0: TypedStruct (Stratified S0..S3, s <= 4 sorts, <= 8 ops, DefMask)
    // -----------------------------------------------------------------------
    if (family_id == 0u) {
        if (stratum == 3u) {
            // S3: General 3-bit map {0..7} -> {0..7} (24 bits; 8^8 = 16,777,216 space)
            uint32_t n = 8u;
            uint64_t perm = r1 & 0xFFFFFFULL;
            if (op_mode == 1u) {
                // 1-entry mutation
                perm = set3(par1_p1 & 0xFFFFFFULL, (uint32_t)(r0 & 7u), (uint32_t)((r0 >> 8) & 7u));
            } else if (op_mode == 2u) {
                // 2-entry transposition swap
                perm = swap3(par1_p1 & 0xFFFFFFULL, (uint32_t)(r0 & 7u), (uint32_t)((r0 >> 8) & 7u));
            } else if (op_mode == 3u && has_par2) {
                // Entry-wise crossover
                perm = 0ULL;
                for (uint32_t x = 0u; x < 8u; x++) {
                    uint32_t v = ((r0 >> x) & 1ULL) ? get3(par1_p1, x) : get3(par2_p1, x);
                    perm = set3(perm, x, v);
                }
            } else if (op_mode == 4u) {
                // Generic CEGAR defect repair: fix first duplicate output or weight/involution defect
                perm = par1_p1 & 0xFFFFFFULL;
                uint32_t seen = 0u;
                uint32_t dup_x = 8u;
                for (uint32_t x = 0u; x < 8u; x++) {
                    uint32_t y = get3(perm, x);
                    if (seen & (1u << y)) { if (dup_x == 8u) dup_x = x; }
                    seen |= (1u << y);
                }
                if (dup_x < 8u && seen != 0xFFu) {
                    uint32_t miss = (uint32_t)__builtin_ctz((~seen) & 0xFFu);
                    perm = set3(perm, dup_x, miss);
                } else {
                    // Already bijective: repair first Hamming-weight mismatch or swap 2 entries
                    uint32_t bad_x = 8u;
                    for (uint32_t x = 0u; x < 8u; x++) {
                        if (__builtin_popcount(x) != __builtin_popcount(get3(perm, x))) { bad_x = x; break; }
                    }
                    if (bad_x < 8u) {
                        uint32_t target_w = (uint32_t)__builtin_popcount(bad_x);
                        uint32_t swap_j = (uint32_t)(r0 & 7u);
                        for (uint32_t j = 0u; j < 8u; j++) {
                            if (j != bad_x && (uint32_t)__builtin_popcount(get3(perm, j)) == target_w
                                && (uint32_t)__builtin_popcount(j) != target_w) {
                                swap_j = j;
                                break;
                            }
                        }
                        perm = swap3(perm, bad_x, swap_j);
                    } else {
                        perm = swap3(perm, (uint32_t)(r0 & 7u), (uint32_t)((r0 >> 8) & 7u));
                    }
                }
            }
            if (filter_mode == 2u) {
                perm = (perm ^ r2) & 0xFFFFFFULL;
            }

            // Unbiased evaluator (100% identical for all filter_mode!)
            uint32_t used = 0u, cons_cnt = 0u, invol_cnt = 0u, nonid = 0u, nonlin = 0u, moved_cnt = 0u;
            uint32_t p_zero = get3(perm, 0u);
            for (uint32_t x = 0u; x < 8u; x++) {
                uint32_t y = get3(perm, x);
                used |= (1u << y);
                if (__builtin_popcount(x) == __builtin_popcount(y)) cons_cnt++;
                if (get3(perm, y) == x) invol_cnt++;
                if (y != x) { nonid = 1u; moved_cnt++; }
                if (x > 0u && x < 7u) {
                    uint32_t y1 = get3(perm, x ^ 1u);
                    if ((y ^ y1 ^ p_zero) != get3(perm, 1u)) nonlin = 1u;
                }
                trace_acc0 = sm64_mix(trace_acc0 ^ ((uint64_t)(y + 1u) << (x * 7u)));
            }
            uint32_t bij = (used == 0xFFu) ? 1u : 0u;
            uint32_t cons = (cons_cnt == 8u) ? 1u : 0u;
            uint32_t invol = (invol_cnt == 8u) ? 1u : 0u;
            uint32_t distinct_cnt = (uint32_t)__builtin_popcount(used);
            uint32_t gate_ok = (bij && nonid && (cons || (invol && nonlin))) ? 1u : 0u;

            if (distinct_cnt >= 2u) { inv_lo |= (1u << 0); flags |= FL_MODEL_GE2 | FL_GPSYNC_T1; }
            if (bij && nonid) { inv_lo |= (1u << 5); flags |= FL_REVERSIBLE; }
            if (bij && cons && nonid) inv_lo |= (1u << 13);
            if (bij && invol && nonid) inv_lo |= (1u << 14);
            if (bij && nonlin) inv_lo |= (1u << 8);
            if (gate_ok) flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN;

            soft_fitness_q10 = (distinct_cnt << 6) + (cons_cnt << 5) + (invol_cnt << 5)
                             + (nonid ? 64u : 0u) + (nonlin ? 64u : 0u);
            param_shape = 1u | (1u << 8) | (n << 16) | (3u << 24) | (3u << 28);
            p0 = (uint64_t)(n | (1u << 8) | (3u << 16) | (3u << 24) | (3u << 28)) | ((uint64_t)inv_lo << 32);
            p1 = perm;
            p2 = (uint64_t)used | ((uint64_t)distinct_cnt << 16) | ((uint64_t)moved_cnt << 24);
            uint32_t sym_bin = (bij << 3) | (cons << 2) | (invol << 1) | nonlin;
            uint32_t orb_cls = (invol && nonid) ? 2u : (bij ? 3u : 1u);
            uint32_t quot_id = gate_ok ? (1u + (cons << 1) + nonlin) : 0u;
            dyn_desc = sym_bin | (orb_cls << 8) | (quot_id << 16) | (gate_ok << 24);
            raw_comp_q10 = 1536u;
            // Generic depth: strictly based on symmetry/conservation/involution count (ZERO moved_cnt bonus!)
            eff_depth_q10 = gate_ok ? (1024u + ((1u - cons) << 8) + ((1u - invol) << 8)) : 2816u;
            lag_qmin = (1u << 16);
        } else {
            // S0 (n=3), S1 (n=4), S2 (partial n=3 with DefMask): 100% uniform random / evolutionary tables!
            uint32_t n = (stratum == 1u) ? 4u : 3u;
            uint32_t sorts = (stratum == 2u) ? 2u : 1u;
            uint32_t ops = (stratum == 2u) ? 3u : 2u;
            if (stratum == 2u) {
                def_mask = 0xFFFFFFFEu;
                inv_lo |= (1u << 12);
            }
            uint64_t tab1 = 0ULL, tab2 = 0ULL;
            uint32_t utab = 0u;
            uint32_t n2 = n * n;

            if (op_mode == 0u) {
                for (uint32_t a = 0u; a < n; a++) {
                    uint32_t uv = (n == 4u) ? (uint32_t)((r2 >> (a << 1)) & 3u)
                                            : rem3_u32((uint32_t)((r2 >> (a * 3u)) & 7u));
                    utab |= (uv << (a << 1));
                }
                for (uint32_t idx = 0u; idx < n2; idx++) {
                    uint32_t raw1 = (uint32_t)((r1 >> (idx * 3u)) & 7u);
                    uint32_t raw2 = (uint32_t)((r3 >> (idx * 3u)) & 7u);
                    uint32_t v1 = (n == 4u) ? (raw1 & 3u) : rem3_u32(raw1);
                    uint32_t v2 = (n == 4u) ? (raw2 & 3u) : rem3_u32(raw2);
                    tab1 |= ((uint64_t)v1 << (idx << 1));
                    tab2 |= ((uint64_t)v2 << (idx << 1));
                }
            } else if (op_mode == 1u) {
                tab1 = par1_p1;
                tab2 = par1_p2;
                utab = (uint32_t)(par1_p3 & 0xFFFFULL);
                uint32_t which = rem3_u32((uint32_t)(r0 & 0xFFu));
                uint32_t val = (n == 4u) ? (uint32_t)((r0 >> 16) & 3u) : rem3_u32((uint32_t)((r0 >> 16) & 15u));
                if (which == 0u) {
                    uint32_t idx = (n == 4u) ? (uint32_t)((r0 >> 8) & 15u) : rem9_u16((uint32_t)(r0 >> 8));
                    tab1 = set2(tab1, idx, val);
                } else if (which == 1u) {
                    uint32_t idx = (n == 4u) ? (uint32_t)((r0 >> 8) & 15u) : rem9_u16((uint32_t)(r0 >> 8));
                    tab2 = set2(tab2, idx, val);
                } else {
                    uint32_t idx = (n == 4u) ? (uint32_t)((r0 >> 8) & 3u) : rem3_u32((uint32_t)((r0 >> 8) & 15u));
                    utab = (uint32_t)set2((uint64_t)utab, idx, val);
                }
            } else if (op_mode == 2u) {
                // 2-entry mutation (tab1 + utab or swap in tab1)
                tab1 = par1_p1;
                tab2 = par1_p2;
                utab = (uint32_t)(par1_p3 & 0xFFFFULL);
                uint32_t i1 = (n == 4u) ? (uint32_t)(r0 & 15u) : rem9_u16((uint32_t)r0);
                uint32_t i2 = (n == 4u) ? (uint32_t)((r0 >> 8) & 15u) : rem9_u16((uint32_t)(r0 >> 8));
                uint32_t v1 = get2(tab1, i1);
                uint32_t v2 = get2(tab1, i2);
                tab1 = set2(set2(tab1, i1, v2), i2, v1);
                uint32_t ua_i = (n == 4u) ? (uint32_t)((r0 >> 16) & 3u) : rem3_u32((uint32_t)((r0 >> 16) & 15u));
                uint32_t ua_v = (n == 4u) ? (uint32_t)((r0 >> 24) & 3u) : rem3_u32((uint32_t)((r0 >> 24) & 15u));
                utab = (uint32_t)set2((uint64_t)utab, ua_i, ua_v);
            } else if (op_mode == 3u && has_par2) {
                tab1 = (r0 & 1ULL) ? par1_p1 : par2_p1;
                tab2 = (r0 & 2ULL) ? par1_p2 : par2_p2;
                utab = (uint32_t)(((r0 & 4ULL) ? par1_p3 : par2_p3) & 0xFFFFULL);
            } else {
                // op_mode == 4: generic CEGAR equation-defect repair on tab1 / utab
                tab1 = par1_p1;
                tab2 = par1_p2;
                utab = (uint32_t)(par1_p3 & 0xFFFFULL);
                uint32_t mode = (uint32_t)(r0 & 3u);
                if (mode == 0u) {
                    // Symmetrize first non-commuting pair (a, b)
                    bool fixed = false;
                    for (uint32_t a = 0u; a < n && !fixed; a++) {
                        for (uint32_t b = a + 1u; b < n && !fixed; b++) {
                            if (get2(tab1, a * n + b) != get2(tab1, b * n + a)) {
                                tab1 = set2(tab1, b * n + a, get2(tab1, a * n + b));
                                fixed = true;
                            }
                        }
                    }
                    if (!fixed) {
                        uint32_t idx = (n == 4u) ? (uint32_t)((r0 >> 8) & 15u) : rem9_u16((uint32_t)(r0 >> 8));
                        uint32_t val = (n == 4u) ? (uint32_t)((r0 >> 16) & 3u) : rem3_u32((uint32_t)((r0 >> 16) & 15u));
                        tab1 = set2(tab1, idx, val);
                    }
                } else if (mode == 1u) {
                    // Repair first contraposition defect tab1(a,b) vs tab1(u(b), u(a))
                    bool fixed = false;
                    for (uint32_t a = 0u; a < n && !fixed; a++) {
                        uint32_t ua = (utab >> (a << 1)) & 3u;
                        if (ua >= n) ua = 0u;
                        for (uint32_t b = 0u; b < n && !fixed; b++) {
                            uint32_t ub = (utab >> (b << 1)) & 3u;
                            if (ub >= n) ub = 0u;
                            uint32_t ab = get2(tab1, a * n + b);
                            if (ab != get2(tab1, ub * n + ua)) {
                                tab1 = set2(tab1, ub * n + ua, ab);
                                fixed = true;
                            }
                        }
                    }
                    if (!fixed) {
                        uint32_t idx = (n == 4u) ? (uint32_t)((r0 >> 8) & 3u) : rem3_u32((uint32_t)((r0 >> 8) & 15u));
                        uint32_t val = (n == 4u) ? (uint32_t)((r0 >> 16) & 3u) : rem3_u32((uint32_t)((r0 >> 16) & 15u));
                        utab = (uint32_t)set2((uint64_t)utab, idx, val);
                    }
                } else {
                    // Repair first associativity counterexample (a, b, c)
                    bool fixed = false;
                    for (uint32_t a = 0u; a < n && !fixed; a++) {
                        for (uint32_t b = 0u; b < n && !fixed; b++) {
                            uint32_t ab = get2(tab1, a * n + b);
                            for (uint32_t c = 0u; c < n && !fixed; c++) {
                                uint32_t bc = get2(tab1, b * n + c);
                                uint32_t lhs = get2(tab1, ab * n + c);
                                uint32_t rhs = get2(tab1, a * n + bc);
                                if (lhs != rhs) {
                                    tab1 = set2(tab1, ab * n + c, rhs);
                                    fixed = true;
                                }
                            }
                        }
                    }
                    if (!fixed) {
                        uint32_t idx = (n == 4u) ? (uint32_t)((r0 >> 8) & 15u) : rem9_u16((uint32_t)(r0 >> 8));
                        uint32_t val = (n == 4u) ? (uint32_t)((r0 >> 16) & 3u) : rem3_u32((uint32_t)((r0 >> 16) & 15u));
                        tab1 = set2(tab1, idx, val);
                    }
                }
            }

            if (filter_mode == 2u) {
                // Scramble raw table entries mod n BEFORE identical unbiased evaluator!
                uint64_t s1 = 0ULL, s2 = 0ULL;
                uint32_t su = 0u;
                for (uint32_t a = 0u; a < n; a++) {
                    uint32_t uv = (n == 4u) ? (uint32_t)(((utab >> (a << 1)) ^ (r4 >> (a << 1))) & 3u)
                                            : rem3_u32(((utab >> (a << 1)) & 3u) + (uint32_t)((r4 >> (a * 3u)) & 7u));
                    su |= (uv << (a << 1));
                }
                for (uint32_t idx = 0u; idx < n2; idx++) {
                    uint32_t v1 = get2(tab1, idx);
                    uint32_t v2 = get2(tab2, idx);
                    v1 = (n == 4u) ? ((v1 ^ (uint32_t)((r2 >> (idx << 1)) & 3u)) & 3u)
                                   : rem3_u32(v1 + (uint32_t)((r2 >> (idx * 3u)) & 7u));
                    v2 = (n == 4u) ? ((v2 ^ (uint32_t)((r3 >> (idx << 1)) & 3u)) & 3u)
                                   : rem3_u32(v2 + (uint32_t)((r3 >> (idx * 3u)) & 7u));
                    s1 |= ((uint64_t)v1 << (idx << 1));
                    s2 |= ((uint64_t)v2 << (idx << 1));
                }
                tab1 = s1; tab2 = s2; utab = su;
            }

            // Clamp entries cleanly to [0, n-1] for safety
            if (n == 3u) {
                for (uint32_t a = 0u; a < 3u; a++) {
                    if (((utab >> (a << 1)) & 3u) >= 3u) utab = (uint32_t)set2((uint64_t)utab, a, 0u);
                }
                for (uint32_t idx = 0u; idx < 9u; idx++) {
                    if (get2(tab1, idx) >= 3u) tab1 = set2(tab1, idx, 0u);
                    if (get2(tab2, idx) >= 3u) tab2 = set2(tab2, idx, 0u);
                }
            }

            // Verify universal algebraic laws & continuous satisfaction counts (100% identical across filter_mode!)
            uint32_t out_mask = 0u;
            uint32_t assoc = 1u, comm = 1u, idem = 1u, selfdist = 1u, distrib = 1u, exch = 1u, contrap = 1u;
            uint32_t latin = 1u, has_unit = 0u;
            uint32_t assoc_ok = 0u, comm_ok = 0u, contrap_ok = 0u, exch_ok = 0u;
            uint32_t full_n = (1u << n) - 1u;
            #pragma clang loop unroll(disable)
            for (uint32_t a = 0u; a < n; a++) {
                uint32_t row_m = 0u, col_m = 0u;
                uint32_t is_e = 1u;
                uint32_t ua = (utab >> (a << 1)) & 3u;
                if (get2(tab1, a * n + a) != a) idem = 0u;
                for (uint32_t b = 0u; b < n; b++) {
                    uint32_t ab = get2(tab1, a * n + b);
                    uint32_t ba = get2(tab1, b * n + a);
                    uint32_t ub = (utab >> (b << 1)) & 3u;
                    out_mask |= (1u << ab);
                    row_m |= (1u << ab);
                    col_m |= (1u << ba);
                    if (ab == ba) comm_ok++; else comm = 0u;
                    if (ab != b || ba != b) is_e = 0u;
                    if (ab == get2(tab1, ub * n + ua)) contrap_ok++; else contrap = 0u;
                    for (uint32_t c = 0u; c < n; c++) {
                        uint32_t bc = get2(tab1, b * n + c);
                        if (get2(tab1, ab * n + c) == get2(tab1, a * n + bc)) assoc_ok++; else assoc = 0u;
                        uint32_t ac = get2(tab1, a * n + c);
                        if (get2(tab1, a * n + bc) != get2(tab1, ab * n + ac)) selfdist = 0u;
                        if (get2(tab1, a * n + bc) == get2(tab1, b * n + ac)) exch_ok++; else exch = 0u;
                        uint32_t t2_ab = get2(tab2, a * n + b);
                        uint32_t t2_ac = get2(tab2, a * n + c);
                        if (get2(tab2, a * n + bc) != get2(tab1, t2_ab * n + t2_ac)) distrib = 0u;
                    }
                }
                if (row_m != full_n || col_m != full_n) latin = 0u;
                if (is_e) has_unit = 1u;
            }
            // Generic residuated/order implication & unary permutation check
            uint32_t impl_res = 1u, u_bij = 0u, u_invol = 1u, u_nonid = 0u;
            uint32_t top = n - 1u;
            for (uint32_t a = 0u; a < n; a++) {
                uint32_t ua = (utab >> (a << 1)) & 3u;
                u_bij |= (1u << ua);
                if (((utab >> (ua << 1)) & 3u) != a) u_invol = 0u;
                if (ua != a) u_nonid = 1u;
                if (get2(tab1, a * n + a) != top) impl_res = 0u;
                if (get2(tab1, top * n + a) != a) impl_res = 0u;
                for (uint32_t b = 0u; b < n; b++) {
                    if (a != b && get2(tab1, a * n + b) == top && get2(tab1, b * n + a) == top) {
                        impl_res = 0u;
                    }
                }
            }
            uint32_t u_is_perm = (u_bij == full_n) ? 1u : 0u;
            uint32_t out_pop = (uint32_t)__builtin_popcount(out_mask);
            uint32_t nonconst = (out_pop >= 2u) ? 1u : 0u;
            if (nonconst) { inv_lo |= (1u << 0); flags |= FL_MODEL_GE2 | FL_GPSYNC_T1; }
            if (assoc) inv_lo |= (1u << 1);
            if (comm) inv_lo |= (1u << 2);
            if (idem) inv_lo |= (1u << 3);
            if (has_unit) inv_lo |= (1u << 4);
            if (latin) inv_lo |= (1u << 5);
            if (selfdist) inv_lo |= (1u << 6);
            if (impl_res) inv_lo |= (1u << 7);
            if (out_pop == n) inv_lo |= (1u << 8);
            if (u_is_perm && u_nonid) inv_lo |= (1u << 9);
            if (exch) inv_lo |= (1u << 10);
            if (distrib) inv_lo |= (1u << 11);
            if (contrap && u_nonid) inv_lo |= (1u << 13);
            if (u_invol && u_nonid && u_is_perm) inv_lo |= (1u << 14);

            uint32_t bin_laws = assoc + comm + idem + has_unit + latin + selfdist + exch + distrib
                              + (contrap & u_nonid) + impl_res;
            uint32_t gate_ok = (nonconst && (bin_laws >= 3u || (bin_laws >= 2u && u_is_perm && u_nonid && out_pop == n))) ? 1u : 0u;
            if (gate_ok) flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN;

            // Purely generic equation-satisfaction fitness (ZERO holdout bonuses!)
            uint32_t best_trip = (assoc_ok > exch_ok) ? assoc_ok : exch_ok;
            uint32_t best_pair = (comm_ok > contrap_ok) ? comm_ok : contrap_ok;
            soft_fitness_q10 = (best_trip << 4) + (best_pair << 4) + (bin_laws << 7)
                             + ((u_is_perm & u_nonid) ? 96u : 0u) + (out_pop << 5);
            param_shape = sorts | (ops << 8) | (n << 16) | (stratum << 24) | (stratum << 28);
            p0 = (uint64_t)(n | (ops << 8) | (sorts << 16) | (stratum << 24) | (stratum << 28)) | ((uint64_t)inv_lo << 32);
            p1 = tab1;
            p2 = tab2;
            p3 = (uint64_t)utab;
            trace_acc0 = sm64_mix(tab1 ^ (tab2 << 1) ^ ((uint64_t)utab << 33));
            trace_acc1 = sm64_mix(((uint64_t)inv_lo << 32) ^ (uint64_t)out_mask ^ (uint64_t)n);
            uint32_t sym_bin = (comm << 3) | (assoc << 2) | (impl_res << 1) | (latin | selfdist);
            uint32_t orb_cls = gate_ok ? (1u + (bin_laws & 7u)) : 0u;
            uint32_t quot_id = gate_ok ? (1u + (bin_laws & 15u)) : 0u;
            dyn_desc = sym_bin | (orb_cls << 8) | (quot_id << 16) | (gate_ok << 24);
            raw_comp_q10 = (n * 512u) + (ops * 256u);
            eff_depth_q10 = gate_ok ? (1024u + (n * 128u)) : (3072u + (n * 256u));
            lag_qmin = (n << 16);
        }
    }
    // -----------------------------------------------------------------------
    // FAMILY 1: TRACE(k_in <= 8, k_out <= 4, Q <= 64) LSB + MSB Transducers
    // -----------------------------------------------------------------------
    else if (family_id == 1u) {
        if (stratum == 0u) {
            // S0: General 3-in -> 2-out combinational table (16 bits = 65,536 total tables)
            uint32_t k_in = 3u, k_out = 2u, Q = 1u;
            uint32_t tbl16 = (uint32_t)(r1 & 0xFFFFu);
            if (op_mode == 1u) {
                tbl16 = (uint32_t)set2(par1_p1 & 0xFFFFULL, (uint32_t)(r0 & 7u), (uint32_t)((r0 >> 8) & 3u));
            } else if (op_mode == 2u) {
                uint32_t i1 = (uint32_t)(r0 & 7u), i2 = (uint32_t)((r0 >> 8) & 7u);
                uint32_t v1 = get2(par1_p1, i1), v2 = get2(par1_p1, i2);
                tbl16 = (uint32_t)set2(set2(par1_p1 & 0xFFFFULL, i1, v2), i2, v1);
            } else if (op_mode == 3u && has_par2) {
                uint64_t t = 0ULL;
                for (uint32_t x = 0u; x < 8u; x++) {
                    t = set2(t, x, ((r0 >> x) & 1ULL) ? get2(par1_p1, x) : get2(par2_p1, x));
                }
                tbl16 = (uint32_t)t;
            } else if (op_mode == 4u) {
                // Generic CEGAR repair: align first input-permutation asymmetry or fill missing output
                uint64_t t = par1_p1 & 0xFFFFULL;
                bool fixed = false;
                for (uint32_t x = 0u; x < 8u && !fixed; x++) {
                    uint32_t y = get2(t, x);
                    uint32_t xrot = ((x << 1) & 6u) | ((x >> 2) & 1u);
                    uint32_t xswp = (x & 4u) | ((x & 1u) << 1) | ((x >> 1) & 1u);
                    if (y != get2(t, xrot)) { t = set2(t, xrot, y); fixed = true; }
                    else if (y != get2(t, xswp)) { t = set2(t, xswp, y); fixed = true; }
                }
                if (!fixed) {
                    uint32_t seen = 0u;
                    for (uint32_t x = 0u; x < 8u; x++) seen |= (1u << get2(t, x));
                    if (seen != 0xFu) {
                        uint32_t miss = (uint32_t)__builtin_ctz((~seen) & 0xFu);
                        uint32_t pick = (uint32_t)(r0 & 7u);
                        t = set2(t, pick, miss);
                    } else {
                        uint32_t i1 = (uint32_t)(r0 & 7u), i2 = (uint32_t)((r0 >> 8) & 7u);
                        uint32_t v1 = get2(t, i1), v2 = get2(t, i2);
                        t = set2(set2(t, i1, v2), i2, v1);
                    }
                }
                tbl16 = (uint32_t)t;
            }
            if (filter_mode == 2u) {
                tbl16 = (tbl16 ^ (uint32_t)(r2 & 0xFFFFu)) & 0xFFFFu;
            }

            // Unbiased evaluator: full S_3 input-permutation symmetry + 4-output surjectivity + monotonicity
            uint32_t sym_cnt = 0u, mono_cnt = 0u, out_seen = 0u;
            for (uint32_t x = 0u; x < 8u; x++) {
                uint32_t y = (tbl16 >> (x << 1)) & 3u;
                out_seen |= (1u << y);
                uint32_t xrot = ((x << 1) & 6u) | ((x >> 2) & 1u);
                uint32_t xswp = (x & 4u) | ((x & 1u) << 1) | ((x >> 1) & 1u);
                if (y == ((tbl16 >> (xrot << 1)) & 3u)) sym_cnt++;
                if (y == ((tbl16 >> (xswp << 1)) & 3u)) sym_cnt++;
                for (uint32_t b = 0u; b < 3u; b++) {
                    if (((x >> b) & 1u) == 0u) {
                        uint32_t y_hi = (tbl16 >> ((x | (1u << b)) << 1)) & 3u;
                        if (y_hi >= y) mono_cnt++;
                    }
                }
                trace_acc0 = sm64_mix(trace_acc0 ^ ((uint64_t)(y + 1u) << (x * 6u)));
            }
            uint32_t sym_in = (sym_cnt == 16u) ? 1u : 0u;
            uint32_t surj_cnt = (uint32_t)__builtin_popcount(out_seen);
            uint32_t surj4 = (surj_cnt == 4u) ? 1u : 0u;
            uint32_t mono_all = (mono_cnt == 12u) ? 1u : 0u;
            uint32_t nonconst = (surj_cnt >= 2u) ? 1u : 0u;
            uint32_t gate_ok = (sym_in && surj4) ? 1u : 0u;

            if (nonconst) { inv_lo |= (1u << 0); flags |= FL_MODEL_GE2 | FL_GPSYNC_T1; }
            if (sym_in) inv_lo |= (1u << 2);
            if (surj4) inv_lo |= (1u << 1);
            if (mono_all) inv_lo |= (1u << 3);
            if (gate_ok) flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN;

            soft_fitness_q10 = (sym_cnt << 5) + (surj_cnt << 7) + (mono_cnt << 4);
            param_shape = k_in | (k_out << 8) | (Q << 16) | (0u << 24) | (0u << 28);
            p0 = (uint64_t)param_shape | ((uint64_t)inv_lo << 32);
            p1 = (uint64_t)tbl16;
            dyn_desc = ((sym_in << 2) | (surj4 << 1) | mono_all)
                     | ((gate_ok ? (2u + mono_all) : 1u) << 8)
                     | ((gate_ok ? (2u + mono_all) : 0u) << 16)
                     | (gate_ok << 24);
            raw_comp_q10 = 1280u;
            eff_depth_q10 = gate_ok ? (1024u + ((12u - mono_cnt) << 5)) : 2560u;
            lag_qmin = (1u << 16);
        } else if (stratum == 1u) {
            // S1: General 1-in -> 1-out LSB/MSB sequential transducer (Q in {2..8}, 100% uniform raw tables!)
            uint32_t k_in = 1u, k_out = 1u;
            uint32_t dir_flag = (uint32_t)(r0 & 1u);
            uint32_t Q = 2u + rem7_u16((uint32_t)(r0 >> 1));
            uint64_t t_b0 = 0ULL, t_b1 = 0ULL;
            uint32_t o_b0 = 0u, o_b1 = 0u;

            if (op_mode == 0u) {
                for (uint32_t q = 0u; q < Q; q++) {
                    uint32_t qn0 = mod_small((uint32_t)((r1 >> (q << 2)) & 15ULL), Q);
                    uint32_t qn1 = mod_small((uint32_t)((r2 >> (q << 2)) & 15ULL), Q);
                    t_b0 |= ((uint64_t)qn0 << (q << 2));
                    t_b1 |= ((uint64_t)qn1 << (q << 2));
                }
                uint32_t qmask = (1u << Q) - 1u;
                o_b0 = (uint32_t)(r3 & (uint64_t)qmask);
                o_b1 = (uint32_t)((r3 >> 16) & (uint64_t)qmask);
            } else {
                Q = (par1_ps >> 16) & 0xFFu;
                if (Q < 2u || Q > 8u) Q = 5u;
                dir_flag = (par1_ps >> 24) & 1u;
                uint32_t qmask = (1u << Q) - 1u;
                t_b0 = par1_p1;
                t_b1 = par1_p2;
                o_b0 = (uint32_t)(par1_p3 & (uint64_t)qmask);
                o_b1 = (uint32_t)((par1_p3 >> 16) & (uint64_t)qmask);
                if (op_mode == 1u) {
                    uint32_t q = mod_small((uint32_t)((r0 >> 4) & 31u), Q);
                    uint32_t w = (uint32_t)((r0 >> 10) & 3u);
                    uint32_t nv = mod_small((uint32_t)((r0 >> 14) & 31u), Q);
                    if (w == 0u) t_b0 = set4(t_b0, q, nv);
                    else if (w == 1u) t_b1 = set4(t_b1, q, nv);
                    else if (w == 2u) o_b0 ^= (1u << q);
                    else o_b1 ^= (1u << q);
                } else if (op_mode == 2u) {
                    uint32_t q1 = mod_small((uint32_t)((r0 >> 4) & 31u), Q);
                    uint32_t q2 = mod_small((uint32_t)((r0 >> 10) & 31u), Q);
                    uint32_t nv = mod_small((uint32_t)((r0 >> 16) & 31u), Q);
                    if (r0 & 1u) t_b0 = set4(t_b0, q1, nv); else t_b1 = set4(t_b1, q1, nv);
                    if (r0 & 2u) o_b0 ^= (1u << q2); else o_b1 ^= (1u << q2);
                } else if (op_mode == 3u && has_par2 && (((par2_ps >> 16) & 0xFFu) == Q)) {
                    t_b0 = (r0 & 1u) ? par1_p1 : par2_p1;
                    t_b1 = (r0 & 2u) ? par1_p2 : par2_p2;
                    o_b0 = (uint32_t)(((r0 & 4u) ? par1_p3 : par2_p3) & (uint64_t)qmask);
                    o_b1 = (uint32_t)((((r0 & 8u) ? par1_p3 : par2_p3) >> 16) & (uint64_t)qmask);
                } else {
                    // CEGAR: coupled repair (ensure q=0 outputs 0 on b=0 for T(0)=0, or mutate active state)
                    if ((o_b0 & 1u) != 0u) {
                        o_b0 &= ~1u;
                    } else if (get4(t_b0, 0u) != 0u) {
                        t_b0 = set4(t_b0, 0u, 0u);
                    } else {
                        uint32_t q = mod_small((uint32_t)((r0 >> 4) & 31u), Q);
                        uint32_t nv = mod_small((uint32_t)((r0 >> 12) & 31u), Q);
                        if (r0 & 1u) { t_b0 = set4(t_b0, q, nv); o_b0 ^= (1u << q); }
                        else { t_b1 = set4(t_b1, q, nv); o_b1 ^= (1u << q); }
                    }
                }
            }

            if (filter_mode == 2u) {
                uint64_t s0 = 0ULL, s1 = 0ULL;
                for (uint32_t q = 0u; q < Q; q++) {
                    s0 |= ((uint64_t)mod_small(get4(t_b0, q) ^ (uint32_t)((r2 >> (q << 2)) & 15u), Q) << (q << 2));
                    s1 |= ((uint64_t)mod_small(get4(t_b1, q) ^ (uint32_t)((r3 >> (q << 2)) & 15u), Q) << (q << 2));
                }
                uint32_t qmask = (1u << Q) - 1u;
                t_b0 = s0; t_b1 = s1;
                o_b0 = (o_b0 ^ (uint32_t)r4) & qmask;
                o_b1 = (o_b1 ^ (uint32_t)(r4 >> 16)) & qmask;
            }

            // Generic additive homomorphism test: T(0)==0 && T(a+b)==(T(a)+T(b)) mod 2^12 across 10 pairs!
            uint32_t vis_all = 0u;
            uint32_t y0 = eval_transducer_12(Q, dir_flag, t_b0, t_b1, o_b0, o_b1, 0u, vis_all);
            uint32_t y1 = eval_transducer_12(Q, dir_flag, t_b0, t_b1, o_b0, o_b1, 1u, vis_all);
            uint32_t hom_bits = 0u;
            uint32_t exact_pairs = 0u;
            // 10 deterministic test pairs (a_k, b_k) packed into two u64 constants
            // (1,1),(1,2),(3,5),(7,11),(13,29),(41,67),(99,157),(211,331),(17,255),(85,170)
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < 10u; k++) {
                uint32_t ak = (k==0u)?1u:(k==1u)?1u:(k==2u)?3u:(k==3u)?7u:(k==4u)?13u:
                              (k==5u)?41u:(k==6u)?99u:(k==7u)?211u:(k==8u)?17u:85u;
                uint32_t bk = (k==0u)?1u:(k==1u)?2u:(k==2u)?5u:(k==3u)?11u:(k==4u)?29u:
                              (k==5u)?67u:(k==6u)?157u:(k==7u)?331u:(k==8u)?255u:170u;
                uint32_t ya  = eval_transducer_12(Q, dir_flag, t_b0, t_b1, o_b0, o_b1, ak, vis_all);
                uint32_t yb  = eval_transducer_12(Q, dir_flag, t_b0, t_b1, o_b0, o_b1, bk, vis_all);
                uint32_t yab = eval_transducer_12(Q, dir_flag, t_b0, t_b1, o_b0, o_b1, ak + bk, vis_all);
                uint32_t diff = (yab ^ ((ya + yb) & 0xFFFu)) & 0xFFFu;
                hom_bits += (12u - (uint32_t)__builtin_popcount(diff));
                if (diff == 0u) exact_pairs++;
                trace_acc0 = sm64_mix(trace_acc0 ^ ((uint64_t)yab << (k * 4u)));
            }
            uint32_t q_reach = (uint32_t)__builtin_popcount(vis_all);
            uint32_t nontriv = (y1 > 2u && ((y1 & (y1 - 1u)) != 0u)) ? 1u : 0u;
            uint32_t exact_add = (y0 == 0u && exact_pairs == 10u && q_reach >= 2u && nontriv) ? 1u : 0u;
            uint32_t nonconst = (q_reach >= 2u && (y1 != y0)) ? 1u : 0u;

            if (nonconst) { inv_lo |= (1u << 0); flags |= FL_MODEL_GE2 | FL_GPSYNC_T1; }
            if (exact_add) { inv_lo |= (1u << 1) | (1u << 3); flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN | FL_REVERSIBLE; }

            uint32_t raw_fit = (y0 == 0u ? 128u : 0u) + (hom_bits << 3) + (q_reach << 5);
            soft_fitness_q10 = nontriv ? raw_fit : (raw_fit >> 1);
            param_shape = k_in | (k_out << 8) | (Q << 16) | (dir_flag << 24) | (1u << 28);
            p0 = (uint64_t)param_shape | ((uint64_t)inv_lo << 32);
            p1 = t_b0;
            p2 = t_b1;
            p3 = (uint64_t)o_b0 | ((uint64_t)o_b1 << 16) | ((uint64_t)(y1 & 0xFFFFu) << 32) | ((uint64_t)q_reach << 48);
            trace_acc1 = sm64_mix(t_b0 ^ t_b1 ^ p3);
            uint32_t sym_bin = (exact_add << 2) | (dir_flag << 1) | (q_reach >= 3u ? 1u : 0u);
            dyn_desc = sym_bin | ((y1 & 15u) << 8) | ((exact_add ? q_reach : 0u) << 16) | (exact_add << 24);
            raw_comp_q10 = 1024u + (Q * 128u);
            eff_depth_q10 = exact_add ? (1024u + (q_reach * 64u)) : (3072u + (Q * 128u));
            lag_qmin = (q_reach << 16);
        } else if (stratum == 2u) {
            // S2: General 3-symbol dual-output (t(a,b), w(a,b)) over {0,1,2} (representing {-1,0,+1})
            // Stored uniformly as two 9-entry 2-bit tables: p1 = t_tbl[0..8], p2 = w_tbl[0..8]
            uint32_t k_in = 4u, k_out = 2u, Q = 3u;
            uint64_t t_tbl = 0ULL, w_tbl = 0ULL;
            if (op_mode == 0u) {
                for (uint32_t idx = 0u; idx < 9u; idx++) {
                    uint32_t tv = rem3_u32((uint32_t)((r1 >> (idx * 3u)) & 7u));
                    uint32_t wv = rem3_u32((uint32_t)((r2 >> (idx * 3u)) & 7u));
                    t_tbl |= ((uint64_t)tv << (idx << 1));
                    w_tbl |= ((uint64_t)wv << (idx << 1));
                }
            } else if (op_mode == 1u) {
                t_tbl = par1_p1 & 0x3FFFFULL;
                w_tbl = par1_p2 & 0x3FFFFULL;
                uint32_t idx = rem9_u16((uint32_t)r0);
                uint32_t val = rem3_u32((uint32_t)((r0 >> 8) & 15u));
                if (r0 & 0x1000u) t_tbl = set2(t_tbl, idx, val);
                else w_tbl = set2(w_tbl, idx, val);
            } else if (op_mode == 2u) {
                t_tbl = par1_p1 & 0x3FFFFULL;
                w_tbl = par1_p2 & 0x3FFFFULL;
                uint32_t idx = rem9_u16((uint32_t)r0);
                t_tbl = set2(t_tbl, idx, rem3_u32((uint32_t)((r0 >> 8) & 15u)));
                w_tbl = set2(w_tbl, idx, rem3_u32((uint32_t)((r0 >> 12) & 15u)));
            } else if (op_mode == 3u && has_par2) {
                t_tbl = 0ULL; w_tbl = 0ULL;
                for (uint32_t idx = 0u; idx < 9u; idx++) {
                    uint32_t pick = (uint32_t)((r0 >> idx) & 1ULL);
                    t_tbl = set2(t_tbl, idx, get2(pick ? par1_p1 : par2_p1, idx));
                    w_tbl = set2(w_tbl, idx, get2(pick ? par1_p2 : par2_p2, idx));
                }
            } else {
                // CEGAR: repair first cell (a,b) violating radix-2 conservation 2*t + w == a + b
                t_tbl = par1_p1 & 0x3FFFFULL;
                w_tbl = par1_p2 & 0x3FFFFULL;
                bool fixed = false;
                for (uint32_t a = 0u; a < 3u && !fixed; a++) {
                    for (uint32_t b = 0u; b < 3u && !fixed; b++) {
                        uint32_t idx = a * 3u + b;
                        int32_t s = ((int32_t)a - 1) + ((int32_t)b - 1);
                        int32_t tv = (int32_t)get2(t_tbl, idx) - 1;
                        int32_t wv = (int32_t)get2(w_tbl, idx) - 1;
                        if (2 * tv + wv != s) {
                            // Try random t in {-1, 0, +1} that keeps w = s - 2*t in {-1, 0, +1}
                            int32_t cand_t = (int32_t)rem3_u32((uint32_t)(r0 & 15u)) - 1;
                            int32_t cand_w = s - 2 * cand_t;
                            if (cand_w < -1 || cand_w > 1) {
                                cand_t = (s >= 1) ? 1 : ((s <= -1) ? -1 : 0);
                                cand_w = s - 2 * cand_t;
                            }
                            t_tbl = set2(t_tbl, idx, (uint32_t)(cand_t + 1));
                            w_tbl = set2(w_tbl, idx, (uint32_t)(cand_w + 1));
                            fixed = true;
                        }
                    }
                }
                if (!fixed) {
                    uint32_t idx = rem9_u16((uint32_t)(r0 >> 8));
                    t_tbl = set2(t_tbl, idx, rem3_u32((uint32_t)((r0 >> 16) & 15u)));
                }
            }

            if (filter_mode == 2u) {
                uint64_t st = 0ULL, sw = 0ULL;
                for (uint32_t idx = 0u; idx < 9u; idx++) {
                    st = set2(st, idx, rem3_u32(get2(t_tbl, idx) + (uint32_t)((r3 >> (idx * 3u)) & 7u)));
                    sw = set2(sw, idx, rem3_u32(get2(w_tbl, idx) + (uint32_t)((r4 >> (idx * 3u)) & 7u)));
                }
                t_tbl = st; w_tbl = sw;
            }
            for (uint32_t idx = 0u; idx < 9u; idx++) {
                if (get2(t_tbl, idx) >= 3u) t_tbl = set2(t_tbl, idx, 0u);
                if (get2(w_tbl, idx) >= 3u) w_tbl = set2(w_tbl, idx, 0u);
            }

            // Unbiased evaluator: radix-2 conservation + extreme absorption + non-triviality
            uint32_t cons_ok = 0u, sym_ok = 0u, ext_ok = 0u;
            uint32_t t_mask = 0u, w_mask = 0u;
            for (uint32_t a = 0u; a < 3u; a++) {
                for (uint32_t b = 0u; b < 3u; b++) {
                    uint32_t idx = a * 3u + b;
                    uint32_t et = get2(t_tbl, idx);
                    uint32_t ew = get2(w_tbl, idx);
                    t_mask |= (1u << et);
                    w_mask |= (1u << ew);
                    int32_t s = ((int32_t)a - 1) + ((int32_t)b - 1);
                    int32_t tv = (int32_t)et - 1;
                    int32_t wv = (int32_t)ew - 1;
                    if (2 * tv + wv == s) cons_ok++;
                    if (et == get2(t_tbl, b * 3u + a) && ew == get2(w_tbl, b * 3u + a)) sym_ok++;
                    if ((s == 2 && tv == 1 && wv == 0) || (s == -2 && tv == -1 && wv == 0)) ext_ok++;
                    trace_acc0 = sm64_mix(trace_acc0 ^ ((uint64_t)(et | (ew << 2)) << (idx * 4u)));
                }
            }
            uint32_t t_pop = (uint32_t)__builtin_popcount(t_mask);
            uint32_t w_pop = (uint32_t)__builtin_popcount(w_mask);
            uint32_t nonconst = (t_pop >= 2u || w_pop >= 2u) ? 1u : 0u;
            uint32_t gate_ok = (cons_ok == 9u && ext_ok == 2u && ((t_mask & 5u) == 5u) && w_pop >= 2u) ? 1u : 0u;

            if (nonconst) { inv_lo |= (1u << 0); flags |= FL_MODEL_GE2 | FL_GPSYNC_T1; }
            if (cons_ok == 9u) inv_lo |= (1u << 1);
            if (gate_ok) { inv_lo |= (1u << 2) | (1u << 4); flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN | FL_CONFLUENT; }

            soft_fitness_q10 = (cons_ok * 80u) + (sym_ok << 4) + (ext_ok << 6) + ((t_pop + w_pop) << 5);
            param_shape = k_in | (k_out << 8) | (Q << 16) | (0u << 24) | (2u << 28);
            p0 = (uint64_t)param_shape | ((uint64_t)inv_lo << 32);
            p1 = t_tbl;
            p2 = w_tbl;
            p3 = (uint64_t)cons_ok | ((uint64_t)ext_ok << 8) | ((uint64_t)sym_ok << 16);
            trace_acc1 = sm64_mix(t_tbl ^ (w_tbl << 20));
            dyn_desc = ((gate_ok << 2) | ((cons_ok == 9u ? 1u : 0u) << 1) | nonconst)
                     | ((gate_ok ? 3u : 1u) << 8)
                     | ((gate_ok ? 3u : 0u) << 16)
                     | (gate_ok << 24);
            raw_comp_q10 = 1536u;
            eff_depth_q10 = gate_ok ? 1024u : 3072u;
            lag_qmin = 1u | (3u << 16);
        } else {
            // S3: General 3->3 combinational map (Q=1, 24 bits)
            uint32_t k_in = 3u, k_out = 3u, Q = 1u;
            uint64_t perm = r1 & 0xFFFFFFULL;
            if (op_mode == 1u) {
                perm = set3(par1_p1 & 0xFFFFFFULL, (uint32_t)(r0 & 7u), (uint32_t)((r0 >> 8) & 7u));
            } else if (op_mode == 2u) {
                perm = swap3(par1_p1 & 0xFFFFFFULL, (uint32_t)(r0 & 7u), (uint32_t)((r0 >> 8) & 7u));
            } else if (op_mode == 3u && has_par2) {
                perm = 0ULL;
                for (uint32_t x = 0u; x < 8u; x++) {
                    perm = set3(perm, x, ((r0 >> x) & 1ULL) ? get3(par1_p1, x) : get3(par2_p1, x));
                }
            } else if (op_mode == 4u) {
                perm = par1_p1 & 0xFFFFFFULL;
                uint32_t seen = 0u, dup_x = 8u;
                for (uint32_t x = 0u; x < 8u; x++) {
                    uint32_t y = get3(perm, x);
                    if (seen & (1u << y)) { if (dup_x == 8u) dup_x = x; }
                    seen |= (1u << y);
                }
                if (dup_x < 8u && seen != 0xFFu) {
                    perm = set3(perm, dup_x, (uint32_t)__builtin_ctz((~seen) & 0xFFu));
                } else {
                    perm = swap3(perm, (uint32_t)(r0 & 7u), (uint32_t)((r0 >> 8) & 7u));
                }
            }
            if (filter_mode == 2u) perm = (perm ^ r2) & 0xFFFFFFULL;

            uint32_t used = 0u, cons_cnt = 0u, invol_cnt = 0u, nonid = 0u;
            for (uint32_t x = 0u; x < 8u; x++) {
                uint32_t y = get3(perm, x);
                used |= (1u << y);
                if (__builtin_popcount(x) == __builtin_popcount(y)) cons_cnt++;
                if (get3(perm, y) == x) invol_cnt++;
                if (y != x) nonid = 1u;
                trace_acc0 = sm64_mix(trace_acc0 ^ ((uint64_t)(y + 1u) << (x * 6u)));
            }
            uint32_t bij = (used == 0xFFu) ? 1u : 0u;
            uint32_t cons = (cons_cnt == 8u) ? 1u : 0u;
            uint32_t invol = (invol_cnt == 8u) ? 1u : 0u;
            uint32_t gate_ok = (bij && nonid && (cons || invol)) ? 1u : 0u;
            if ((uint32_t)__builtin_popcount(used) >= 2u) { inv_lo |= 1u; flags |= FL_MODEL_GE2 | FL_GPSYNC_T1; }
            if (gate_ok) { inv_lo |= (1u << 13); flags |= FL_REVERSIBLE | FL_GPSYNC_T2 | FL_GATE_T_DYN; }

            soft_fitness_q10 = ((uint32_t)__builtin_popcount(used) << 6) + (cons_cnt << 5) + (invol_cnt << 5);
            param_shape = k_in | (k_out << 8) | (Q << 16) | (0u << 24) | (3u << 28);
            p0 = (uint64_t)param_shape | ((uint64_t)inv_lo << 32);
            p1 = perm;
            dyn_desc = ((bij << 2) | (cons << 1) | invol) | ((bij ? 2u : 1u) << 8) | ((gate_ok ? 2u : 0u) << 16) | (gate_ok << 24);
            raw_comp_q10 = 1536u;
            eff_depth_q10 = gate_ok ? 1280u : 2816u;
            lag_qmin = (1u << 16);
        }
    }
    // -----------------------------------------------------------------------
    // FAMILY 2: CA_LOCAL (64-cell 1D CA: S0=ECA8, S1=2-Step 16b CA, S2=Margolus 64b, S3=3-Cell 24b)
    // -----------------------------------------------------------------------
    else if (family_id == 2u) {
        uint32_t rule_type = stratum;
        uint64_t rule_word = 0ULL;
        uint32_t is_rev = 0u, is_cons = 0u, non_triv = 0u, gate_ok = 0u;

        if (rule_type == 0u) {
            // S0: Elementary 1D CA (8-bit rule) — Gate_T: non-trivial mass-conserving non-shift
            uint32_t eca = (uint32_t)(r0 & 0xFFu);
            if (op_mode == 1u || op_mode == 4u) eca = ((uint32_t)(par1_p1 & 0xFFULL)) ^ (1u << (r0 & 7u));
            else if (op_mode == 2u) eca = ((uint32_t)(par1_p1 & 0xFFULL)) ^ (1u << (r0 & 7u)) ^ (1u << ((r0 >> 8) & 7u));
            else if (op_mode == 3u && has_par2) eca = (uint32_t)(((par1_p1 & 0x0FULL) | (par2_p1 & 0xF0ULL)) & 0xFFULL);
            if (filter_mode == 2u) eca = (eca ^ (uint32_t)(r2 & 0xFFu)) & 0xFFu;
            rule_word = (uint64_t)eca;

            uint32_t cons_steps = 0u;
            uint64_t st_end = 0ULL;
            uint32_t triv_shift = (eca == 0u || eca == 255u || eca == 0xAAu || eca == 0xCCu || eca == 0xF0u
                                || eca == 0x55u || eca == 0x33u || eca == 0x0Fu) ? 1u : 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t t = 0u; t < 2u; t++) {
                uint64_t st0 = (t == 0u) ? 0x0000000100010001ULL : 0x13579BDF2468ACE0ULL;
                uint64_t st = st0;
                uint32_t pc0 = (uint32_t)__builtin_popcountll(st0);
                #pragma clang loop unroll(disable)
                for (uint32_t step = 0u; step < 16u; step++) {
                    st = eval_eca8_ring(eca, st);
                    if ((uint32_t)__builtin_popcountll(st) == pc0) cons_steps++;
                    trace_acc0 = sm64_mix(trace_acc0 ^ st);
                }
                if (st != st0 && st != 0ULL && st != ~0ULL) non_triv = 1u;
                st_end = st;
            }
            is_cons = (cons_steps == 32u) ? 1u : 0u;
            gate_ok = (non_triv && is_cons && !triv_shift) ? 1u : 0u;
            soft_fitness_q10 = (cons_steps << 4) + (non_triv ? 128u : 0u) + (triv_shift ? 0u : 128u);
            p2 = (uint64_t)cons_steps;
            p3 = st_end;
        } else if (rule_type == 1u) {
            // S1: General 16-bit 2-time-step 1D CA rule R(L, C, R, Prev) -> {0, 1}
            // ZERO hardcoding of `f ^ prev`! Reversibility emerges naturally when R(L,C,R,0) != R(L,C,R,1)!
            uint32_t r16 = (uint32_t)(r0 & 0xFFFFu);
            if (op_mode == 1u) {
                r16 = ((uint32_t)(par1_p1 & 0xFFFFULL)) ^ (1u << (r0 & 15u));
            } else if (op_mode == 2u) {
                r16 = ((uint32_t)(par1_p1 & 0xFFFFULL)) ^ (1u << (r0 & 15u)) ^ (1u << ((r0 >> 8) & 15u));
            } else if (op_mode == 3u && has_par2) {
                r16 = (uint32_t)(((par1_p1 & 0x00FFULL) | (par2_p1 & 0xFF00ULL)) & 0xFFFFULL);
            } else if (op_mode == 4u) {
                // Generic CEGAR repair: flip first bit breaking local Prev-injectivity R(L,C,R,0) != R(L,C,R,1)
                r16 = (uint32_t)(par1_p1 & 0xFFFFULL);
                bool fixed = false;
                for (uint32_t k = 0u; k < 8u && !fixed; k++) {
                    if (((r16 >> k) & 1u) == ((r16 >> (k + 8u)) & 1u)) {
                        r16 ^= (1u << (k + 8u));
                        fixed = true;
                    }
                }
                if (!fixed) r16 ^= (1u << (r0 & 7u));
            }
            if (filter_mode == 2u) r16 = (r16 ^ (uint32_t)(r2 & 0xFFFFu)) & 0xFFFFu;
            rule_word = (uint64_t)r16;

            uint32_t lo8 = r16 & 0xFFu;
            uint32_t hi8 = (r16 >> 8) & 0xFFu;
            uint32_t inj_cnt = (uint32_t)__builtin_popcount((lo8 ^ hi8) & 0xFFu);
            uint32_t triv_lo = (lo8 == 0u || lo8 == 255u || lo8 == 0xAAu || lo8 == 0xCCu || lo8 == 0xF0u
                             || lo8 == 0x55u || lo8 == 0x33u || lo8 == 0x0Fu) ? 1u : 0u;

            // Forward 16-step rollout using exact 16-bit rule R(L,C,R,Prev) = (f0 & ~prev) | (f1 & prev)
            uint64_t st0 = 0x0000000100010001ULL;
            uint64_t prev0 = 0x8000000000000010ULL;
            uint64_t st = st0, prev = prev0;
            #pragma clang loop unroll(disable)
            for (uint32_t step = 0u; step < 16u; step++) {
                uint64_t f0 = eval_eca8_ring(lo8, st);
                uint64_t f1 = eval_eca8_ring(hi8, st);
                uint64_t nxt = (f0 & (~prev)) | (f1 & prev);
                prev = st;
                st = nxt;
                trace_acc0 = sm64_mix(trace_acc0 ^ st);
            }
            if (st != st0 && st != 0ULL && st != ~0ULL) non_triv = 1u;
            // Exact backward verification when locally Prev-invertible (lo8 ^ hi8 == 0xFF)
            if (inj_cnt == 8u) {
                uint64_t bs = prev, bnext = st;
                #pragma clang loop unroll(disable)
                for (uint32_t step = 0u; step < 16u; step++) {
                    uint64_t f0 = eval_eca8_ring(lo8, bs);
                    // Since hi8 == ~lo8, nxt = f0 ^ prev => prev = f0 ^ nxt!
                    uint64_t bprev = f0 ^ bnext;
                    bnext = bs;
                    bs = bprev;
                }
                if (bs == prev0 && bnext == st0) is_rev = 1u;
            }
            gate_ok = (is_rev && non_triv && !triv_lo) ? 1u : 0u;
            soft_fitness_q10 = (inj_cnt << 6) + (non_triv ? 128u : 0u) + (triv_lo ? 0u : 128u);
            p2 = prev;
            p3 = st;
        } else if (rule_type == 2u) {
            // S2: General 4-cell (16 -> 16, 64-bit) Margolus block CA (uniform random 64b word!)
            uint64_t mtab = r1;
            if (op_mode == 1u) {
                mtab = set4(par1_p1, (uint32_t)(r0 & 15u), (uint32_t)((r0 >> 8) & 15u));
            } else if (op_mode == 2u) {
                mtab = swap4(par1_p1, (uint32_t)(r0 & 15u), (uint32_t)((r0 >> 8) & 15u));
            } else if (op_mode == 3u && has_par2) {
                mtab = (par1_p1 & 0x00000000FFFFFFFFULL) | (par2_p1 & 0xFFFFFFFF00000000ULL);
            } else if (op_mode == 4u) {
                // Generic bijectivity CEGAR repair: fix first duplicate output nibble with missing nibble
                mtab = par1_p1;
                uint32_t seen = 0u, dup_x = 16u;
                for (uint32_t x = 0u; x < 16u; x++) {
                    uint32_t y = get4(mtab, x);
                    if (seen & (1u << y)) { if (dup_x == 16u) dup_x = x; }
                    seen |= (1u << y);
                }
                if (dup_x < 16u && seen != 0xFFFFu) {
                    uint32_t miss = (uint32_t)__builtin_ctz((~seen) & 0xFFFFu);
                    mtab = set4(mtab, dup_x, miss);
                } else {
                    mtab = swap4(mtab, (uint32_t)(r0 & 15u), (uint32_t)((r0 >> 8) & 15u));
                }
            }
            if (filter_mode == 2u) mtab ^= r2;
            rule_word = mtab;

            uint64_t inv_mtab = 0ULL;
            uint32_t used = 0u, cons_cnt = 0u;
            for (uint32_t x = 0u; x < 16u; x++) {
                uint32_t y = get4(mtab, x);
                used |= (1u << y);
                inv_mtab = set4(inv_mtab, y, x);
                if (__builtin_popcount(x) == __builtin_popcount(y)) cons_cnt++;
                if (y != x) non_triv = 1u;
            }
            uint32_t img_sz = (uint32_t)__builtin_popcount(used);
            is_cons = (cons_cnt == 16u) ? 1u : 0u;
            uint64_t st0 = 0x123456789ABCDEF0ULL;
            uint64_t st = st0;
            #pragma clang loop unroll(disable)
            for (uint32_t step = 0u; step < 16u; step++) {
                uint64_t cur = (step & 1u) ? ((st >> 2) | (st << 62)) : st;
                uint64_t nxt = 0ULL;
                #pragma clang loop unroll(disable)
                for (uint32_t blk = 0u; blk < 16u; blk++) {
                    uint32_t nib = (uint32_t)((cur >> (blk << 2)) & 15ULL);
                    nxt |= ((uint64_t)get4(mtab, nib) << (blk << 2));
                }
                st = (step & 1u) ? ((nxt << 2) | (nxt >> 62)) : nxt;
                trace_acc0 = sm64_mix(trace_acc0 ^ st);
            }
            uint64_t st_fwd = st;
            if (used == 0xFFFFu) {
                #pragma clang loop unroll(disable)
                for (uint32_t rstep = 16u; rstep > 0u; rstep--) {
                    uint32_t step = rstep - 1u;
                    uint64_t cur = (step & 1u) ? ((st >> 2) | (st << 62)) : st;
                    uint64_t prv = 0ULL;
                    #pragma clang loop unroll(disable)
                    for (uint32_t blk = 0u; blk < 16u; blk++) {
                        uint32_t nib = (uint32_t)((cur >> (blk << 2)) & 15ULL);
                        prv |= ((uint64_t)get4(inv_mtab, nib) << (blk << 2));
                    }
                    st = (step & 1u) ? ((prv << 2) | (prv >> 62)) : prv;
                }
                if (st == st0 && st_fwd != st0) is_rev = 1u;
            }
            gate_ok = (is_rev && non_triv) ? 1u : 0u;
            soft_fitness_q10 = (img_sz << 5) + (cons_cnt << 4) + (non_triv ? 64u : 0u);
            p2 = (used == 0xFFFFu) ? inv_mtab : 0ULL;
            p3 = st_fwd;
        } else {
            // S3: General 3-cell (8 -> 8, 24-bit) partitioned 48-cell block CA
            uint64_t btab = r1 & 0xFFFFFFULL;
            if (op_mode == 1u) btab = set3(par1_p1 & 0xFFFFFFULL, (uint32_t)(r0 & 7u), (uint32_t)((r0 >> 8) & 7u));
            else if (op_mode == 2u) btab = swap3(par1_p1 & 0xFFFFFFULL, (uint32_t)(r0 & 7u), (uint32_t)((r0 >> 8) & 7u));
            else if (op_mode == 3u && has_par2) btab = (par1_p1 & 0xFFFULL) | (par2_p1 & 0xFFF000ULL);
            else if (op_mode == 4u) {
                btab = par1_p1 & 0xFFFFFFULL;
                uint32_t seen = 0u, dup_x = 8u;
                for (uint32_t x = 0u; x < 8u; x++) {
                    uint32_t y = get3(btab, x);
                    if (seen & (1u << y)) { if (dup_x == 8u) dup_x = x; }
                    seen |= (1u << y);
                }
                if (dup_x < 8u && seen != 0xFFu) btab = set3(btab, dup_x, (uint32_t)__builtin_ctz((~seen) & 0xFFu));
                else btab = swap3(btab, (uint32_t)(r0 & 7u), (uint32_t)((r0 >> 8) & 7u));
            }
            if (filter_mode == 2u) btab = (btab ^ r2) & 0xFFFFFFULL;
            rule_word = btab;

            uint32_t used = 0u, cons_cnt = 0u;
            for (uint32_t x = 0u; x < 8u; x++) {
                uint32_t y = get3(btab, x);
                used |= (1u << y);
                if (__builtin_popcount(x) == __builtin_popcount(y)) cons_cnt++;
                if (y != x) non_triv = 1u;
                trace_acc0 = sm64_mix(trace_acc0 ^ ((uint64_t)(y + 1u) << (x * 6u)));
            }
            is_rev = (used == 0xFFu && non_triv) ? 1u : 0u;
            is_cons = (cons_cnt == 8u) ? 1u : 0u;
            gate_ok = (is_rev && non_triv) ? 1u : 0u;
            soft_fitness_q10 = ((uint32_t)__builtin_popcount(used) << 6) + (cons_cnt << 5);
            p2 = (uint64_t)used;
            p3 = trace_acc0;
        }

        if (non_triv) { inv_lo |= 1u; flags |= FL_MODEL_GE2 | FL_GPSYNC_T1; }
        if (is_rev && non_triv) { inv_lo |= (1u << 1) | (1u << 13); flags |= FL_REVERSIBLE; }
        if (is_cons && non_triv) inv_lo |= (1u << 2);
        if (gate_ok) flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN;

        param_shape = 64u | (rule_type << 8) | ((is_rev ? 2u : 1u) << 16) | (stratum << 24) | (stratum << 28);
        p0 = (uint64_t)param_shape | ((uint64_t)inv_lo << 32);
        p1 = rule_word;
        trace_acc1 = sm64_mix(rule_word ^ p3);
        uint32_t sym_bin = (is_rev << 2) | (is_cons << 1) | non_triv;
        uint32_t orb_cls = gate_ok ? (3u + is_rev + is_cons) : (non_triv ? 1u : 0u);
        uint32_t quot_id = gate_ok ? (2u + is_cons) : 0u;
        dyn_desc = sym_bin | (orb_cls << 8) | (quot_id << 16) | (gate_ok << 24);
        raw_comp_q10 = (rule_type == 2u) ? 1536u : 1280u;
        eff_depth_q10 = gate_ok ? (is_cons ? 1024u : 1280u) : 3072u;
        lag_qmin = (is_rev ? 1u : 2u) << 16;
    }
    // -----------------------------------------------------------------------
    // FAMILY 3: INET_LOCAL (Deterministic Lafont Interaction Nets <= 8 agents)
    // 100% uniform random rule table + genuine 2-strategy 8-slot active-pair reducer!
    // -----------------------------------------------------------------------
    else if (family_id == 3u) {
        uint32_t num_agents = 3u + stratum; // 3..6 agents
        uint32_t n_pairs = (num_agents * (num_agents + 1u)) >> 1;
        if (n_pairs > 16u) n_pairs = 16u;
        uint64_t rtable = 0ULL;

        if (op_mode == 0u) {
            for (uint32_t p = 0u; p < n_pairs; p++) {
                uint32_t act = rem5_u32((uint32_t)((r1 >> (p * 3u)) & 7u) ^ (uint32_t)((r2 >> (p << 1)) & 3u));
                rtable |= ((uint64_t)act << (p << 2));
            }
        } else if (op_mode == 1u) {
            uint32_t pi = mod_small((uint32_t)(r0 & 63u), n_pairs);
            uint32_t nv = rem5_u32((uint32_t)((r0 >> 8) & 15u));
            rtable = set4(par1_p1, pi, nv);
        } else if (op_mode == 2u) {
            uint32_t p_a = mod_small((uint32_t)(r0 & 63u), n_pairs);
            uint32_t p_b = mod_small((uint32_t)((r0 >> 8) & 63u), n_pairs);
            rtable = swap4(par1_p1, p_a, p_b);
        } else if (op_mode == 3u && has_par2) {
            for (uint32_t p = 0u; p < n_pairs; p++) {
                rtable = set4(rtable, p, get4(((r0 >> p) & 1ULL) ? par1_p1 : par2_p1, p));
            }
        } else {
            // CEGAR: replace first diverging diagonal (DUP/COMM/SWAP on a==a) or mutate random pair
            rtable = par1_p1;
            bool fixed = false;
            for (uint32_t a = 0u; a < num_agents && !fixed; a++) {
                uint32_t pi = inet_pair_idx(a, a, num_agents);
                if (pi < n_pairs && get4(rtable, pi) >= 3u) {
                    rtable = set4(rtable, pi, (r0 & 1u) ? 0u : 2u);
                    fixed = true;
                }
            }
            if (!fixed) {
                uint32_t pi = mod_small((uint32_t)((r0 >> 4) & 63u), n_pairs);
                rtable = set4(rtable, pi, rem5_u32((uint32_t)((r0 >> 12) & 15u)));
            }
        }
        if (filter_mode == 2u) {
            uint64_t sr = 0ULL;
            for (uint32_t p = 0u; p < n_pairs; p++) {
                sr = set4(sr, p, rem5_u32(get4(rtable, p) + (uint32_t)((r3 >> (p * 3u)) & 7u)));
            }
            rtable = sr;
        }
        for (uint32_t p = 0u; p < n_pairs; p++) {
            if (get4(rtable, p) >= 5u) rtable = set4(rtable, p, rem5_u32(get4(rtable, p)));
        }

        // Run genuine 2-strategy 8-slot active-pair reduction on 2 canonical initial nets
        uint64_t net1 = (uint64_t)inet_mk_tok(2u, 0u, 1u)
                      | ((uint64_t)inet_mk_tok(2u, 1u, 2u) << 8)
                      | ((uint64_t)inet_mk_tok(2u, 0u, 2u) << 16);
        uint64_t net2 = (uint64_t)inet_mk_tok(2u, 1u, 1u)
                      | ((uint64_t)inet_mk_tok(2u, 0u, num_agents - 1u) << 8)
                      | ((uint64_t)inet_mk_tok(2u, 2u, num_agents - 1u) << 16);

        uint32_t s1L = 0u, u1L = 0u, c1L = 0u, s1R = 0u, u1R = 0u, c1R = 0u;
        uint32_t s2L = 0u, u2L = 0u, c2L = 0u, s2R = 0u, u2R = 0u, c2R = 0u;
        uint64_t nf1L = 0ULL, nf1R = 0ULL, nf2L = 0ULL, nf2R = 0ULL;

        bool t1L = inet_simulate(rtable, num_agents, net1, false, s1L, u1L, nf1L, c1L);
        bool t1R = inet_simulate(rtable, num_agents, net1, true,  s1R, u1R, nf1R, c1R);
        bool t2L = inet_simulate(rtable, num_agents, net2, false, s2L, u2L, nf2L, c2L);
        bool t2R = inet_simulate(rtable, num_agents, net2, true,  s2R, u2R, nf2R, c2R);

        uint32_t term_cnt = (uint32_t)t1L + (uint32_t)t1R + (uint32_t)t2L + (uint32_t)t2R;
        uint32_t conf1 = (t1L && t1R && nf1L == nf1R && c1L == c1R) ? 1u : 0u;
        uint32_t conf2 = (t2L && t2R && nf2L == nf2R && c2L == c2R) ? 1u : 0u;
        uint32_t confluent = (conf1 && conf2) ? 1u : 0u;
        uint32_t used_acts = u1L | u2L;
        uint32_t has_3acts = ((used_acts & 7u) == 7u) ? 1u : 0u; // ANNIH & COMM & ERASE all exercised!
        uint32_t tot_steps = s1L + s2L;

        // Check existence of ANY eraser agent e in 0..num_agents-1 + distinct g!=d with (g,g)=ANNIH & (g,d)=COMM
        uint32_t eraser_id = 0xFFu;
        uint32_t best_er_score = 0u;
        for (uint32_t e = 0u; e < num_agents; e++) {
            uint32_t er_ok = 0u, some_er = 0u;
            for (uint32_t x = 0u; x < num_agents; x++) {
                uint32_t pi = inet_pair_idx(e, x, num_agents);
                uint32_t act = (pi < n_pairs) ? get4(rtable, pi) : 5u;
                if (act == 0u || act == 2u) er_ok++;
                if (x != e && act == 2u) some_er = 1u;
            }
            if (er_ok > best_er_score) best_er_score = er_ok;
            if (er_ok == num_agents && some_er && eraser_id == 0xFFu) eraser_id = e;
        }
        uint32_t has_gd = 0u;
        for (uint32_t g = 0u; g < num_agents && !has_gd; g++) {
            uint32_t pg = inet_pair_idx(g, g, num_agents);
            if (pg < n_pairs && get4(rtable, pg) == 0u) {
                for (uint32_t d = 0u; d < num_agents; d++) {
                    if (d != g) {
                        uint32_t pd = inet_pair_idx(g, d, num_agents);
                        if (pd < n_pairs && get4(rtable, pd) == 1u) { has_gd = 1u; break; }
                    }
                }
            }
        }
        uint32_t non_triv = ((uint32_t)__builtin_popcount(used_acts) >= 2u && rtable != 0ULL) ? 1u : 0u;
        uint32_t gate_ok = (confluent && has_3acts && eraser_id < num_agents && has_gd && tot_steps >= 6u) ? 1u : 0u;

        if (non_triv) { inv_lo |= 1u; flags |= FL_MODEL_GE2 | FL_GPSYNC_T1; }
        if (confluent) inv_lo |= (1u << 4);
        if (gate_ok) { inv_lo |= (1u << 1); flags |= FL_CONFLUENT | FL_GPSYNC_T2 | FL_GATE_T_DYN; }

        soft_fitness_q10 = (term_cnt << 6) + ((conf1 + conf2) << 7)
                         + ((uint32_t)__builtin_popcount(used_acts & 7u) << 6)
                         + (best_er_score << 5) + (has_gd ? 96u : 0u);
        param_shape = num_agents | (2u << 8) | (16u << 16) | (stratum << 24) | (stratum << 28);
        p0 = (uint64_t)param_shape | ((uint64_t)inv_lo << 32);
        p1 = rtable;
        p2 = (uint64_t)tot_steps | ((uint64_t)used_acts << 16) | ((uint64_t)(eraser_id & 0xFFu) << 24)
           | ((nf1L & 0xFFFFFFFFULL) << 32);
        p3 = nf2L;
        trace_acc0 = sm64_mix(nf1L ^ nf2L ^ ((uint64_t)tot_steps << 40));
        trace_acc1 = sm64_mix(rtable ^ ((uint64_t)used_acts << 32));
        uint32_t sym_bin = (confluent << 2) | (has_3acts << 1) | has_gd;
        uint32_t orb_cls = gate_ok ? (2u + (num_agents & 3u)) : 0u;
        uint32_t quot_id = gate_ok ? num_agents : 0u;
        dyn_desc = sym_bin | (orb_cls << 8) | (quot_id << 16) | (gate_ok << 24);
        raw_comp_q10 = 1024u + (num_agents * 192u);
        eff_depth_q10 = gate_ok ? (1024u + (num_agents * 96u)) : 3072u;
        lag_qmin = (num_agents << 16);
    }
    // -----------------------------------------------------------------------
    // FAMILY 4: PL_DYADIC (d <= 4 general 2-piece asymmetric dyadic maps)
    // -----------------------------------------------------------------------
    else {
        uint32_t dim_d = 1u + stratum; // 1..4
        uint32_t ap_u = (uint32_t)(r0 & 7u);           // ap = ap_u - 3 in [-3..4]
        uint32_t an_u = (uint32_t)((r0 >> 3) & 7u);
        uint32_t sr   = (uint32_t)((r0 >> 6) & 3u);    // 0..3
        uint32_t bp_u = (uint32_t)((r0 >> 8) & 15u);   // bp = (bp_u - 7) * 32
        uint32_t bn_u = (uint32_t)((r0 >> 12) & 15u);
        uint32_t th_u = (uint32_t)((r0 >> 16) & 7u);   // th = (th_u - 3) * 32
        uint32_t cc_u = (uint32_t)((r0 >> 19) & 7u);

        if (op_mode >= 1u) {
            ap_u = (uint32_t)(par1_p1 & 7ULL);
            an_u = (uint32_t)((par1_p1 >> 4) & 7ULL);
            sr   = (uint32_t)((par1_p1 >> 8) & 3ULL);
            bp_u = (uint32_t)((par1_p1 >> 12) & 15ULL);
            bn_u = (uint32_t)((par1_p1 >> 16) & 15ULL);
            th_u = (uint32_t)((par1_p1 >> 20) & 7ULL);
            cc_u = (uint32_t)((par1_p1 >> 24) & 7ULL);
            if (op_mode == 1u) {
                uint32_t f = rem7_u16((uint32_t)r1);
                if (f == 0u) ap_u = (uint32_t)(r0 & 7u);
                else if (f == 1u) an_u = (uint32_t)((r0 >> 3) & 7u);
                else if (f == 2u) sr = (uint32_t)((r0 >> 6) & 3u);
                else if (f == 3u) bp_u = (uint32_t)((r0 >> 8) & 15u);
                else if (f == 4u) bn_u = (uint32_t)((r0 >> 12) & 15u);
                else if (f == 5u) th_u = (uint32_t)((r0 >> 16) & 7u);
                else cc_u = (uint32_t)((r0 >> 19) & 7u);
            } else if (op_mode == 2u) {
                ap_u = (uint32_t)(r0 & 7u);
                bp_u = (uint32_t)((r0 >> 8) & 15u);
            } else if (op_mode == 3u && has_par2) {
                an_u = (uint32_t)((par2_p1 >> 4) & 7ULL);
                bn_u = (uint32_t)((par2_p1 >> 16) & 15ULL);
                cc_u = (uint32_t)((par2_p1 >> 24) & 7ULL);
            } else {
                // Generic odd-symmetry CEGAR repair: align an_u/bn_u/th_u if asymmetric
                if (th_u != 3u) th_u = 3u;
                else if (an_u != ap_u) an_u = ap_u;
                else if (bn_u != (14u - bp_u) && bp_u <= 14u) bn_u = 14u - bp_u;
                else cc_u = (uint32_t)((r0 >> 19) & 7u);
            }
        }
        if (filter_mode == 2u) {
            ap_u = (ap_u ^ (uint32_t)(r2 & 7u)) & 7u;
            an_u = (an_u ^ (uint32_t)((r2 >> 3) & 7u)) & 7u;
            sr   = (sr   ^ (uint32_t)((r2 >> 6) & 3u)) & 3u;
            bp_u = (bp_u ^ (uint32_t)((r2 >> 8) & 15u)) & 15u;
            bn_u = (bn_u ^ (uint32_t)((r2 >> 12) & 15u)) & 15u;
            th_u = (th_u ^ (uint32_t)((r2 >> 16) & 7u)) & 7u;
            cc_u = (cc_u ^ (uint32_t)((r2 >> 19) & 7u)) & 7u;
        }

        int32_t ap = (int32_t)ap_u - 3;
        int32_t an = (int32_t)an_u - 3;
        int32_t bp = ((int32_t)bp_u - 7) * 32;
        int32_t bn = ((int32_t)bn_u - 7) * 32;
        int32_t th = ((int32_t)th_u - 3) * 32;
        int32_t cc = (int32_t)cc_u - 3;

        // Evaluate odd-symmetry T(-x) == -T(x) on 6 nonzero test points
        uint32_t sym_hits = 0u;
        for (uint32_t k = 0u; k < 6u; k++) {
            int32_t xv = (k==0u)?32:(k==1u)?64:(k==2u)?96:(k==3u)?128:(k==4u)?192:256;
            int32_t yp = (xv >= th) ? (((xv * ap) >> sr) + bp) : (((xv * an) >> sr) + bn);
            int32_t yn = ((-xv) >= th) ? ((((-xv) * ap) >> sr) + bp) : ((((-xv) * an) >> sr) + bn);
            if (yp + yn == 0) sym_hits++;
        }
        uint32_t sym_ok = (sym_hits == 6u) ? 1u : 0u;

        // Evaluate 24-step trajectories from 2 distinct starts, checking boundedness & period 3..12
        uint32_t bounded = 1u, periodic_cnt = 0u;
        uint64_t vis_x0_bits = 0ULL;
        int32_t fx0 = 0, fx1 = 0, fx2 = 0, fx3 = 0;
        #pragma clang loop unroll(disable)
        for (uint32_t tr = 0u; tr < 2u; tr++) {
            int32_t x0 = (tr == 0u) ? 64 : -48;
            int32_t x1 = (tr == 0u) ? -32 : 80;
            int32_t x2 = (tr == 0u) ? 48 : -16;
            int32_t x3 = (tr == 0u) ? -16 : 32;
            uint64_t h8 = 0ULL, h9 = 0ULL, h10 = 0ULL, h11 = 0ULL, h12 = 0ULL, h13 = 0ULL;
            uint32_t p_ok = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t step = 0u; step < 24u; step++) {
                int32_t nx0 = (x0 >= th) ? (((x0 * ap) >> sr) + bp) : (((x0 * an) >> sr) + bn);
                int32_t nx1 = (dim_d >= 2u) ? (((x1 * cc) >> sr) ^ (nx0 >> 1)) : 0;
                int32_t nx2 = (dim_d >= 3u) ? ((x2 + nx0) >> 1) : 0;
                int32_t nx3 = (dim_d >= 4u) ? (x3 - (nx2 >> 1)) : 0;
                if (nx0 < -512 || nx0 > 512 || nx1 < -512 || nx1 > 512
                    || nx2 < -512 || nx2 > 512 || nx3 < -512 || nx3 > 512) {
                    bounded = 0u;
                }
                x0 = nx0; x1 = nx1; x2 = nx2; x3 = nx3;
                vis_x0_bits |= (1ULL << ((uint32_t)(x0 + 512) & 63u));
                uint64_t st_code = ((uint64_t)(uint32_t)(x0 + 2048) & 0xFFFFULL)
                                 | (((uint64_t)(uint32_t)(x1 + 2048) & 0xFFFFULL) << 16)
                                 | (((uint64_t)(uint32_t)(x2 + 2048) & 0xFFFFULL) << 32)
                                 | (((uint64_t)(uint32_t)(x3 + 2048) & 0xFFFFULL) << 48);
                if (step == 8u) h8 = st_code;
                else if (step == 9u) h9 = st_code;
                else if (step == 10u) h10 = st_code;
                else if (step == 11u) h11 = st_code;
                else if (step == 12u) h12 = st_code;
                else if (step == 13u) h13 = st_code;
                if (step >= 11u && step <= 23u) {
                    if ((step >= 11u && st_code == h8)  || (step >= 12u && st_code == h9) ||
                        (step >= 13u && st_code == h10) || (step >= 14u && st_code == h11) ||
                        (step >= 15u && st_code == h12) || (step >= 16u && st_code == h13)) {
                        p_ok = 1u;
                    }
                }
                trace_acc0 = sm64_mix(trace_acc0 ^ st_code);
            }
            periodic_cnt += p_ok;
            fx0 = x0; fx1 = x1; fx2 = x2; fx3 = x3;
        }
        uint32_t vis_cnt = (uint32_t)__builtin_popcountll(vis_x0_bits);
        uint32_t non_triv = (vis_cnt >= 3u) ? 1u : 0u;
        uint32_t gate_ok = (bounded && sym_ok && periodic_cnt == 2u && vis_cnt >= 6u
                         && sr >= 1u && ap != 0 && bp != 0) ? 1u : 0u;

        if (non_triv && bounded) { inv_lo |= 1u; flags |= FL_MODEL_GE2 | FL_GPSYNC_T1; }
        if (gate_ok) { inv_lo |= (1u << 1) | (1u << 2); flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN; }

        soft_fitness_q10 = (sym_hits << 6) + (bounded ? 256u : 0u) + (periodic_cnt << 7) + (vis_cnt << 4);
        param_shape = dim_d | (1u << 8) | (1u << 16) | (2u << 24) | (stratum << 28);
        p0 = (uint64_t)param_shape | ((uint64_t)inv_lo << 32);
        p1 = (uint64_t)ap_u | ((uint64_t)an_u << 4) | ((uint64_t)sr << 8)
           | ((uint64_t)bp_u << 12) | ((uint64_t)bn_u << 16) | ((uint64_t)th_u << 20)
           | ((uint64_t)cc_u << 24) | ((uint64_t)periodic_cnt << 32);
        p2 = ((uint64_t)(uint32_t)(fx0 + 2048) & 0xFFFFULL)
           | (((uint64_t)(uint32_t)(fx1 + 2048) & 0xFFFFULL) << 16)
           | (((uint64_t)(uint32_t)(fx2 + 2048) & 0xFFFFULL) << 32)
           | (((uint64_t)(uint32_t)(fx3 + 2048) & 0xFFFFULL) << 48);
        trace_acc1 = sm64_mix(p1 ^ p2);
        uint32_t sym_bin = (bounded << 2) | (sym_ok << 1) | (periodic_cnt == 2u ? 1u : 0u);
        uint32_t orb_cls = gate_ok ? (1u + dim_d) : 0u;
        uint32_t quot_id = gate_ok ? (1u + dim_d) : 0u;
        dyn_desc = sym_bin | (orb_cls << 8) | (quot_id << 16) | (gate_ok << 24);
        raw_comp_q10 = 1024u + (dim_d * 256u);
        eff_depth_q10 = gate_ok ? (1024u + (dim_d * 128u)) : 3072u;
        lag_qmin = 1u | (dim_d << 16);
    }

    // Store generic integer soft_fitness_q10 in payload[6] for blind Archive-S evolutionary selection
    p6 = (uint64_t)soft_fitness_q10;
    uint32_t inv_hi = (uint32_t)(sm64_mix(trace_acc0 ^ trace_acc1 ^ p1) & 0xFFFFFFFFULL);
    p7 = (uint64_t)inv_lo | ((uint64_t)inv_hi << 32);

    // Canonical structural key (strictly independent of work_id & physical batching!)
    uint64_t canon_key = sm64_mix(((uint64_t)family_id << 56) ^ ((uint64_t)param_shape << 24) ^ (uint64_t)def_mask);
    canon_key = sm64_mix(canon_key ^ p0);
    canon_key = sm64_mix(canon_key ^ p1);
    canon_key = sm64_mix(canon_key ^ p2);
    canon_key = sm64_mix(canon_key ^ p3);
    canon_key = sm64_mix(canon_key ^ p7);

    // Track total evaluated & gpsync_t2_passed
    __atomic_fetch_add(&out_counters[2], 1u, __ATOMIC_RELAXED);
    if (flags & FL_GPSYNC_T2) {
        __atomic_fetch_add(&out_counters[3], 1u, __ATOMIC_RELAXED);
    }

    // Emit into compacted ring buffer with strict overflow_count detection
    if ((flags & FL_MODEL_GE2) == 0u) return;

    uint32_t slot = __atomic_fetch_add(&out_counters[0], 1u, __ATOMIC_RELAXED);
    if (slot >= out_cap) {
        __atomic_fetch_add(&out_counters[1], 1u, __ATOMIC_RELAXED);
        return;
    }

    // -----------------------------------------------------------------------
    // REAL 4-Lane SemSig-v3 (1024 bits = L0 || L2 || L1 || L3)
    // Computed directly from candidate's actual operation/dynamics on probe banks!
    // ZERO synthetic hash-coins, ZERO active_ok branching!
    // -----------------------------------------------------------------------
    // Compute permutation-invariant behavioral spectrum summary for Lane L3
    uint32_t spec_fixed = 0u, spec_comm = 0u, spec_img = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < 8u; x++) {
        uint32_t vxx = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, x, x);
        if ((vxx & 7u) == x) spec_fixed++;
        spec_img |= (1u << (vxx & 15u));
        uint32_t v01 = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, x, (x + 1u) & 7u);
        uint32_t v10 = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, (x + 1u) & 7u, x);
        if (v01 == v10) spec_comm++;
    }
    uint32_t spec_img_pop = (uint32_t)__builtin_popcount(spec_img);

    uint32_t sat_pop = 0u;
    uint64_t anchor_lsh = 0ULL;
    uint64_t w0_saved = 0ULL, w1_saved = 0ULL;
    GenesisCandidate* dst = &out_candidates[slot];

    #pragma clang loop unroll(disable)
    for (uint32_t b = 0u; b < 16u; b++) {
        uint64_t word = 0ULL;
        const uint64_t* pbank = (b < 8u) ? anchor_probes : dynamic_probes;
        uint32_t base_i = (b < 8u) ? (b << 6) : ((b - 8u) << 6);

        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < 64u; k++) {
            uint64_t pr = pbank[base_i + k];
            uint32_t a = (uint32_t)(pr & 15ULL);
            uint32_t c_arg = (uint32_t)((pr >> 4) & 15ULL);
            uint32_t d_arg = (uint32_t)((pr >> 8) & 15ULL);
            uint32_t bit = 0u;

            if (b < 4u) {
                // Lane L0 (Anchor Structural/Algebraic Probes): evaluate real point identities on candidate op
                uint32_t pmode = (uint32_t)((pr >> 12) & 3ULL);
                uint32_t v_ab = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, a, c_arg);
                if (pmode == 0u) {
                    uint32_t v_ba = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, c_arg, a);
                    bit = (v_ab == v_ba) ? 1u : 0u;
                } else if (pmode == 1u) {
                    uint32_t v_bc = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, c_arg, d_arg);
                    uint32_t lhs = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, v_ab, d_arg);
                    uint32_t rhs = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, a, v_bc);
                    bit = (lhs == rhs) ? 1u : 0u;
                } else if (pmode == 2u) {
                    uint32_t v_inv = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, v_ab, c_arg);
                    bit = ((v_inv & 7u) == (a & 7u)) ? 1u : 0u;
                } else {
                    uint32_t v_cd = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, d_arg, a);
                    bit = ((v_ab ^ v_cd) & 1u);
                }
            } else if (b < 8u) {
                // Lane L2 (Anchor Dynamical Orbit Probes): 4-step trajectory from probe-selected start & drive
                uint32_t st = a;
                uint32_t s2 = 0u;
                for (uint32_t step = 0u; step < 4u; step++) {
                    uint32_t drv = (uint32_t)((pr >> (12u + step * 4u)) & 15ULL);
                    st = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, st, drv);
                    if (step == 1u) s2 = st;
                }
                bit = (((st ^ (s2 >> 1) ^ (uint32_t)(pr >> 28)) & 1u) == 0u) ? 1u : 0u;
            } else if (b < 12u) {
                // Lane L1 (Dynamic CEGAR Equational & DefMask Guard Probes)
                uint32_t gbit = (def_mask >> ((uint32_t)(pr >> 16) & 31u)) & 1u;
                uint32_t v1 = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, a, c_arg);
                uint32_t v2 = eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, c_arg, d_arg);
                uint32_t pred = ((pr >> 12) & 1ULL)
                    ? (((uint32_t)__builtin_popcount(v1 & 7u) == (uint32_t)__builtin_popcount(a & 7u)) ? 1u : 0u)
                    : (((v1 ^ v2) & 1u) == ((uint32_t)(pr >> 13) & 1u) ? 1u : 0u);
                bit = gbit & pred;
            } else {
                // Lane L3 (Dynamic Permutation-Invariant Spectrum Probes)
                uint32_t sel = (uint32_t)((pr >> 12) & 3ULL);
                if (sel == 0u) bit = (spec_img_pop > ((uint32_t)(pr & 7ULL))) ? 1u : 0u;
                else if (sel == 1u) bit = (spec_comm >= ((uint32_t)((pr >> 3) & 7ULL))) ? 1u : 0u;
                else if (sel == 2u) bit = ((inv_lo >> ((uint32_t)((pr >> 6) & 15ULL))) & 1u);
                else bit = ((((spec_fixed + spec_img_pop + (dyn_desc & 15u)) ^ (uint32_t)(pr >> 16)) & 1u));
            }
            word |= ((uint64_t)bit << k);
        }
        dst->semsig[b] = word;
        sat_pop += (uint32_t)__builtin_popcountll(word);
        if (b < 8u) {
            uint32_t sh = (b * 7u) & 63u;
            uint64_t rot = (sh == 0u) ? word : ((word << sh) | (word >> (64u - sh)));
            anchor_lsh ^= rot;
        }
        if (b == 0u) w0_saved = word;
        if (b == 1u) w1_saved = word;
    }

    if (sat_pop >= 64u) flags |= FL_SAT_GE_64;
    uint64_t neg_inv0 = sm64_mix((w0_saved ^ w1_saved) ^ 0x9E3779B97F4A7C15ULL);

    dst->canon_key = canon_key;
    dst->work_id = work_id;
    dst->local_idx = 0u;
    dst->family_id = (uint8_t)family_id;
    dst->stratum = (uint8_t)stratum;
    dst->flags = flags;
    dst->def_mask = def_mask;
    dst->param_shape = param_shape;
    dst->dyn_desc = dyn_desc;
    dst->sat_popcount = sat_pop;
    dst->raw_complexity_q10 = raw_comp_q10;
    dst->eff_depth_q10 = eff_depth_q10;
    dst->gpsync_lag_qmin = lag_qmin;
    dst->anchor_lsh64 = anchor_lsh;
    dst->neg_inv_lsh0 = neg_inv0;
    dst->payload[0] = p0;
    dst->payload[1] = p1;
    dst->payload[2] = p2;
    dst->payload[3] = p3;
    dst->payload[4] = p4;
    dst->payload[5] = p5;
    dst->payload[6] = p6;
    dst->payload[7] = p7;
}

// ---------------------------------------------------------------------------
// Kernel 3: bb3_genesis_init_sentinels — Pad tail [start_idx, end_idx) with max sort key
// ---------------------------------------------------------------------------

KERNEL void bb3_genesis_init_sentinels(
    GenesisCandidate* buf,
    uint32_t start_idx,
    uint32_t end_idx
) {
    uint32_t i = start_idx + __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (i >= end_idx) return;
    uint64_t* pw = (uint64_t*)(&buf[i]);
    #pragma clang loop unroll(disable)
    for (uint32_t w = 0u; w < 32u; w++) {
        pw[w] = 0ULL;
    }
    buf[i].canon_key = 0xFFFFFFFFFFFFFFFFULL;
    buf[i].work_id = 0xFFFFFFFFu;
    buf[i].local_idx = 0xFFFFFFFFu;
}

// ---------------------------------------------------------------------------
// Kernel 2: bb3_genesis_sort_step — Deterministic Bitonic Sort by (canon_key, work_id, local_idx)
// ---------------------------------------------------------------------------

DEV bool cand_key_gt(const GenesisCandidate& a, const GenesisCandidate& b) {
    if (a.canon_key != b.canon_key) return a.canon_key > b.canon_key;
    if (a.work_id != b.work_id) return a.work_id > b.work_id;
    return a.local_idx > b.local_idx;
}

KERNEL void bb3_genesis_sort_step(
    GenesisCandidate* buf,
    uint32_t n_pow2,
    uint32_t k_stage,
    uint32_t j_step
) {
    uint32_t i = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (i >= n_pow2) return;
    uint32_t ixj = i ^ j_step;
    if (ixj <= i || ixj >= n_pow2) return;

    bool ascending = ((i & k_stage) == 0u);
    bool gt = cand_key_gt(buf[i], buf[ixj]);
    bool lt = cand_key_gt(buf[ixj], buf[i]);
    if ((ascending && gt) || (!ascending && lt)) {
        uint64_t* pa = (uint64_t*)(&buf[i]);
        uint64_t* pb = (uint64_t*)(&buf[ixj]);
        #pragma clang loop unroll(disable)
        for (uint32_t w = 0u; w < 32u; w++) {
            uint64_t tmp = pa[w];
            pa[w] = pb[w];
            pb[w] = tmp;
        }
    }
}
