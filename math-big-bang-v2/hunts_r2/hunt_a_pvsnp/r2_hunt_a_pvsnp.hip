// ============================================================================
// Round-2 90%-Duty-Cycle Native GPU Harvester — Frontier Track A (PvsNP)
//   B2/U2 Circuit Falsifier, Gate-Elimination Case-Tree & Rung-4 Non-Natural
//   Probe + GF(2) Tensor-Rank Flip-Graph Miner
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO FP/BF16, ZERO scratch spills, ZERO divisions.
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3
//       -std=c++17 -Wall -Wextra -Werror hunts_r2/hunt_a_pvsnp/r2_hunt_a_pvsnp.hip
//       -o E:\math-big-bang-v2\hunts_r2\hsaco\r2_hunt_a_pvsnp.hsaco
// ============================================================================

#include "../native/r2_abi.h"

#define DEV static inline __attribute__((device))
#define NOINLINE_DEV static inline __attribute__((device))
#define SHARED __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(64, 256)))

// ----------------------------------------------------------------------------
// Hunt-A Constant Buffer Layout (23,872 bytes, matches build_const_a.py)
// ----------------------------------------------------------------------------

static constexpr uint64_t HUNT_A_CONST_MAGIC = 0x41434E5354523201ULL;
static constexpr uint32_t HUNT_A_CONST_VERSION = 1u;
static constexpr uint64_t HUNT_A_CONST_TOTAL_BYTES = 23872ULL;

static constexpr uint64_t R2_ERR_BAD_MAGIC = 1ULL;
static constexpr uint64_t R2_ERR_BAD_HUNT_ID = 2ULL;
static constexpr uint64_t R2_ERR_BAD_ARENA = 3ULL;
static constexpr uint64_t R2_ERR_BAD_CONST = 4ULL;
static constexpr uint64_t R2_ERR_BAD_BLOCK = 5ULL;
static constexpr uint64_t R2_ERR_TENSOR_INV = 6ULL;

struct HuntAConstHeader {
    uint64_t magic;
    uint32_t version;
    uint32_t n_k1_targets;
    uint32_t n_k2_targets;
    uint32_t n_k3_targets;
    uint32_t n_k3_ge_bench;
    uint32_t n_k4_tensors;
    uint32_t n_rr_samples;
    uint32_t pad0;
    uint64_t total_bytes;
    uint64_t reserved[2];
};

struct HuntATarget64 {
    uint64_t tt;
    uint32_t record_gates;
    uint32_t target_id;
};

struct HuntATarget256 {
    uint64_t tt[4];
    uint32_t n_vars;
    uint32_t basis_id;
    uint32_t record_gates;
    uint32_t target_id;
};

struct HuntAGeBench64 {
    uint32_t n_vars;
    uint32_t n_gates;
    uint32_t basis_id;
    uint32_t min_expected_elim;
    uint32_t gates[12];
};

struct HuntATensor256 {
    uint32_t dim_a;
    uint32_t dim_b;
    uint32_t dim_c;
    uint32_t seed_rank;
    uint32_t record_rank;
    uint32_t tensor_id;
    uint32_t pad0;
    uint32_t pad1;
    uint64_t slice_lo[9];
    uint32_t slice_hi[9];
    uint32_t pad2;
    uint32_t seed_triples[24];
    uint32_t pad3[4];
};

struct HuntAConstBuf {
    HuntAConstHeader hdr;
    HuntATarget64    k1[16];
    HuntATarget64    k2[16];
    HuntATarget256   k3[16];
    HuntAGeBench64   ge[64];
    HuntATensor256   k4[8];
    uint64_t         rr_rand[1024];
    uint64_t         rr_prg[1024];
};

static_assert(sizeof(HuntAConstHeader) == 64u, "HuntAConstHeader must be 64 B");
static_assert(sizeof(HuntATarget64) == 16u, "HuntATarget64 must be 16 B");
static_assert(sizeof(HuntATarget256) == 48u, "HuntATarget256 must be 48 B");
static_assert(sizeof(HuntAGeBench64) == 64u, "HuntAGeBench64 must be 64 B");
static_assert(sizeof(HuntATensor256) == 256u, "HuntATensor256 must be 256 B");
static_assert(sizeof(HuntAConstBuf) == HUNT_A_CONST_TOTAL_BYTES, "HuntAConstBuf size mismatch");

// ----------------------------------------------------------------------------
// Persistent 128-Byte Arena Slot (14,680,064 slots @ 1.75 GiB per stream)
// ----------------------------------------------------------------------------

struct alignas(64) R2ArenaSlotA {
    uint64_t rng_state;   // [0] persistent SplitMix64 state
    uint32_t meta0;       // [1 lo] [1:0]=kind_idx(0..3), [5:2]=target_idx(0..15),
                          //        [11:6]=n_gates_or_rank(0..63), [15:12]=aux_sub(n_vars/sub_mode),
                          //        [23:16]=best_hdist(0..255), [31:24]=best_gates_or_rank(0..63)
    uint32_t meta1;       // [1 hi] [15:0]=cur_energy, [31:16]=best_aux_metric
    uint64_t best_sig;    // [2] best canonical structural signature
    uint64_t extra;       // [3] packed potential weights (3B) / RR97 theta (4B) / flags
    uint32_t words[24];   // [4..15] 96 B packed circuit / elite / tensor triples
};

static_assert(sizeof(R2ArenaSlotA) == 128u, "R2ArenaSlotA must be 128 B");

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

// Zero-division exact modulo for 1 <= m <= 64 on x in 0..255
DEV uint32_t mod_small(uint32_t x, uint32_t m) {
    if (m <= 1u) return 0u;
    uint32_t r = x & 255u;
    #pragma clang loop unroll(disable)
    for (int32_t bit = 7; bit >= 0; bit--) {
        uint32_t sub = m << (uint32_t)bit;
        if (r >= sub) r -= sub;
    }
    return r;
}

// Zero-division exact 64-bit modulo (called ONCE per thread for work_offset wrapping)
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

// ----------------------------------------------------------------------------
// Zero-Bank-Conflict LDS Accessors (30 x 256 x 4 = 30,720 B <= 32,768 B)
// Thread `lid` accesses row `r` at `s_pool[r * 256 + lid]` -> bank = lid & 31!
// ----------------------------------------------------------------------------

DEV uint32_t lds_get_u16(uint32_t base_row, uint32_t idx, uint32_t lid, const uint32_t* s_pool) {
    uint32_t w = s_pool[(base_row + (idx >> 1)) * 256u + lid];
    return (w >> ((idx & 1u) << 4)) & 0xFFFFu;
}

DEV void lds_set_u16(uint32_t base_row, uint32_t idx, uint32_t val, uint32_t lid, uint32_t* s_pool) {
    uint32_t pos = (base_row + (idx >> 1)) * 256u + lid;
    uint32_t w = s_pool[pos];
    if (idx & 1u) {
        w = (w & 0x0000FFFFu) | ((val & 0xFFFFu) << 16);
    } else {
        w = (w & 0xFFFF0000u) | (val & 0xFFFFu);
    }
    s_pool[pos] = w;
}

// ----------------------------------------------------------------------------
// Pure-Integer Boolean Basis & Gate Helpers (B2 & U2)
// ----------------------------------------------------------------------------

// 10 non-degenerate B2 ops: {1, 2, 4, 6, 7, 8, 9, 11, 13, 14}
DEV uint32_t pick_b2_op(uint32_t r) {
    uint32_t k = mod_small(r & 255u, 10u);
    if (k == 0u) return 1u;
    if (k == 1u) return 2u;
    if (k == 2u) return 4u;
    if (k == 3u) return 6u;
    if (k == 4u) return 7u;
    if (k == 5u) return 8u;
    if (k == 6u) return 9u;
    if (k == 7u) return 11u;
    if (k == 8u) return 13u;
    return 14u;
}

// 8 non-degenerate U2 ops (strictly excluding XOR=6, XNOR=9): {1, 2, 4, 7, 8, 11, 13, 14}
DEV uint32_t pick_u2_op(uint32_t r) {
    uint32_t k = r & 7u;
    if (k == 0u) return 1u;
    if (k == 1u) return 2u;
    if (k == 2u) return 4u;
    if (k == 3u) return 7u;
    if (k == 4u) return 8u;
    if (k == 5u) return 11u;
    if (k == 6u) return 13u;
    return 14u;
}

DEV uint32_t pick_op_for_basis(uint32_t basis_id, uint32_t r) {
    return (basis_id == 1u) ? pick_u2_op(r) : pick_b2_op(r);
}

DEV uint32_t is_xor_op(uint32_t op) {
    uint32_t m = op & 15u;
    return (m == 6u || m == 9u) ? 1u : 0u;
}

DEV uint32_t gen_random_gate(uint32_t nv, uint32_t g_idx, uint32_t basis_id, uint64_t draw) {
    uint32_t avail = nv + g_idx;
    uint32_t u = mod_small((uint32_t)(draw & 255ULL), avail);
    uint32_t v_raw = mod_small((uint32_t)((draw >> 8) & 255ULL), avail - 1u);
    uint32_t v = (v_raw >= u) ? (v_raw + 1u) : v_raw;
    if (u > v) {
        uint32_t t = u;
        u = v;
        v = t;
    }
    uint32_t op = pick_op_for_basis(basis_id, (uint32_t)((draw >> 16) & 255ULL));
    return (op & 15u) | ((u & 63u) << 4) | ((v & 63u) << 10);
}

// Branchless 16-input bit-sliced binary Boolean gate evaluation
DEV uint32_t eval_b2_u16(uint32_t op, uint32_t a, uint32_t b) {
    uint32_t na = ~a;
    uint32_t nb = ~b;
    uint32_t m0 = 0u - (op & 1u);
    uint32_t m1 = 0u - ((op >> 1) & 1u);
    uint32_t m2 = 0u - ((op >> 2) & 1u);
    uint32_t m3 = 0u - ((op >> 3) & 1u);
    return ((na & nb & m0) | (na & b & m1) | (a & nb & m2) | (a & b & m3)) & 0xFFFFu;
}

DEV uint32_t eval_wire_u16(
    uint32_t w,
    uint32_t nv,
    uint32_t chunk_id,
    uint32_t lid,
    const uint32_t* s_pool
) {
    if (w < nv) {
        if (w == 0u) return 0xAAAAu;
        if (w == 1u) return 0xCCCCu;
        if (w == 2u) return 0xF0F0u;
        if (w == 3u) return 0xFF00u;
        if (w == 4u) return (chunk_id & 1u) ? 0xFFFFu : 0u;
        if (w == 5u) return (chunk_id & 2u) ? 0xFFFFu : 0u;
        if (w == 6u) return (chunk_id & 4u) ? 0xFFFFu : 0u;
        return (chunk_id & 8u) ? 0xFFFFu : 0u;
    }
    return lds_get_u16(14u, w - nv, lid, s_pool);
}

// Evaluate 16-bit chunk `chunk_id` for circuit in s_pool[0..13] (up to 28 gates)
DEV uint32_t eval_circuit_chunk16_lds(
    uint32_t nv,
    uint32_t ng,
    uint32_t chunk_id,
    uint32_t lid,
    uint32_t* s_pool
) {
    uint32_t last_val = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t g = 0u; g < ng; g++) {
        uint32_t pk = lds_get_u16(0u, g, lid, s_pool);
        uint32_t op = pk & 15u;
        uint32_t u  = (pk >> 4) & 63u;
        uint32_t v  = (pk >> 10) & 63u;
        uint32_t a  = eval_wire_u16(u, nv, chunk_id, lid, s_pool);
        uint32_t b  = eval_wire_u16(v, nv, chunk_id, lid, s_pool);
        last_val = eval_b2_u16(op, a, b);
        lds_set_u16(14u, g, last_val, lid, s_pool);
    }
    return last_val;
}

// Full 64-bit truth table evaluation (n = 6, up to 28 gates)
DEV uint64_t eval_circuit_tt64_lds(
    uint32_t ng,
    uint32_t lid,
    uint32_t* s_pool
) {
    uint64_t tt = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t c = 0u; c < 4u; c++) {
        uint64_t v = (uint64_t)eval_circuit_chunk16_lds(6u, ng, c, lid, s_pool);
        tt |= (v << (c << 4));
    }
    return tt;
}

// Exact backward reachability count of live gates feeding output gate (ng - 1)
DEV uint32_t count_active_gates_lds(
    uint32_t nv,
    uint32_t ng,
    uint32_t lid,
    const uint32_t* s_pool
) {
    uint32_t live = 1u << (ng - 1u);
    #pragma clang loop unroll(disable)
    for (int32_t g = (int32_t)ng - 1; g >= 0; g--) {
        if ((live >> (uint32_t)g) & 1u) {
            uint32_t pk = lds_get_u16(0u, (uint32_t)g, lid, s_pool);
            uint32_t u = (pk >> 4) & 63u;
            uint32_t v = (pk >> 10) & 63u;
            if (u >= nv) live |= (1u << (u - nv));
            if (v >= nv) live |= (1u << (v - nv));
        }
    }
    return (uint32_t)__builtin_popcount(live);
}

// Fast exact 1-variable constant-restriction max eliminated gate count on active gates (n=6, ng<=28)
DEV uint32_t best_1v_elim_lds(
    uint32_t nv,
    uint32_t ng,
    uint32_t lid,
    const uint32_t* s_pool
) {
    uint32_t best_e = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t vi = 0u; vi < nv; vi++) {
        #pragma clang loop unroll(disable)
        for (uint32_t bval = 0u; bval < 2u; bval++) {
            uint64_t cm = 1ULL << vi;
            uint64_t vm = bval ? (1ULL << vi) : 0ULL;
            uint32_t ec = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t g = 0u; g < ng; g++) {
                uint32_t pk = lds_get_u16(0u, g, lid, s_pool);
                uint32_t op = pk & 15u;
                uint32_t u  = (pk >> 4) & 63u;
                uint32_t v  = (pk >> 10) & 63u;
                uint32_t cu = (uint32_t)((cm >> u) & 1ULL);
                uint32_t cv = (uint32_t)((cm >> v) & 1ULL);
                uint32_t vu = (uint32_t)((vm >> u) & 1ULL);
                uint32_t vv = (uint32_t)((vm >> v) & 1ULL);
                uint32_t gw = nv + g;
                if (cu && cv) {
                    ec++;
                    cm |= (1ULL << gw);
                    if ((op >> ((vu << 1) | vv)) & 1u) vm |= (1ULL << gw);
                } else if (cu) {
                    ec++;
                    uint32_t b0 = (op >> (vu << 1)) & 1u;
                    uint32_t b1 = (op >> ((vu << 1) | 1u)) & 1u;
                    if (b0 == b1) {
                        cm |= (1ULL << gw);
                        if (b0) vm |= (1ULL << gw);
                    }
                } else if (cv) {
                    ec++;
                    uint32_t b0 = (op >> vv) & 1u;
                    uint32_t b1 = (op >> (2u | vv)) & 1u;
                    if (b0 == b1) {
                        cm |= (1ULL << gw);
                        if (b0) vm |= (1ULL << gw);
                    }
                }
            }
            if (ec > best_e) best_e = ec;
        }
    }
    return best_e;
}

// ----------------------------------------------------------------------------
// Track 3B: Exact Gate-Elimination Potential Evaluator on Const Benchmark DAGs
// ----------------------------------------------------------------------------

DEV uint32_t eval_ge_bench_elim(
    const HuntAGeBench64* topo,
    uint32_t fixed_var_mask,
    uint32_t fixed_val_mask,
    uint32_t sub_var,
    uint32_t rep_var,
    uint32_t sub_flip
) {
    uint32_t nv = topo->n_vars;
    uint32_t ng = topo->n_gates;
    uint32_t const_mask = fixed_var_mask;
    uint32_t val_mask = fixed_val_mask;
    uint32_t alias_mask = 0u;
    uint32_t alias_neg = 0u;
    if (sub_var < nv && rep_var < nv && ((const_mask >> rep_var) & 1u) == 0u) {
        alias_mask = (1u << rep_var) | (1u << sub_var);
        if (sub_flip & 1u) alias_neg = (1u << sub_var);
    }
    uint32_t elim_cnt = 0u;
    uint32_t rem_xor = 0u;
    uint32_t seen1 = 0u;
    uint32_t seen2 = 0u;

    #pragma clang loop unroll(disable)
    for (uint32_t g = 0u; g < ng; g++) {
        uint32_t pk = topo->gates[g];
        uint32_t op = pk & 15u;
        uint32_t u  = (pk >> 4) & 31u;
        uint32_t v  = (pk >> 10) & 31u;
        uint32_t cu = (const_mask >> u) & 1u;
        uint32_t cv = (const_mask >> v) & 1u;
        uint32_t vu = (val_mask >> u) & 1u;
        uint32_t vv = (val_mask >> v) & 1u;
        uint32_t au = (alias_mask >> u) & 1u;
        uint32_t av = (alias_mask >> v) & 1u;
        uint32_t gw = nv + g;
        if (cu && cv) {
            elim_cnt++;
            const_mask |= (1u << gw);
            if ((op >> ((vu << 1) | vv)) & 1u) val_mask |= (1u << gw);
        } else if (cu) {
            elim_cnt++;
            uint32_t b0 = (op >> (vu << 1)) & 1u;
            uint32_t b1 = (op >> ((vu << 1) | 1u)) & 1u;
            if (b0 == b1) {
                const_mask |= (1u << gw);
                if (b0) val_mask |= (1u << gw);
            } else if (av) {
                alias_mask |= (1u << gw);
                if ((((alias_neg >> v) & 1u) ^ (b0 & 1u)) != 0u) alias_neg |= (1u << gw);
            }
        } else if (cv) {
            elim_cnt++;
            uint32_t b0 = (op >> vv) & 1u;
            uint32_t b1 = (op >> (2u | vv)) & 1u;
            if (b0 == b1) {
                const_mask |= (1u << gw);
                if (b0) val_mask |= (1u << gw);
            } else if (au) {
                alias_mask |= (1u << gw);
                if ((((alias_neg >> u) & 1u) ^ (b0 & 1u)) != 0u) alias_neg |= (1u << gw);
            }
        } else if (au && av) {
            elim_cnt++;
            uint32_t nu = (alias_neg >> u) & 1u;
            uint32_t nvb = (alias_neg >> v) & 1u;
            uint32_t o0 = (op >> ((nu << 1) | nvb)) & 1u;
            uint32_t o1 = (op >> (((nu ^ 1u) << 1) | (nvb ^ 1u))) & 1u;
            if (o0 == o1) {
                const_mask |= (1u << gw);
                if (o0) val_mask |= (1u << gw);
            } else {
                alias_mask |= (1u << gw);
                if (o0) alias_neg |= (1u << gw);
            }
        } else {
            uint32_t ru = au ? rep_var : u;
            uint32_t rv = av ? rep_var : v;
            if (seen1 & (1u << ru)) seen2 |= (1u << ru);
            seen1 |= (1u << ru);
            if (seen1 & (1u << rv)) seen2 |= (1u << rv);
            seen1 |= (1u << rv);
            if (is_xor_op(op)) rem_xor++;
        }
    }
    uint32_t var_mask = (1u << nv) - 1u;
    uint32_t deg1_vars = (uint32_t)__builtin_popcount((seen1 & (~seen2)) & var_mask);
    uint32_t deg2_vars = (uint32_t)__builtin_popcount(seen2 & var_mask);
    uint32_t bundle_g  = (uint32_t)__builtin_popcount(seen2 & (~var_mask));
    return (elim_cnt & 0x3Fu)
         | ((deg1_vars & 0x3Fu) << 6)
         | ((deg2_vars & 0x3Fu) << 12)
         | ((rem_xor   & 0x3Fu) << 18)
         | ((bundle_g  & 0x3Fu) << 24);
}

// Fixed w_g = 16 -> slope_q16 = (dphi / 16) * 65536 = dphi * 4096 (1v) or dphi * 2048 (2v)!
DEV int32_t score_ge_topo_q16(
    const HuntAGeBench64* topo,
    uint32_t basis_id,
    int32_t w_deg1,
    int32_t w_deg2,
    int32_t w_xor,
    int32_t w_bundle
) {
    uint32_t base_pk = eval_ge_bench_elim(topo, 0u, 0u, 16u, 0u, 0u);
    int32_t b_d1 = (int32_t)((base_pk >> 6) & 0x3Fu);
    int32_t b_d2 = (int32_t)((base_pk >> 12) & 0x3Fu);
    int32_t b_xr = (int32_t)((base_pk >> 18) & 0x3Fu);
    int32_t b_bn = (int32_t)((base_pk >> 24) & 0x3Fu);
    int32_t phi0 = 16 * (int32_t)topo->n_gates + w_deg1 * b_d1 + w_deg2 * b_d2 + w_xor * b_xr + w_bundle * b_bn;

    int32_t best_q16 = -1048576;
    uint32_t nv = topo->n_vars;
    #pragma clang loop unroll(disable)
    for (uint32_t vi = 0u; vi < nv; vi++) {
        #pragma clang loop unroll(disable)
        for (uint32_t bv = 0u; bv < 2u; bv++) {
            uint32_t r = eval_ge_bench_elim(topo, 1u << vi, bv ? (1u << vi) : 0u, 16u, 0u, 0u);
            int32_t rem_g = (int32_t)topo->n_gates - (int32_t)(r & 0x3Fu);
            int32_t phi1 = 16 * rem_g
                         + w_deg1 * (int32_t)((r >> 6) & 0x3Fu)
                         + w_deg2 * (int32_t)((r >> 12) & 0x3Fu)
                         + w_xor  * (int32_t)((r >> 18) & 0x3Fu)
                         + w_bundle * (int32_t)((r >> 24) & 0x3Fu);
            int32_t sq16 = (phi0 - phi1) * 4096;
            if (sq16 > best_q16) best_q16 = sq16;
        }
    }

    uint32_t p0 = topo->gates[0];
    uint32_t u0 = (p0 >> 4) & 31u;
    uint32_t v0 = (p0 >> 10) & 31u;
    if (u0 < nv && v0 < nv && u0 != v0) {
        uint32_t pm = (1u << u0) | (1u << v0);
        #pragma clang loop unroll(disable)
        for (uint32_t ab = 0u; ab < 4u; ab++) {
            uint32_t vm = ((ab & 1u) ? (1u << u0) : 0u) | (((ab >> 1) & 1u) ? (1u << v0) : 0u);
            uint32_t r2 = eval_ge_bench_elim(topo, pm, vm, 16u, 0u, 0u);
            int32_t rem_g = (int32_t)topo->n_gates - (int32_t)(r2 & 0x3Fu);
            int32_t phi1 = 16 * rem_g
                         + w_deg1 * (int32_t)((r2 >> 6) & 0x3Fu)
                         + w_deg2 * (int32_t)((r2 >> 12) & 0x3Fu)
                         + w_xor  * (int32_t)((r2 >> 18) & 0x3Fu)
                         + w_bundle * (int32_t)((r2 >> 24) & 0x3Fu);
            int32_t sq16 = (phi0 - phi1) * 2048;
            if (sq16 > best_q16) best_q16 = sq16;
        }
        if (basis_id == 0u) {
            // 1-equation affine substitution x_{v0} := x_{u0} ^ c (removes 1 variable!)
            #pragma clang loop unroll(disable)
            for (uint32_t c = 0u; c < 2u; c++) {
                uint32_t ra = eval_ge_bench_elim(topo, 0u, 0u, v0, u0, c);
                int32_t rem_g = (int32_t)topo->n_gates - (int32_t)(ra & 0x3Fu);
                int32_t phi1 = 16 * rem_g
                             + w_deg1 * (int32_t)((ra >> 6) & 0x3Fu)
                             + w_deg2 * (int32_t)((ra >> 12) & 0x3Fu)
                             + w_xor  * (int32_t)((ra >> 18) & 0x3Fu)
                             + w_bundle * (int32_t)((ra >> 24) & 0x3Fu);
                int32_t sq16 = (phi0 - phi1) * 4096;
                if (sq16 > best_q16) best_q16 = sq16;
            }
        }
    }
    int32_t vmax = 0;
    if (w_deg1 > vmax) vmax = w_deg1;
    if (w_deg2 > vmax) vmax = w_deg2;
    return best_q16 - (vmax * 4096);
}

// ----------------------------------------------------------------------------
// Track 4A: Exact GF(2) Matrix-Multiplication Tensor Rank & Flip-Graph Engine
// ----------------------------------------------------------------------------

DEV uint32_t eval_tensor_err_lds(
    const HuntATensor256* tgt,
    uint32_t lid,
    const uint32_t* s_pool
) {
    uint32_t err = 0u;
    uint32_t dim_c = tgt->dim_c;
    #pragma clang loop unroll(disable)
    for (uint32_t c = 0u; c < dim_c; c++) {
        uint64_t alo = tgt->slice_lo[c];
        uint32_t ahi = tgt->slice_hi[c] & 0x1FFFFu;
        #pragma clang loop unroll(disable)
        for (uint32_t t = 0u; t < 24u; t++) {
            uint32_t tr = s_pool[t * 256u + lid];
            if ((tr & (1u << 27)) == 0u) continue;
            uint32_t w = (tr >> 18) & 0x1FFu;
            if (((w >> c) & 1u) == 0u) continue;
            uint32_t u = tr & 0x1FFu;
            uint64_t v = (uint64_t)((tr >> 9) & 0x1FFu);
            #pragma clang loop unroll(disable)
            for (uint32_t ai = 0u; ai < 9u; ai++) {
                if ((u >> ai) & 1u) {
                    uint32_t sh = ai * 9u;
                    if (sh < 64u) {
                        alo ^= (v << sh);
                        if (sh + 9u > 64u) {
                            ahi ^= (uint32_t)(v >> (64u - sh));
                        }
                    } else {
                        ahi ^= (uint32_t)(v << (sh - 64u));
                    }
                }
            }
        }
        err += (uint32_t)__builtin_popcountll(alo) + (uint32_t)__builtin_popcount(ahi & 0x1FFFFu);
    }
    return err;
}

DEV uint32_t count_active_triples_lds(uint32_t lid, const uint32_t* s_pool) {
    uint32_t cnt = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t t = 0u; t < 24u; t++) {
        if ((s_pool[t * 256u + lid] >> 27) & 1u) cnt++;
    }
    return cnt;
}

DEV uint64_t hash_triples_lds(uint32_t lid, const uint32_t* s_pool) {
    uint64_t h = 0x54454E534F5232ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t t = 0u; t < 24u; t++) {
        uint32_t tr = s_pool[t * 256u + lid];
        if ((tr >> 27) & 1u) {
            h ^= sm64_mix((uint64_t)(tr & 0x0FFFFFFFu));
        }
    }
    return h;
}

// Perform 1 exact GF(2) Kauers-Moosbauer flip-graph transition (with merge/reduction!)
// Always preserves exact bilinear tensor sum over GF(2)!
DEV uint32_t gf2_flip_and_reduce_step(
    uint32_t lid,
    uint32_t* s_pool,
    uint64_t& rng
) {
    uint64_t draw = sm64_next(rng);
    uint32_t start = mod_small((uint32_t)(draw & 255ULL), 24u);
    uint32_t mode_pref = (uint32_t)((draw >> 8) & 3u); // 0=u, 1=v, 2=w, 3=any

    // Find first active triple from `start`
    uint32_t idx_i = 24u;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 24u; k++) {
        uint32_t cand = start + k;
        if (cand >= 24u) cand -= 24u;
        if ((s_pool[cand * 256u + lid] >> 27) & 1u) {
            idx_i = cand;
            break;
        }
    }
    if (idx_i >= 24u) return 0u;

    uint32_t ti = s_pool[idx_i * 256u + lid];
    uint32_t ui = ti & 0x1FFu;
    uint32_t vi = (ti >> 9) & 0x1FFu;
    uint32_t wi = (ti >> 18) & 0x1FFu;

    // Search for a partner j != i sharing u, v, or w
    uint32_t j_start = mod_small((uint32_t)((draw >> 16) & 255ULL), 24u);
    uint32_t idx_j = 24u;
    uint32_t match_kind = 0u; // 1=u, 2=v, 3=w
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < 24u; k++) {
        uint32_t cand = j_start + k;
        if (cand >= 24u) cand -= 24u;
        if (cand == idx_i) continue;
        uint32_t tj = s_pool[cand * 256u + lid];
        if (((tj >> 27) & 1u) == 0u) continue;
        uint32_t uj = tj & 0x1FFu;
        uint32_t vj = (tj >> 9) & 0x1FFu;
        uint32_t wj = (tj >> 18) & 0x1FFu;
        if ((mode_pref == 0u || mode_pref == 3u) && ui == uj) {
            idx_j = cand; match_kind = 1u; break;
        }
        if ((mode_pref == 1u || mode_pref == 3u) && vi == vj) {
            idx_j = cand; match_kind = 2u; break;
        }
        if ((mode_pref == 2u || mode_pref == 3u) && wi == wj) {
            idx_j = cand; match_kind = 3u; break;
        }
    }

    // Fallback scan with any match_kind if preferred axis found nothing
    if (idx_j >= 24u && mode_pref < 3u) {
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < 24u; k++) {
            uint32_t cand = j_start + k;
            if (cand >= 24u) cand -= 24u;
            if (cand == idx_i) continue;
            uint32_t tj = s_pool[cand * 256u + lid];
            if (((tj >> 27) & 1u) == 0u) continue;
            uint32_t uj = tj & 0x1FFu;
            uint32_t vj = (tj >> 9) & 0x1FFu;
            uint32_t wj = (tj >> 18) & 0x1FFu;
            if (ui == uj) { idx_j = cand; match_kind = 1u; break; }
            if (vi == vj) { idx_j = cand; match_kind = 2u; break; }
            if (wi == wj) { idx_j = cand; match_kind = 3u; break; }
        }
    }

    if (idx_j < 24u) {
        uint32_t tj = s_pool[idx_j * 256u + lid];
        uint32_t uj = tj & 0x1FFu;
        uint32_t vj = (tj >> 9) & 0x1FFu;
        uint32_t wj = (tj >> 18) & 0x1FFu;

        if (match_kind == 1u) {
            // u_i == u_j: (u, vi, wi) + (u, vj, wj) = (u, vi^vj, wi) + (u, vj, wi^wj)
            if ((draw >> 24) & 1u) {
                vi ^= vj;
                wj ^= wi;
            } else {
                vj ^= vi;
                wi ^= wj;
            }
        } else if (match_kind == 2u) {
            // v_i == v_j: (ui, v, wi) + (uj, v, wj) = (ui^uj, v, wi) + (uj, v, wi^wj)
            if ((draw >> 24) & 1u) {
                ui ^= uj;
                wj ^= wi;
            } else {
                uj ^= ui;
                wi ^= wj;
            }
        } else {
            // w_i == w_j: (ui, vi, w) + (uj, vj, w) = (ui^uj, vi, w) + (uj, vi^vj, w)
            if ((draw >> 24) & 1u) {
                ui ^= uj;
                vj ^= vi;
            } else {
                uj ^= ui;
                vi ^= vj;
            }
        }

        uint32_t act_i = (ui != 0u && vi != 0u && wi != 0u) ? 1u : 0u;
        uint32_t act_j = (uj != 0u && vj != 0u && wj != 0u) ? 1u : 0u;
        s_pool[idx_i * 256u + lid] = act_i ? (ui | (vi << 9) | (wi << 18) | (1u << 27)) : 0u;
        s_pool[idx_j * 256u + lid] = act_j ? (uj | (vj << 9) | (wj << 18) | (1u << 27)) : 0u;

        // Immediate exact merge scan for idx_i and idx_j to harvest rank reductions!
        uint32_t reduced = (act_i == 0u || act_j == 0u) ? 1u : 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t pass = 0u; pass < 2u; pass++) {
            uint32_t m_idx = (pass == 0u) ? idx_i : idx_j;
            uint32_t tm = s_pool[m_idx * 256u + lid];
            if (((tm >> 27) & 1u) == 0u) continue;
            uint32_t um = tm & 0x1FFu;
            uint32_t vm = (tm >> 9) & 0x1FFu;
            uint32_t wm = (tm >> 18) & 0x1FFu;
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < 24u; k++) {
                if (k == m_idx) continue;
                uint32_t tk = s_pool[k * 256u + lid];
                if (((tk >> 27) & 1u) == 0u) continue;
                uint32_t uk = tk & 0x1FFu;
                uint32_t vk = (tk >> 9) & 0x1FFu;
                uint32_t wk = (tk >> 18) & 0x1FFu;
                if (um == uk && vm == vk) {
                    wk ^= wm;
                    s_pool[m_idx * 256u + lid] = 0u;
                    s_pool[k * 256u + lid] = (wk != 0u) ? (uk | (vk << 9) | (wk << 18) | (1u << 27)) : 0u;
                    reduced = 1u;
                    break;
                } else if (um == uk && wm == wk) {
                    vk ^= vm;
                    s_pool[m_idx * 256u + lid] = 0u;
                    s_pool[k * 256u + lid] = (vk != 0u) ? (uk | (vk << 9) | (wk << 18) | (1u << 27)) : 0u;
                    reduced = 1u;
                    break;
                } else if (vm == vk && wm == wk) {
                    uk ^= um;
                    s_pool[m_idx * 256u + lid] = 0u;
                    s_pool[k * 256u + lid] = (uk != 0u) ? (uk | (vk << 9) | (wk << 18) | (1u << 27)) : 0u;
                    reduced = 1u;
                    break;
                }
            }
        }
        return reduced;
    }

    // No shared factor found: if there is a free slot and ui has >= 2 bits, split to open flip paths
    if (((draw >> 28) & 7u) == 0u && __builtin_popcount(ui) >= 2) {
        uint32_t free_idx = 24u;
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < 24u; k++) {
            if (((s_pool[k * 256u + lid] >> 27) & 1u) == 0u) {
                free_idx = k;
                break;
            }
        }
        if (free_idx < 24u) {
            uint32_t low_bit = ui & (0u - ui);
            uint32_t rem_u = ui ^ low_bit;
            if (rem_u != 0u) {
                s_pool[idx_i * 256u + lid] = rem_u | (vi << 9) | (wi << 18) | (1u << 27);
                s_pool[free_idx * 256u + lid] = low_bit | (vi << 9) | (wi << 18) | (1u << 27);
            }
        }
    }
    return 0u;
}

// ----------------------------------------------------------------------------
// Track 4B: Exact 64-Bit ANF / Influence / Derivative Flatness RR97 Probe
// ----------------------------------------------------------------------------

DEV uint64_t anf_transform_6(uint64_t tt) {
    tt ^= (tt & 0x5555555555555555ULL) << 1;
    tt ^= (tt & 0x3333333333333333ULL) << 2;
    tt ^= (tt & 0x0F0F0F0F0F0F0F0FULL) << 4;
    tt ^= (tt & 0x00FF00FF00FF00FFULL) << 8;
    tt ^= (tt & 0x0000FFFF0000FFFFULL) << 16;
    tt ^= (tt & 0x00000000FFFFFFFFULL) << 32;
    return tt;
}

// Evaluate parameterized non-naturalness candidate predicate P(theta, tt) -> 0 or 1
DEV uint32_t eval_rr97_pred(uint64_t theta, uint64_t tt) {
    uint64_t anf = anf_transform_6(tt);

    // Exact degree-mask constants for 6-var ANF
    static constexpr uint64_t DEG_GE4_MASK = 0xFEE8E880E8808000ULL;
    static constexpr uint64_t DEG_GE5_MASK = 0xE880800080000000ULL;
    static constexpr uint64_t DEG_EQ6_MASK = 0x8000000000000000ULL;

    uint32_t min_deg      = (uint32_t)(theta & 7u);          // 2..6
    uint32_t min_hi_wt    = (uint32_t)((theta >> 3) & 63u);  // 0..22
    uint32_t min_inf2     = (uint32_t)((theta >> 9) & 127u); // tot_inf >> 1
    uint32_t max_dbias    = (uint32_t)((theta >> 16) & 63u); // max |pop(tt^shift)-32|
    uint32_t min_anf_wt   = (uint32_t)((theta >> 22) & 63u);
    uint32_t clause_mask  = (uint32_t)((theta >> 28) & 15u);
    uint32_t max_deg      = (uint32_t)((theta >> 32) & 7u);  // 3..6
    uint32_t min_wt_lo    = (uint32_t)((theta >> 36) & 63u); // Hamming weight band lo
    uint32_t max_wt_hi    = (uint32_t)((theta >> 42) & 63u); // Hamming weight band hi

    uint32_t deg = 0u;
    if (anf & DEG_EQ6_MASK) deg = 6u;
    else if (anf & DEG_GE5_MASK) deg = 5u;
    else if (anf & DEG_GE4_MASK) deg = 4u;
    else if (anf & 0xFFFEFEE8FEE8E880ULL) deg = 3u;
    else if (anf & 0xFFFFFFFEFFFEFEE8ULL) deg = 2u;
    else if (anf & 0xFFFFFFFFFFFFFFFEULL) deg = 1u;

    if (deg < min_deg || deg > max_deg) return 0u;

    uint32_t wt = (uint32_t)__builtin_popcountll(tt);
    if (wt < min_wt_lo || wt > max_wt_hi) return 0u;

    if (clause_mask & 1u) {
        uint32_t hi_wt = (uint32_t)__builtin_popcountll(anf & DEG_GE4_MASK);
        if (hi_wt < min_hi_wt) return 0u;
    }
    if (clause_mask & 2u) {
        uint32_t awt = (uint32_t)__builtin_popcountll(anf);
        if (awt < min_anf_wt) return 0u;
    }

    // Compute exact 6-var directional derivatives sequentially (minimal VGPR footprint!)
    uint32_t tot_inf = 0u;
    uint32_t mb = 0u;
    if (clause_mask & 12u) {
        uint64_t sh;
        uint32_t ii, bi;
        sh = ((tt & 0x5555555555555555ULL) << 1) | ((tt >> 1) & 0x5555555555555555ULL);
        ii = (uint32_t)__builtin_popcountll(tt ^ sh); tot_inf += ii; bi = (ii >= 32u) ? (ii - 32u) : (32u - ii); if (bi > mb) mb = bi;
        sh = ((tt & 0x3333333333333333ULL) << 2) | ((tt >> 2) & 0x3333333333333333ULL);
        ii = (uint32_t)__builtin_popcountll(tt ^ sh); tot_inf += ii; bi = (ii >= 32u) ? (ii - 32u) : (32u - ii); if (bi > mb) mb = bi;
        sh = ((tt & 0x0F0F0F0F0F0F0F0FULL) << 4) | ((tt >> 4) & 0x0F0F0F0F0F0F0F0FULL);
        ii = (uint32_t)__builtin_popcountll(tt ^ sh); tot_inf += ii; bi = (ii >= 32u) ? (ii - 32u) : (32u - ii); if (bi > mb) mb = bi;
        sh = ((tt & 0x00FF00FF00FF00FFULL) << 8) | ((tt >> 8) & 0x00FF00FF00FF00FFULL);
        ii = (uint32_t)__builtin_popcountll(tt ^ sh); tot_inf += ii; bi = (ii >= 32u) ? (ii - 32u) : (32u - ii); if (bi > mb) mb = bi;
        sh = ((tt & 0x0000FFFF0000FFFFULL) << 16) | ((tt >> 16) & 0x0000FFFF0000FFFFULL);
        ii = (uint32_t)__builtin_popcountll(tt ^ sh); tot_inf += ii; bi = (ii >= 32u) ? (ii - 32u) : (32u - ii); if (bi > mb) mb = bi;
        sh = (tt << 32) | (tt >> 32);
        ii = (uint32_t)__builtin_popcountll(tt ^ sh); tot_inf += ii; bi = (ii >= 32u) ? (ii - 32u) : (32u - ii); if (bi > mb) mb = bi;

        if ((clause_mask & 4u) && ((tot_inf >> 1) < min_inf2)) return 0u;
        if ((clause_mask & 8u) && (mb > max_dbias)) return 0u;
    }
    return 1u;
}

DEV uint64_t sanitize_rr97_theta(uint64_t raw) {
    uint32_t min_deg = 2u + mod_small((uint32_t)(raw & 255ULL), 5u);       // 2..6
    uint32_t max_deg = min_deg + mod_small((uint32_t)((raw >> 32) & 255ULL), 7u - min_deg);
    uint32_t min_hi  = mod_small((uint32_t)((raw >> 3) & 255ULL), 20u);    // 0..19
    uint32_t min_inf = 64u + ((uint32_t)((raw >> 9) & 63u));               // 64..127 (tot_inf 128..254)
    uint32_t max_db  = 4u + mod_small((uint32_t)((raw >> 16) & 255ULL), 25u); // 4..28
    uint32_t min_awt = 12u + mod_small((uint32_t)((raw >> 22) & 255ULL), 32u); // 12..43
    uint32_t cmask   = ((uint32_t)((raw >> 28) & 15u)) | 5u;               // at least 2 clauses active
    uint32_t wt_lo   = 16u + ((uint32_t)((raw >> 36) & 15u));              // 16..31
    uint32_t wt_hi   = 32u + ((uint32_t)((raw >> 42) & 15u));              // 32..47
    return (uint64_t)min_deg
         | ((uint64_t)min_hi  << 3)
         | ((uint64_t)min_inf << 9)
         | ((uint64_t)max_db  << 16)
         | ((uint64_t)min_awt << 22)
         | ((uint64_t)cmask   << 28)
         | ((uint64_t)max_deg << 32)
         | ((uint64_t)wt_lo   << 36)
         | ((uint64_t)wt_hi   << 42);
}

// ----------------------------------------------------------------------------
// Safe CAS-Capped Record Slot Allocation & Block-Wide LDS Reduction
// ----------------------------------------------------------------------------

DEV uint32_t claim_out_slot(uint64_t* counter, uint32_t max_out) {
    uint64_t old = __atomic_load_n(counter, __ATOMIC_RELAXED);
    while (old < (uint64_t)max_out) {
        if (__atomic_compare_exchange_n(counter, &old, old + 1ULL, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
            return (uint32_t)old;
        }
    }
    return 0xFFFFFFFFu;
}

DEV void reduce_block_stats(
    uint32_t lid,
    uint32_t bsz,
    uint32_t* s_pool,
    uint64_t l_evals,
    uint64_t l_hits,
    uint64_t l_xlo,
    uint64_t l_xhi,
    uint64_t l_ma,
    uint64_t l_mb,
    uint64_t l_err,
    R2BatchStats* stats
) {
    // Reuse s_pool[0..13] (14 x 256 x 4 = 14,336 B) as 7 x 256 uint64_t arrays!
    __builtin_amdgcn_s_barrier();
    s_pool[0u * 256u + lid] = (uint32_t)(l_evals & 0xFFFFFFFFULL);
    s_pool[1u * 256u + lid] = (uint32_t)(l_evals >> 32);
    s_pool[2u * 256u + lid] = (uint32_t)(l_hits & 0xFFFFFFFFULL);
    s_pool[3u * 256u + lid] = (uint32_t)(l_hits >> 32);
    s_pool[4u * 256u + lid] = (uint32_t)(l_xlo & 0xFFFFFFFFULL);
    s_pool[5u * 256u + lid] = (uint32_t)(l_xlo >> 32);
    s_pool[6u * 256u + lid] = (uint32_t)(l_xhi & 0xFFFFFFFFULL);
    s_pool[7u * 256u + lid] = (uint32_t)(l_xhi >> 32);
    s_pool[8u * 256u + lid] = (uint32_t)(l_ma & 0xFFFFFFFFULL);
    s_pool[9u * 256u + lid] = (uint32_t)(l_ma >> 32);
    s_pool[10u * 256u + lid] = (uint32_t)(l_mb & 0xFFFFFFFFULL);
    s_pool[11u * 256u + lid] = (uint32_t)(l_mb >> 32);
    s_pool[12u * 256u + lid] = (uint32_t)(l_err & 0xFFFFFFFFULL);
    s_pool[13u * 256u + lid] = (uint32_t)(l_err >> 32);
    __builtin_amdgcn_s_barrier();

    if (lid == 0u) {
        uint64_t sum_ev = 0ULL, sum_ht = 0ULL, xor_lo = 0ULL, xor_hi = 0ULL;
        uint64_t max_a = 0ULL, max_b = 0ULL, max_err = 0ULL;
        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < bsz; i++) {
            uint64_t ev = (uint64_t)s_pool[0u * 256u + i] | ((uint64_t)s_pool[1u * 256u + i] << 32);
            uint64_t ht = (uint64_t)s_pool[2u * 256u + i] | ((uint64_t)s_pool[3u * 256u + i] << 32);
            uint64_t xl = (uint64_t)s_pool[4u * 256u + i] | ((uint64_t)s_pool[5u * 256u + i] << 32);
            uint64_t xh = (uint64_t)s_pool[6u * 256u + i] | ((uint64_t)s_pool[7u * 256u + i] << 32);
            uint64_t ma = (uint64_t)s_pool[8u * 256u + i] | ((uint64_t)s_pool[9u * 256u + i] << 32);
            uint64_t mb = (uint64_t)s_pool[10u * 256u + i] | ((uint64_t)s_pool[11u * 256u + i] << 32);
            uint64_t er = (uint64_t)s_pool[12u * 256u + i] | ((uint64_t)s_pool[13u * 256u + i] << 32);
            sum_ev += ev;
            sum_ht += ht;
            xor_lo ^= xl;
            xor_hi ^= xh;
            if (ma > max_a) max_a = ma;
            if (mb > max_b) max_b = mb;
            if (er > max_err) max_err = er;
        }
        if (sum_ev) __atomic_fetch_add(&stats->evals_completed, sum_ev, __ATOMIC_RELAXED);
        if (sum_ht) __atomic_fetch_add(&stats->hits_total, sum_ht, __ATOMIC_RELAXED);
        if (xor_lo) __atomic_fetch_xor(&stats->digest_xor_lo, xor_lo, __ATOMIC_RELAXED);
        if (xor_hi) __atomic_fetch_xor(&stats->digest_xor_hi, xor_hi, __ATOMIC_RELAXED);
        if (max_a)  __atomic_fetch_max(&stats->metric_a, max_a, __ATOMIC_RELAXED);
        if (max_b)  __atomic_fetch_max(&stats->metric_b, max_b, __ATOMIC_RELAXED);
        if (max_err) __atomic_fetch_max(&stats->error_code, max_err, __ATOMIC_RELAXED);
    }
}

DEV uint64_t validate_cfg_and_const(
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg
) {
    if (cfg->abi_magic != R2_ABI_MAGIC) return R2_ERR_BAD_MAGIC;
    if (cfg->hunt_id != R2_HUNT_ID_PVSNP) return R2_ERR_BAD_HUNT_ID;
    if (cfg->arena_bytes < 512ULL) return R2_ERR_BAD_ARENA;
    if (cfg->block_threads == 0u || cfg->block_threads > 256u) return R2_ERR_BAD_BLOCK;
    if (const_buf == nullptr || cfg->const_bytes < HUNT_A_CONST_TOTAL_BYTES) return R2_ERR_BAD_CONST;
    const HuntAConstBuf* cb = reinterpret_cast<const HuntAConstBuf*>(const_buf);
    if (cb->hdr.magic != HUNT_A_CONST_MAGIC || cb->hdr.version != HUNT_A_CONST_VERSION) {
        return R2_ERR_BAD_CONST;
    }
    return 0ULL;
}

// ============================================================================
// Kernel 1: r2_init_state — Deterministic Persistent Arena Initialization
// ============================================================================

KERNEL void r2_init_state(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats
) {
    SHARED uint32_t s_pool[30u * 256u];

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

    const HuntAConstBuf* cb = reinterpret_cast<const HuntAConstBuf*>(const_buf);
    R2ArenaSlotA* arena = reinterpret_cast<R2ArenaSlotA*>(state_arena);
    uint64_t num_slots = cfg->arena_bytes >> 7;
    uint64_t tid = (uint64_t)wgid * (uint64_t)bsz + (uint64_t)lid;
    uint64_t stride = (uint64_t)cfg->grid_blocks * (uint64_t)bsz;

    uint64_t l_evals = 0ULL;
    uint64_t l_xlo = 0ULL;
    uint64_t l_xhi = 0ULL;
    uint64_t l_ma = 0ULL;
    uint64_t l_mb = 0ULL;

    #pragma clang loop unroll(disable)
    for (uint64_t s = tid; s < num_slots; s += stride) {
        uint64_t rng = bb3_sg3_rng_seed(cfg->seed_u64, 0ULL, 1ULL, s);
        uint32_t kind_idx = (uint32_t)(s & 3ULL);

        R2ArenaSlotA* slot = &arena[s];
        uint32_t meta0 = kind_idx;
        uint32_t meta1 = 0u;
        uint64_t best_sig = 0ULL;
        uint64_t extra = 0ULL;

        if (kind_idx == 0u) {
            // kind_id = 1: B2 n=6, 24 gates
            uint32_t tidx = (uint32_t)((s >> 2) & 15ULL);
            uint32_t ng = 24u;
            #pragma clang loop unroll(disable)
            for (uint32_t g = 0u; g < ng; g++) {
                uint32_t pk = gen_random_gate(6u, g, 0u, sm64_next(rng));
                lds_set_u16(0u, g, pk, lid, s_pool);
            }
            uint64_t tt = eval_circuit_tt64_lds(ng, lid, s_pool);
            uint64_t tgt = cb->k1[tidx].tt;
            uint32_t hp = (uint32_t)__builtin_popcountll(tt ^ tgt);
            uint32_t hn = (uint32_t)__builtin_popcountll((~tt) ^ tgt);
            uint32_t hmin = (hn < hp) ? hn : hp;
            uint32_t ag = count_active_gates_lds(6u, ng, lid, s_pool);
            uint32_t energy = (hmin << 6) + ag;

            #pragma clang loop unroll(disable)
            for (uint32_t w = 0u; w < 12u; w++) {
                uint32_t v = s_pool[w * 256u + lid];
                slot->words[w] = v;
                slot->words[12u + w] = v;
            }
            meta0 = kind_idx | (tidx << 2) | (ng << 6) | (6u << 12) | ((hmin & 255u) << 16) | ((ag & 63u) << 24);
            meta1 = (energy & 0xFFFFu);
            best_sig = sm64_mix(tt ^ ((uint64_t)ag << 32) ^ (uint64_t)tidx);
            extra = (hn < hp) ? 1ULL : 0ULL;
        } else if (kind_idx == 1u) {
            // kind_id = 2: U2 n=6, 28 gates
            uint32_t tidx = (uint32_t)((s >> 2) & 15ULL);
            uint32_t ng = 28u;
            #pragma clang loop unroll(disable)
            for (uint32_t g = 0u; g < ng; g++) {
                uint32_t pk = gen_random_gate(6u, g, 1u, sm64_next(rng));
                lds_set_u16(0u, g, pk, lid, s_pool);
            }
            uint64_t tt = eval_circuit_tt64_lds(ng, lid, s_pool);
            uint64_t tgt = cb->k2[tidx].tt;
            uint32_t hp = (uint32_t)__builtin_popcountll(tt ^ tgt);
            uint32_t hn = (uint32_t)__builtin_popcountll((~tt) ^ tgt);
            uint32_t hmin = (hn < hp) ? hn : hp;
            uint32_t ag = count_active_gates_lds(6u, ng, lid, s_pool);
            uint32_t energy = (hmin << 6) + ag;

            #pragma clang loop unroll(disable)
            for (uint32_t w = 0u; w < 14u; w++) {
                slot->words[w] = s_pool[w * 256u + lid];
            }
            #pragma clang loop unroll(disable)
            for (uint32_t w = 14u; w < 24u; w++) {
                slot->words[w] = 0u;
            }
            meta0 = kind_idx | (tidx << 2) | (ng << 6) | (6u << 12) | ((hmin & 255u) << 16) | ((ag & 63u) << 24);
            meta1 = (energy & 0xFFFFu);
            best_sig = sm64_mix(tt ^ ((uint64_t)ag << 32) ^ ((uint64_t)tidx << 8));
            extra = (hn < hp) ? 1ULL : 0ULL;
        } else if (kind_idx == 2u) {
            // kind_id = 3: Sub-mode 3A (n=7/8 circuits) & 3B (GE potential tuple miner)
            uint32_t sub = (uint32_t)((s >> 2) & 1ULL);
            if (sub == 0u) {
                uint32_t tidx = (uint32_t)((s >> 3) & 15ULL);
                uint32_t nv = cb->k3[tidx].n_vars;
                uint32_t bid = cb->k3[tidx].basis_id;
                uint32_t ng = 28u;
                #pragma clang loop unroll(disable)
                for (uint32_t g = 0u; g < ng; g++) {
                    uint32_t pk = gen_random_gate(nv, g, bid, sm64_next(rng));
                    lds_set_u16(0u, g, pk, lid, s_pool);
                }
                uint32_t n_chunks = (nv == 8u) ? 16u : 8u;
                uint32_t hp = 0u;
                uint64_t sig_acc = 0x4B333AULL ^ (uint64_t)tidx;
                #pragma clang loop unroll(disable)
                for (uint32_t c = 0u; c < n_chunks; c++) {
                    uint32_t cv = eval_circuit_chunk16_lds(nv, ng, c, lid, s_pool);
                    uint32_t tw = (uint32_t)((cb->k3[tidx].tt[c >> 2] >> ((c & 3u) << 4)) & 0xFFFFu);
                    hp += (uint32_t)__builtin_popcount((cv ^ tw) & 0xFFFFu);
                    sig_acc ^= sm64_mix(((uint64_t)cv << 16) | (uint64_t)c);
                }
                uint32_t total_bits = (nv == 8u) ? 256u : 128u;
                uint32_t hn = total_bits - hp;
                uint32_t hmin = (hn < hp) ? hn : hp;
                uint32_t ag = count_active_gates_lds(nv, ng, lid, s_pool);
                uint32_t energy = (hmin << 6) + ag;

                #pragma clang loop unroll(disable)
                for (uint32_t w = 0u; w < 14u; w++) {
                    slot->words[w] = s_pool[w * 256u + lid];
                }
                #pragma clang loop unroll(disable)
                for (uint32_t w = 14u; w < 24u; w++) {
                    slot->words[w] = 0u;
                }
                uint32_t h_clamp = (hmin > 255u) ? 255u : hmin;
                meta0 = kind_idx | (tidx << 2) | (ng << 6) | (nv << 12) | (h_clamp << 16) | ((ag & 63u) << 24);
                meta1 = (energy & 0xFFFFu);
                best_sig = sig_acc;
                extra = ((uint64_t)bid << 1) | ((hn < hp) ? 1ULL : 0ULL);
            } else {
                // Sub-mode 3B: Sound amortized GE potential weights (w_g=16, w_d1/w_d2 in [-16,16], w_xor/w_bn in [-12,0], w_xor+w_bn>=-15)
                uint32_t bid = (uint32_t)((s >> 3) & 1ULL);
                uint64_t d0 = sm64_next(rng);
                int32_t wd1 = (int32_t)mod_small((uint32_t)(d0 & 255ULL), 33u) - 16;
                int32_t wd2 = (int32_t)mod_small((uint32_t)((d0 >> 8) & 255ULL), 33u) - 16;
                int32_t wxr = (bid == 1u) ? 0 : (0 - (int32_t)mod_small((uint32_t)((d0 >> 16) & 255ULL), 13u));
                int32_t wbn = 0 - (int32_t)mod_small((uint32_t)((d0 >> 24) & 255ULL), 13u);
                if (wxr + wbn < -15) wbn = -15 - wxr;
                extra = ((uint64_t)((uint16_t)wd1))
                      | ((uint64_t)((uint16_t)wd2) << 16)
                      | ((uint64_t)((uint16_t)wxr) << 32)
                      | ((uint64_t)((uint16_t)wbn) << 48);
                #pragma clang loop unroll(disable)
                for (uint32_t w = 0u; w < 24u; w++) {
                    slot->words[w] = 0u;
                }
                meta0 = kind_idx | (bid << 2) | (0u << 6) | (15u << 12); // aux_sub=15 marks 3B!
                meta1 = 0u;
                best_sig = sm64_mix(extra ^ 0x4745504F54ULL);
            }
        } else {
            // kind_id = 4: Sub-mode 4A (GF(2) Tensor Flip-Graph) & 4B (RR97 Non-Natural Probe)
            uint32_t sub = (uint32_t)((s >> 2) & 1ULL);
            if (sub == 0u) {
                uint32_t tidx = (uint32_t)((s >> 3) & 7ULL);
                const HuntATensor256* tgt = &cb->k4[tidx];
                #pragma clang loop unroll(disable)
                for (uint32_t t = 0u; t < 24u; t++) {
                    s_pool[t * 256u + lid] = tgt->seed_triples[t];
                }
                // 4 diversifying exact GF(2) flip-graph moves
                #pragma clang loop unroll(disable)
                for (uint32_t k = 0u; k < 4u; k++) {
                    gf2_flip_and_reduce_step(lid, s_pool, rng);
                }
                uint32_t rk = count_active_triples_lds(lid, s_pool);
                #pragma clang loop unroll(disable)
                for (uint32_t t = 0u; t < 24u; t++) {
                    slot->words[t] = s_pool[t * 256u + lid];
                }
                meta0 = kind_idx | (tidx << 2) | ((rk & 63u) << 6) | (0u << 12) | (0u << 16) | ((rk & 63u) << 24);
                meta1 = (rk & 0xFFFFu);
                best_sig = hash_triples_lds(lid, s_pool);
                extra = (uint64_t)tgt->seed_rank;
            } else {
                uint64_t theta = sanitize_rr97_theta(sm64_next(rng));
                #pragma clang loop unroll(disable)
                for (uint32_t w = 0u; w < 24u; w++) {
                    slot->words[w] = 0u;
                }
                meta0 = kind_idx | (0u << 2) | (0u << 6) | (15u << 12); // aux_sub=15 marks 4B!
                meta1 = 0u;
                best_sig = sm64_mix(theta ^ 0x52523937ULL);
                extra = theta;
            }
        }

        slot->rng_state = rng;
        slot->meta0 = meta0;
        slot->meta1 = meta1;
        slot->best_sig = best_sig;
        slot->extra = extra;

        l_evals += 1ULL;
        l_xlo ^= best_sig;
        l_xhi ^= sm64_mix(rng ^ s);
    }

    reduce_block_stats(lid, bsz, s_pool, l_evals, 0ULL, l_xlo, l_xhi, l_ma, l_mb, 0ULL, stats);
}

// ============================================================================
// Track Step Helpers (NOINLINE_DEV keeps register live ranges separate -> <= 96 VGPRs!)
// ============================================================================

struct StepResult {
    uint64_t evals;
    uint64_t hits;
    uint64_t xlo;
    uint64_t xhi;
    uint64_t metric_a;
    uint64_t metric_b;
    uint64_t err_code;
};

NOINLINE_DEV StepResult step_track1_b2(
    R2ArenaSlotA* slot,
    const HuntAConstBuf* cb,
    const R2DispatchConfig* cfg,
    uint64_t slot_idx,
    uint32_t lid,
    uint32_t* s_pool,
    R2BatchStats* stats,
    R2CandidateRecord* out_records
) {
    StepResult res = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    uint64_t rng = sm64_mix(slot->rng_state ^ (cfg->batch_seq + 1ULL));
    uint32_t meta0 = slot->meta0;
    uint32_t tidx = (meta0 >> 2) & 15u;
    uint32_t ng = 24u;
    uint32_t best_h = (meta0 >> 16) & 255u;
    uint32_t best_g = (meta0 >> 24) & 63u;
    uint32_t cur_e = slot->meta1 & 0xFFFFu;
    uint64_t best_sig = slot->best_sig;
    uint64_t tgt = cb->k1[tidx].tt;
    uint32_t rec_gates = cb->k1[tidx].record_gates;

    #pragma clang loop unroll(disable)
    for (uint32_t w = 0u; w < 12u; w++) {
        s_pool[w * 256u + lid] = slot->words[w];
    }

    uint32_t emit_flag = 0u;
    uint32_t emit_h = 255u;
    uint32_t emit_g = 63u;
    uint32_t emit_neg = 0u;
    uint64_t emit_tt = 0ULL;
    uint64_t emit_sig = 0ULL;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < cfg->inner_iters; it++) {
        uint64_t d = sm64_next(rng);
        uint32_t do_xover = ((d & 3ULL) == 0ULL) ? 1u : 0u;
        uint32_t g0 = mod_small((uint32_t)((d >> 8) & 255ULL), ng);
        uint32_t old_g0 = lds_get_u16(0u, g0, lid, s_pool);
        uint32_t g1 = g0;
        uint32_t old_g1 = old_g0;

        if (do_xover) {
            uint32_t ew0 = slot->words[12u + (g0 >> 1)];
            uint32_t eg0 = (ew0 >> ((g0 & 1u) << 4)) & 0xFFFFu;
            lds_set_u16(0u, g0, eg0, lid, s_pool);
            g1 = (g0 + 1u < ng) ? (g0 + 1u) : 0u;
            old_g1 = lds_get_u16(0u, g1, lid, s_pool);
            uint32_t ew1 = slot->words[12u + (g1 >> 1)];
            uint32_t eg1 = (ew1 >> ((g1 & 1u) << 4)) & 0xFFFFu;
            lds_set_u16(0u, g1, eg1, lid, s_pool);
        } else {
            uint32_t new_pk = old_g0;
            if ((d >> 16) & 1ULL) {
                uint32_t new_op = pick_b2_op((uint32_t)((d >> 24) & 255ULL));
                new_pk = (old_g0 & 0xFFF0u) | new_op;
            } else {
                new_pk = gen_random_gate(6u, g0, 0u, sm64_next(rng));
            }
            lds_set_u16(0u, g0, new_pk, lid, s_pool);
        }

        uint64_t tt = eval_circuit_tt64_lds(ng, lid, s_pool);
        uint32_t hp = (uint32_t)__builtin_popcountll(tt ^ tgt);
        uint32_t hn = (uint32_t)__builtin_popcountll((~tt) ^ tgt);
        uint32_t neg = (hn < hp) ? 1u : 0u;
        uint32_t hmin = neg ? hn : hp;
        uint32_t ag = count_active_gates_lds(6u, ng, lid, s_pool);
        uint32_t new_e = (hmin << 6) + ag;

        uint32_t phase = it & 63u;
        uint32_t temp = (phase < 40u) ? (40u - phase) : 1u;
        uint32_t accept = 0u;
        if (new_e <= cur_e) {
            accept = 1u;
        } else if ((new_e - cur_e) <= (temp << 3) && (((uint32_t)((d >> 48) & 255ULL)) < (temp << 2))) {
            accept = 1u;
        }

        if (accept) {
            cur_e = new_e;
            if (hmin < best_h || (hmin == best_h && ag < best_g)) {
                best_h = hmin;
                best_g = ag;
                best_sig = sm64_mix(tt ^ ((uint64_t)ag << 32) ^ (uint64_t)tidx);
                #pragma clang loop unroll(disable)
                for (uint32_t w = 0u; w < 12u; w++) {
                    slot->words[12u + w] = s_pool[w * 256u + lid];
                }
                if ((hmin == 0u && ag <= rec_gates) || (hmin <= 1u && ag <= 14u && tidx >= 5u && tidx <= 8u) || emit_flag != 0u) {
                    emit_flag = 1u;
                    emit_h = hmin;
                    emit_g = ag;
                    emit_neg = neg;
                    emit_tt = tt;
                    emit_sig = best_sig;
                    res.hits += 1ULL;
                }
            }
        } else {
            lds_set_u16(0u, g0, old_g0, lid, s_pool);
            if (do_xover) {
                lds_set_u16(0u, g1, old_g1, lid, s_pool);
            }
        }
        res.evals += 1ULL;
    }

    #pragma clang loop unroll(disable)
    for (uint32_t w = 0u; w < 12u; w++) {
        slot->words[w] = s_pool[w * 256u + lid];
    }
    slot->rng_state = rng;
    slot->meta0 = (meta0 & 0x0000FFFFu) | ((best_h & 255u) << 16) | ((best_g & 63u) << 24);
    slot->meta1 = (cur_e & 0xFFFFu);
    slot->best_sig = best_sig;

    uint64_t score = (best_h == 0u)
        ? ((((uint64_t)(64u - best_g)) << 16) | (1ULL << 15) | (uint64_t)tidx)
        : ((((uint64_t)(64u - (best_h > 63u ? 63u : best_h))) << 12) | ((uint64_t)(32u - (best_g > 31u ? 31u : best_g)) << 4));
    res.metric_a = score;
    res.metric_b = (best_h == 0u) ? ((uint64_t)(64u - best_g) << 32) : 0ULL;
    res.xlo = best_sig ^ ((uint64_t)cur_e << 40);
    res.xhi = sm64_mix(rng ^ slot_idx);

    if (emit_flag && out_records != nullptr && cfg->max_out_records > 0u) {
        uint32_t os = claim_out_slot(&stats->records_emitted, cfg->max_out_records);
        if (os < cfg->max_out_records) {
            uint64_t escore = (emit_h == 0u)
                ? ((((uint64_t)(64u - emit_g)) << 16) | (1ULL << 15) | (uint64_t)tidx)
                : ((((uint64_t)(64u - (emit_h > 63u ? 63u : emit_h))) << 12) | ((uint64_t)(32u - (emit_g > 31u ? 31u : emit_g)) << 4));
            R2CandidateRecord* r = &out_records[os];
            r->seed_u64 = cfg->seed_u64;
            r->batch_seq = cfg->batch_seq;
            r->work_id = slot_idx;
            r->hunt_id = R2_HUNT_ID_PVSNP;
            r->kind_id = 1u;
            r->score_q16 = (int64_t)escore;
            r->secondary_metric = ((int64_t)emit_h << 32) | (int64_t)emit_g;
            r->sig_lo = emit_sig;
            r->sig_hi = emit_tt;
            r->payload_u64[0] = (uint64_t)tidx | (6ULL << 8) | (0ULL << 16) | ((uint64_t)ng << 24)
                              | ((uint64_t)emit_g << 32) | ((uint64_t)emit_h << 40) | ((uint64_t)emit_neg << 48);
            r->payload_u64[1] = tgt;
            r->payload_u64[2] = emit_tt;
            r->payload_u64[3] = (uint64_t)rec_gates;
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < 6u; i++) {
                uint64_t lo = (uint64_t)slot->words[12u + 2u * i];
                uint64_t hi = (uint64_t)slot->words[12u + 2u * i + 1u];
                r->payload_u64[4u + i] = lo | (hi << 32);
            }
            #pragma clang loop unroll(disable)
            for (uint32_t i = 10u; i < R2_PAYLOAD_U64_COUNT; i++) {
                r->payload_u64[i] = 0ULL;
            }
        }
    }
    return res;
}

NOINLINE_DEV StepResult step_track2_u2(
    R2ArenaSlotA* slot,
    const HuntAConstBuf* cb,
    const R2DispatchConfig* cfg,
    uint64_t slot_idx,
    uint32_t lid,
    uint32_t* s_pool,
    R2BatchStats* stats,
    R2CandidateRecord* out_records
) {
    StepResult res = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    uint64_t rng = sm64_mix(slot->rng_state ^ (cfg->batch_seq + 1ULL));
    uint32_t meta0 = slot->meta0;
    uint32_t tidx = (meta0 >> 2) & 15u;
    uint32_t ng = 28u;
    uint32_t best_h = (meta0 >> 16) & 255u;
    uint32_t best_g = (meta0 >> 24) & 63u;
    uint32_t cur_e = slot->meta1 & 0xFFFFu;
    uint64_t best_sig = slot->best_sig;
    uint64_t tgt = cb->k2[tidx].tt;
    uint32_t rec_gates = cb->k2[tidx].record_gates;

    #pragma clang loop unroll(disable)
    for (uint32_t w = 0u; w < 14u; w++) {
        s_pool[w * 256u + lid] = slot->words[w];
    }

    uint32_t emit_flag = 0u;
    uint32_t emit_g = 63u;
    uint32_t emit_neg = 0u;
    uint32_t emit_e1 = 0u;
    uint64_t emit_tt = 0ULL;
    uint64_t emit_sig = 0ULL;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < cfg->inner_iters; it++) {
        uint64_t d = sm64_next(rng);
        uint32_t g0 = mod_small((uint32_t)(d & 255ULL), ng);
        uint32_t old_g0 = lds_get_u16(0u, g0, lid, s_pool);
        uint32_t new_pk = old_g0;
        uint32_t mode = (uint32_t)((d >> 8) & 3ULL);
        if (mode == 0u) {
            // Mutate op strictly inside U2
            new_pk = (old_g0 & 0xFFF0u) | pick_u2_op((uint32_t)((d >> 16) & 255ULL));
        } else if (mode == 1u && g0 > 0u) {
            // Wire-bundle shared-pair move: reuse (u,v) of an earlier gate with a fresh U2 op!
            uint32_t src_g = mod_small((uint32_t)((d >> 16) & 255ULL), g0);
            uint32_t spk = lds_get_u16(0u, src_g, lid, s_pool);
            new_pk = (spk & 0xFFF0u) | pick_u2_op((uint32_t)((d >> 24) & 255ULL));
        } else {
            new_pk = gen_random_gate(6u, g0, 1u, sm64_next(rng));
        }
        lds_set_u16(0u, g0, new_pk, lid, s_pool);

        uint64_t tt = eval_circuit_tt64_lds(ng, lid, s_pool);
        uint32_t hp = (uint32_t)__builtin_popcountll(tt ^ tgt);
        uint32_t hn = (uint32_t)__builtin_popcountll((~tt) ^ tgt);
        uint32_t neg = (hn < hp) ? 1u : 0u;
        uint32_t hmin = neg ? hn : hp;
        uint32_t ag = count_active_gates_lds(6u, ng, lid, s_pool);
        uint32_t new_e = (hmin << 6) + ag;

        uint32_t phase = it & 63u;
        uint32_t temp = (phase < 40u) ? (40u - phase) : 1u;
        uint32_t accept = 0u;
        if (new_e <= cur_e) {
            accept = 1u;
        } else if ((new_e - cur_e) <= (temp << 3) && (((uint32_t)((d >> 48) & 255ULL)) < (temp << 2))) {
            accept = 1u;
        }

        if (accept) {
            cur_e = new_e;
            if (hmin < best_h || (hmin == best_h && ag < best_g)) {
                best_h = hmin;
                best_g = ag;
                best_sig = sm64_mix(tt ^ ((uint64_t)ag << 32) ^ ((uint64_t)tidx << 8));
                if (hmin == 0u && ag <= rec_gates) {
                    emit_flag = 1u;
                    emit_g = ag;
                    emit_neg = neg;
                    emit_tt = tt;
                    emit_sig = best_sig;
                    emit_e1 = best_1v_elim_lds(6u, ng, lid, s_pool);
                    // Save winning snapshot directly into slot->words[0..13] on improvement
                    #pragma clang loop unroll(disable)
                    for (uint32_t w = 0u; w < 14u; w++) {
                        slot->words[w] = s_pool[w * 256u + lid];
                    }
                    res.hits += 1ULL;
                }
            }
        } else {
            lds_set_u16(0u, g0, old_g0, lid, s_pool);
        }
        res.evals += 1ULL;
    }

    if (emit_flag && out_records != nullptr && cfg->max_out_records > 0u) {
        uint32_t os = claim_out_slot(&stats->records_emitted, cfg->max_out_records);
        if (os < cfg->max_out_records) {
            uint64_t score = (((uint64_t)(64u - emit_g)) << 16) | (1ULL << 15) | ((uint64_t)emit_e1 << 8) | (uint64_t)tidx;
            R2CandidateRecord* r = &out_records[os];
            r->seed_u64 = cfg->seed_u64;
            r->batch_seq = cfg->batch_seq;
            r->work_id = slot_idx;
            r->hunt_id = R2_HUNT_ID_PVSNP;
            r->kind_id = 2u;
            r->score_q16 = (int64_t)score;
            r->secondary_metric = ((int64_t)emit_e1 << 16) | (int64_t)emit_g;
            r->sig_lo = emit_sig;
            r->sig_hi = emit_tt;
            r->payload_u64[0] = (uint64_t)tidx | (6ULL << 8) | (1ULL << 16) | ((uint64_t)ng << 24)
                              | ((uint64_t)emit_g << 32) | ((uint64_t)emit_e1 << 40) | ((uint64_t)emit_neg << 48);
            r->payload_u64[1] = tgt;
            r->payload_u64[2] = emit_tt;
            r->payload_u64[3] = (uint64_t)rec_gates;
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < 7u; i++) {
                uint64_t lo = (uint64_t)slot->words[2u * i];
                uint64_t hi = (uint64_t)slot->words[2u * i + 1u];
                r->payload_u64[4u + i] = lo | (hi << 32);
            }
            #pragma clang loop unroll(disable)
            for (uint32_t i = 11u; i < R2_PAYLOAD_U64_COUNT; i++) {
                r->payload_u64[i] = 0ULL;
            }
        }
    }

    #pragma clang loop unroll(disable)
    for (uint32_t w = 0u; w < 14u; w++) {
        slot->words[w] = s_pool[w * 256u + lid];
    }
    slot->rng_state = rng;
    slot->meta0 = (meta0 & 0x0000FFFFu) | ((best_h & 255u) << 16) | ((best_g & 63u) << 24);
    slot->meta1 = (cur_e & 0xFFFFu);
    slot->best_sig = best_sig;

    uint64_t score = (best_h == 0u)
        ? ((((uint64_t)(64u - best_g)) << 16) | (1ULL << 15) | (uint64_t)tidx)
        : ((((uint64_t)(64u - (best_h > 63u ? 63u : best_h))) << 12) | ((uint64_t)(32u - (best_g > 31u ? 31u : best_g)) << 4));
    res.metric_a = score;
    res.metric_b = (best_h == 0u) ? (uint64_t)(64u - best_g) : 0ULL;
    res.xlo = best_sig ^ ((uint64_t)cur_e << 40);
    res.xhi = sm64_mix(rng ^ slot_idx);
    return res;
}

NOINLINE_DEV StepResult step_track3_highn_ge(
    R2ArenaSlotA* slot,
    const HuntAConstBuf* cb,
    const R2DispatchConfig* cfg,
    uint64_t slot_idx,
    uint32_t lid,
    uint32_t* s_pool,
    R2BatchStats* stats,
    R2CandidateRecord* out_records
) {
    StepResult res = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    uint64_t rng = sm64_mix(slot->rng_state ^ (cfg->batch_seq + 1ULL));
    uint32_t meta0 = slot->meta0;
    uint32_t aux_sub = (meta0 >> 12) & 15u;

    if (aux_sub != 15u) {
        // Sub-mode 3A: n=7 (128-bit) / n=8 (256-bit) B2/U2 circuit falsifier (28 gates)
        uint32_t tidx = (meta0 >> 2) & 15u;
        uint32_t nv = cb->k3[tidx].n_vars;
        uint32_t bid = cb->k3[tidx].basis_id;
        uint32_t rec_gates = cb->k3[tidx].record_gates;
        uint32_t ng = 28u;
        uint32_t best_h = (meta0 >> 16) & 255u;
        uint32_t best_g = (meta0 >> 24) & 63u;
        uint32_t cur_e = slot->meta1 & 0xFFFFu;
        uint64_t best_sig = slot->best_sig;
        uint32_t n_chunks = (nv == 8u) ? 16u : 8u;
        uint32_t total_bits = (nv == 8u) ? 256u : 128u;

        #pragma clang loop unroll(disable)
        for (uint32_t w = 0u; w < 14u; w++) {
            s_pool[w * 256u + lid] = slot->words[w];
        }

        uint32_t emit_flag = 0u;
        uint32_t emit_h = 255u;
        uint32_t emit_g = 63u;
        uint32_t emit_neg = 0u;
        uint64_t emit_sig = 0ULL;

        // Run half-stride inner_iters for 256-bit (8-16 chunks/eval) so latency matches Tracks 1 & 2!
        uint32_t steps = (cfg->inner_iters + 1u) >> 1;
        if (steps == 0u) steps = 1u;

        #pragma clang loop unroll(disable)
        for (uint32_t it = 0u; it < steps; it++) {
            uint64_t d = sm64_next(rng);
            uint32_t g0 = mod_small((uint32_t)(d & 255ULL), ng);
            uint32_t old_g0 = lds_get_u16(0u, g0, lid, s_pool);
            uint32_t new_pk = ((d >> 8) & 1ULL)
                ? ((old_g0 & 0xFFF0u) | pick_op_for_basis(bid, (uint32_t)((d >> 16) & 255ULL)))
                : gen_random_gate(nv, g0, bid, sm64_next(rng));
            lds_set_u16(0u, g0, new_pk, lid, s_pool);

            uint32_t hp = 0u;
            uint64_t sig_acc = 0x4B333AULL ^ (uint64_t)tidx;
            #pragma clang loop unroll(disable)
            for (uint32_t c = 0u; c < n_chunks; c++) {
                uint32_t cv = eval_circuit_chunk16_lds(nv, ng, c, lid, s_pool);
                uint32_t tw = (uint32_t)((cb->k3[tidx].tt[c >> 2] >> ((c & 3u) << 4)) & 0xFFFFu);
                hp += (uint32_t)__builtin_popcount((cv ^ tw) & 0xFFFFu);
                sig_acc ^= sm64_mix(((uint64_t)cv << 16) | (uint64_t)c);
            }
            uint32_t hn = total_bits - hp;
            uint32_t neg = (hn < hp) ? 1u : 0u;
            uint32_t hmin = neg ? hn : hp;
            uint32_t ag = count_active_gates_lds(nv, ng, lid, s_pool);
            uint32_t new_e = (hmin << 6) + ag;

            uint32_t phase = it & 63u;
            uint32_t temp = (phase < 40u) ? (40u - phase) : 1u;
            uint32_t accept = 0u;
            if (new_e <= cur_e) {
                accept = 1u;
            } else if ((new_e - cur_e) <= (temp << 4) && (((uint32_t)((d >> 48) & 255ULL)) < (temp << 2))) {
                accept = 1u;
            }

            if (accept) {
                cur_e = new_e;
                uint32_t hc = (hmin > 255u) ? 255u : hmin;
                if (hc < best_h || (hc == best_h && ag < best_g)) {
                    best_h = hc;
                    best_g = ag;
                    best_sig = sig_acc;
                    if ((hmin == 0u && ag <= rec_gates) || (nv == 8u && hmin <= 12u && ag <= 22u)) {
                        emit_flag = 1u;
                        emit_h = hc;
                        emit_g = ag;
                        emit_neg = neg;
                        emit_sig = sig_acc;
                        #pragma clang loop unroll(disable)
                        for (uint32_t w = 0u; w < 14u; w++) {
                            slot->words[w] = s_pool[w * 256u + lid];
                        }
                        res.hits += 1ULL;
                    }
                }
            } else {
                lds_set_u16(0u, g0, old_g0, lid, s_pool);
            }
            res.evals += 1ULL;
        }

        if (emit_flag && out_records != nullptr && cfg->max_out_records > 0u) {
            uint32_t os = claim_out_slot(&stats->records_emitted, cfg->max_out_records);
            if (os < cfg->max_out_records) {
                uint64_t score = (emit_h == 0u)
                    ? ((((uint64_t)(64u - emit_g)) << 16) | (1ULL << 15) | (uint64_t)tidx)
                    : ((((uint64_t)(256u - emit_h)) << 8) | (uint64_t)(32u - (emit_g > 31u ? 31u : emit_g)));
                R2CandidateRecord* r = &out_records[os];
                r->seed_u64 = cfg->seed_u64;
                r->batch_seq = cfg->batch_seq;
                r->work_id = slot_idx;
                r->hunt_id = R2_HUNT_ID_PVSNP;
                r->kind_id = 3u;
                r->score_q16 = (int64_t)score;
                r->secondary_metric = ((int64_t)emit_h << 32) | (int64_t)emit_g;
                r->sig_lo = emit_sig;
                r->sig_hi = cb->k3[tidx].tt[0];
                r->payload_u64[0] = 0ULL | ((uint64_t)tidx << 8) | ((uint64_t)nv << 16)
                                  | ((uint64_t)bid << 24) | ((uint64_t)emit_g << 32)
                                  | ((uint64_t)emit_h << 40) | ((uint64_t)emit_neg << 48);
                r->payload_u64[1] = cb->k3[tidx].tt[0];
                r->payload_u64[2] = cb->k3[tidx].tt[1];
                r->payload_u64[3] = cb->k3[tidx].tt[2];
                r->payload_u64[4] = cb->k3[tidx].tt[3];
                #pragma clang loop unroll(disable)
                for (uint32_t i = 0u; i < 7u; i++) {
                    uint64_t lo = (uint64_t)slot->words[2u * i];
                    uint64_t hi = (uint64_t)slot->words[2u * i + 1u];
                    r->payload_u64[5u + i] = lo | (hi << 32);
                }
                #pragma clang loop unroll(disable)
                for (uint32_t i = 12u; i < R2_PAYLOAD_U64_COUNT; i++) {
                    r->payload_u64[i] = 0ULL;
                }
            }
        }

        #pragma clang loop unroll(disable)
        for (uint32_t w = 0u; w < 14u; w++) {
            slot->words[w] = s_pool[w * 256u + lid];
        }
        slot->rng_state = rng;
        slot->meta0 = (meta0 & 0x0000FFFFu) | ((best_h & 255u) << 16) | ((best_g & 63u) << 24);
        slot->meta1 = (cur_e & 0xFFFFu);
        slot->best_sig = best_sig;
        res.metric_a = ((uint64_t)(256u - best_h) << 8);
        res.xlo = best_sig ^ ((uint64_t)cur_e << 40);
        res.xhi = sm64_mix(rng ^ slot_idx);
        return res;
    }

    // Sub-mode 3B: Gate-Elimination Potential Tuple Miner against 32 B2 or 32 U2 adversarial DAGs
    uint32_t bid = (meta0 >> 2) & 1u;
    uint32_t base_topo = bid ? 32u : 0u;
    uint64_t wpack = slot->extra;
    int32_t wd1 = (int32_t)(int16_t)(wpack & 0xFFFFULL);
    int32_t wd2 = (int32_t)(int16_t)((wpack >> 16) & 0xFFFFULL);
    int32_t wxr = (int32_t)(int16_t)((wpack >> 32) & 0xFFFFULL);
    int32_t wbn = (int32_t)(int16_t)((wpack >> 48) & 0xFFFFULL);
    int32_t best_slope_q16 = (int32_t)slot->words[0];
    uint64_t best_sig = slot->best_sig;

    int32_t emit_slope = 0;
    uint32_t emit_worst = 0u;
    uint32_t emit_flag = 0u;
    uint64_t emit_wpack = 0ULL;
    uint64_t emit_sig = 0ULL;

    int32_t emit_thresh = (bid == 0u) ? 360448 : 262144; // 5.50 (B2) / 4.00 (U2) finite-32-topo champions!
    int32_t elite_thresh = (bid == 0u) ? 393217 : 266240; // Strictly > 6.00 (B2) / >= 4.0625 (U2) always emitted!
    uint32_t steps = (cfg->inner_iters + 7u) >> 3;
    if (steps == 0u) steps = 1u;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < steps; it++) {
        uint64_t d = sm64_next(rng);
        int32_t nd1 = wd1, nd2 = wd2, nxr = wxr, nbn = wbn;
        uint32_t which = (uint32_t)(d & 3ULL);
        int32_t delta = ((d >> 4) & 1ULL) ? 1 : -1;
        if ((d >> 5) & 1ULL) delta *= 2;
        if (which == 0u) { nd1 += delta; if (nd1 < -16) nd1 = -16; if (nd1 > 16) nd1 = 16; }
        else if (which == 1u) { nd2 += delta; if (nd2 < -16) nd2 = -16; if (nd2 > 16) nd2 = 16; }
        else if (which == 2u && bid == 0u) { nxr += delta; if (nxr < -12) nxr = -12; if (nxr > 0) nxr = 0; }
        else { nbn += delta; if (nbn < -12) nbn = -12; if (nbn > 0) nbn = 0; }
        if (nxr + nbn < -15) nbn = -15 - nxr;

        // Screen on 8 benchmark topologies first; only if min_q16 > best_slope_q16, verify all 32!
        int32_t min_q16 = 1048576;
        uint32_t worst_idx = 0u;
        uint32_t off0 = (it & 3u) << 3;
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < 8u; k++) {
            uint32_t ti = base_topo + off0 + k;
            int32_t sq = score_ge_topo_q16(&cb->ge[ti], bid, nd1, nd2, nxr, nbn);
            if (sq < min_q16) { min_q16 = sq; worst_idx = ti; }
            res.evals += 1ULL;
        }
        if (min_q16 > best_slope_q16) {
            // Full 32-topology adversarial audit
            min_q16 = 1048576;
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < 32u; k++) {
                uint32_t ti = base_topo + k;
                int32_t sq = score_ge_topo_q16(&cb->ge[ti], bid, nd1, nd2, nxr, nbn);
                if (sq < min_q16) { min_q16 = sq; worst_idx = ti; }
                res.evals += 1ULL;
            }
            if (min_q16 > best_slope_q16) {
                best_slope_q16 = min_q16;
                wd1 = nd1; wd2 = nd2; wxr = nxr; wbn = nbn;
                wpack = ((uint64_t)((uint16_t)wd1))
                      | ((uint64_t)((uint16_t)wd2) << 16)
                      | ((uint64_t)((uint16_t)wxr) << 32)
                      | ((uint64_t)((uint16_t)wbn) << 48);
                best_sig = sm64_mix(wpack ^ ((uint64_t)(uint32_t)best_slope_q16 << 32) ^ (uint64_t)bid);
                if (best_slope_q16 >= emit_thresh) {
                    res.hits += 1ULL;
                    if (best_slope_q16 >= elite_thresh || ((slot_idx >> 4) & 1023ULL) == 0ULL || emit_flag != 0u) {
                        emit_flag = 1u;
                        emit_slope = best_slope_q16;
                        emit_worst = worst_idx;
                        emit_wpack = wpack;
                        emit_sig = best_sig;
                    }
                }
            }
        }
    }

    slot->rng_state = rng;
    slot->extra = wpack;
    slot->words[0] = (uint32_t)best_slope_q16;
    slot->best_sig = best_sig;

    if (emit_flag && out_records != nullptr && cfg->max_out_records > 0u) {
        uint32_t os = claim_out_slot(&stats->records_emitted, cfg->max_out_records);
        if (os < cfg->max_out_records) {
            R2CandidateRecord* r = &out_records[os];
            r->seed_u64 = cfg->seed_u64;
            r->batch_seq = cfg->batch_seq;
            r->work_id = slot_idx;
            r->hunt_id = R2_HUNT_ID_PVSNP;
            r->kind_id = 3u;
            r->score_q16 = (int64_t)emit_slope;
            r->secondary_metric = ((int64_t)bid << 32) | (int64_t)emit_worst;
            r->sig_lo = emit_sig;
            r->sig_hi = emit_wpack;
            r->payload_u64[0] = 1ULL | ((uint64_t)bid << 8) | ((uint64_t)emit_worst << 16) | (16ULL << 32); // sub=1 (3B), w_g=16
            r->payload_u64[1] = emit_wpack;
            r->payload_u64[2] = (uint64_t)(uint32_t)emit_slope;
            #pragma clang loop unroll(disable)
            for (uint32_t i = 3u; i < R2_PAYLOAD_U64_COUNT; i++) {
                r->payload_u64[i] = 0ULL;
            }
        }
    }

    res.metric_a = (best_slope_q16 > 0) ? (uint64_t)best_slope_q16 : 0ULL;
    res.xlo = best_sig ^ wpack;
    res.xhi = sm64_mix(rng ^ slot_idx);
    return res;
}

NOINLINE_DEV StepResult step_track4_tensor_rr97(
    R2ArenaSlotA* slot,
    const HuntAConstBuf* cb,
    const R2DispatchConfig* cfg,
    uint64_t slot_idx,
    uint32_t lid,
    uint32_t* s_pool,
    R2BatchStats* stats,
    R2CandidateRecord* out_records
) {
    StepResult res = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    uint64_t rng = sm64_mix(slot->rng_state ^ (cfg->batch_seq + 1ULL));
    uint32_t meta0 = slot->meta0;
    uint32_t aux_sub = (meta0 >> 12) & 15u;

    if (aux_sub != 15u) {
        // Sub-mode 4A: GF(2) Matrix-Multiplication Tensor-Rank Flip-Graph Falsifier
        uint32_t tidx = (meta0 >> 2) & 7u;
        const HuntATensor256* tgt = &cb->k4[tidx];
        uint32_t best_rk = (meta0 >> 24) & 63u;
        uint64_t best_sig = slot->best_sig;

        #pragma clang loop unroll(disable)
        for (uint32_t t = 0u; t < 24u; t++) {
            s_pool[t * 256u + lid] = slot->words[t];
        }

        uint32_t emit_flag = 0u;
        uint32_t emit_rk = 63u;
        uint64_t emit_sig = 0ULL;

        #pragma clang loop unroll(disable)
        for (uint32_t it = 0u; it < cfg->inner_iters; it++) {
            uint32_t reduced = gf2_flip_and_reduce_step(lid, s_pool, rng);
            res.evals += 1ULL;
            if (reduced) {
                uint32_t rk = count_active_triples_lds(lid, s_pool);
                if (rk < best_rk) {
                    uint32_t err = eval_tensor_err_lds(tgt, lid, s_pool);
                    if (err != 0u) {
                        res.err_code = R2_ERR_TENSOR_INV;
                        break;
                    }
                    best_rk = rk;
                    best_sig = hash_triples_lds(lid, s_pool);
                    if (rk <= tgt->record_rank) {
                        res.hits += 1ULL;
                        uint32_t is_frontier = (rk < tgt->record_rank || tidx == 3u || tidx == 4u || tidx == 6u || tidx == 7u) ? 1u : 0u;
                        if (is_frontier || ((slot_idx >> 6) & 511ULL) == 0ULL || emit_flag != 0u) {
                            emit_flag = 1u;
                            emit_rk = rk;
                            emit_sig = best_sig;
                            #pragma clang loop unroll(disable)
                            for (uint32_t t = 0u; t < 24u; t++) {
                                slot->words[t] = s_pool[t * 256u + lid];
                            }
                        }
                    }
                }
            }
        }

        // End-of-batch invariant check on tensor_idx == 5 (Laderman 3x3) if novel scheme discovered
        if (res.err_code == 0ULL && !emit_flag && tidx == 5u) {
            uint32_t rk = count_active_triples_lds(lid, s_pool);
            uint64_t h = hash_triples_lds(lid, s_pool);
            if (rk <= tgt->record_rank && h != best_sig && ((slot_idx >> 6) & 2047ULL) == 0ULL) {
                uint32_t err = eval_tensor_err_lds(tgt, lid, s_pool);
                if (err != 0u) {
                    res.err_code = R2_ERR_TENSOR_INV;
                } else {
                    best_sig = h;
                    emit_flag = 1u;
                    emit_rk = rk;
                    emit_sig = h;
                    #pragma clang loop unroll(disable)
                    for (uint32_t t = 0u; t < 24u; t++) {
                        slot->words[t] = s_pool[t * 256u + lid];
                    }
                    res.hits += 1ULL;
                }
            }
        }

        if (emit_flag && res.err_code == 0ULL && out_records != nullptr && cfg->max_out_records > 0u) {
            uint32_t os = claim_out_slot(&stats->records_emitted, cfg->max_out_records);
            if (os < cfg->max_out_records) {
                uint64_t score = (((uint64_t)(32u - emit_rk)) << 16) | (1ULL << 15) | (uint64_t)tidx;
                R2CandidateRecord* r = &out_records[os];
                r->seed_u64 = cfg->seed_u64;
                r->batch_seq = cfg->batch_seq;
                r->work_id = slot_idx;
                r->hunt_id = R2_HUNT_ID_PVSNP;
                r->kind_id = 4u;
                r->score_q16 = (int64_t)score;
                r->secondary_metric = ((int64_t)tidx << 32) | (int64_t)emit_rk;
                r->sig_lo = emit_sig;
                r->sig_hi = ((uint64_t)tgt->seed_rank << 32) | (uint64_t)emit_rk;
                r->payload_u64[0] = 0ULL | ((uint64_t)tidx << 8) | ((uint64_t)emit_rk << 16)
                                  | ((uint64_t)tgt->dim_a << 24) | ((uint64_t)tgt->dim_b << 32)
                                  | ((uint64_t)tgt->dim_c << 40);
                r->payload_u64[1] = (uint64_t)tgt->seed_rank | ((uint64_t)tgt->record_rank << 32);
                #pragma clang loop unroll(disable)
                for (uint32_t i = 0u; i < 12u; i++) {
                    uint64_t lo = (uint64_t)slot->words[2u * i];
                    uint64_t hi = (uint64_t)slot->words[2u * i + 1u];
                    r->payload_u64[2u + i] = lo | (hi << 32);
                }
                #pragma clang loop unroll(disable)
                for (uint32_t i = 14u; i < R2_PAYLOAD_U64_COUNT; i++) {
                    r->payload_u64[i] = 0ULL;
                }
            }
        }

        #pragma clang loop unroll(disable)
        for (uint32_t t = 0u; t < 24u; t++) {
            slot->words[t] = s_pool[t * 256u + lid];
        }
        slot->rng_state = rng;
        slot->meta0 = (meta0 & 0x00FFFFFFu) | ((best_rk & 63u) << 24);
        slot->meta1 = (best_rk & 0xFFFFu);
        slot->best_sig = best_sig;

        res.metric_a = ((uint64_t)(32u - (best_rk > 31u ? 31u : best_rk)) << 16);
        res.xlo = best_sig ^ ((uint64_t)best_rk << 48);
        res.xhi = sm64_mix(rng ^ slot_idx);
        return res;
    }

    // Sub-mode 4B: MCSP vs RR97 Non-Naturalness Probe Miner (1,024 random vs 1,024 PRG + 16 hard targets)
    uint64_t cur_theta = slot->extra;
    uint32_t best_sc = slot->words[0];
    uint64_t best_sig = slot->best_sig;

    uint32_t emit_flag = 0u;
    uint64_t emit_theta = 0ULL;
    uint64_t emit_sig = 0ULL;
    uint32_t emit_rand1024 = 0u;
    uint32_t emit_prg1024 = 0u;
    uint32_t emit_hard16 = 0u;
    uint32_t emit_sc = 0u;

    uint32_t steps = (cfg->inner_iters + 1u) >> 1;
    if (steps == 0u) steps = 1u;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < steps; it++) {
        uint64_t d = sm64_next(rng);
        uint64_t cand = cur_theta;
        uint32_t bit_pos = mod_small((uint32_t)(d & 255ULL), 48u);
        cand ^= (1ULL << bit_pos);
        if ((d >> 8) & 1ULL) cand ^= (1ULL << mod_small((uint32_t)((d >> 16) & 255ULL), 48u));
        cand = sanitize_rr97_theta(cand);

        // Fast 32-sample random + 32-sample PRG + 16-hard-target screen
        uint32_t base_s = (it & 31u) << 5;
        uint32_t rh = 0u, ph = 0u, hh = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < 32u; k++) {
            rh += eval_rr97_pred(cand, cb->rr_rand[base_s + k]);
            ph += eval_rr97_pred(cand, cb->rr_prg[base_s + k]);
        }
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < 16u; k++) {
            hh += eval_rr97_pred(cand, cb->k1[k].tt);
        }
        res.evals += 80ULL;

        uint32_t gap = (rh >= ph) ? (rh - ph) : (ph - rh);
        uint32_t fast_ok = ((rh <= 1u && hh >= 5u) || (gap >= 12u)) ? 1u : 0u;
        if (fast_ok) {
            // Full 1,024-sample exact RR97 verification
            uint32_t fr = 0u, fp = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < 1024u; k++) {
                fr += eval_rr97_pred(cand, cb->rr_rand[k]);
                fp += eval_rr97_pred(cand, cb->rr_prg[k]);
            }
            res.evals += 2048ULL;
            uint32_t fgap = (fr >= fp) ? (fr - fp) : (fp - fr);
            // Super-sparse Non-Large (<= 6/1024 = 0.59%!) and strong hard-target or PRG separation
            if (fr <= 6u && (hh >= 6u || (fr == 0u && hh >= 5u) || fgap >= 140u)) {
                uint32_t sc = (hh << 12) + ((64u - fr) << 6) + fgap;
                if (sc > best_sc) {
                    best_sc = sc;
                    cur_theta = cand;
                    best_sig = sm64_mix(cand ^ ((uint64_t)fr << 32) ^ ((uint64_t)hh << 48));
                    res.hits += 1ULL;
                    if (hh >= 6u || fgap >= 140u || ((slot_idx >> 4) & 4095ULL) == 0ULL || emit_flag != 0u) {
                        emit_flag = 1u;
                        emit_theta = cand;
                        emit_sig = best_sig;
                        emit_rand1024 = fr;
                        emit_prg1024 = fp;
                        emit_hard16 = hh;
                        emit_sc = sc;
                    }
                }
            }
        } else if (((d >> 48) & 15ULL) == 0ULL) {
            cur_theta = cand;
        }
    }

    slot->rng_state = rng;
    slot->extra = cur_theta;
    slot->words[0] = best_sc;
    slot->best_sig = best_sig;

    if (emit_flag && out_records != nullptr && cfg->max_out_records > 0u) {
        uint32_t os = claim_out_slot(&stats->records_emitted, cfg->max_out_records);
        if (os < cfg->max_out_records) {
            R2CandidateRecord* r = &out_records[os];
            r->seed_u64 = cfg->seed_u64;
            r->batch_seq = cfg->batch_seq;
            r->work_id = slot_idx;
            r->hunt_id = R2_HUNT_ID_PVSNP;
            r->kind_id = 4u;
            r->score_q16 = (int64_t)((uint64_t)emit_sc << 4);
            r->secondary_metric = ((int64_t)emit_hard16 << 32) | ((int64_t)emit_rand1024 << 16) | (int64_t)emit_prg1024;
            r->sig_lo = emit_sig;
            r->sig_hi = emit_theta;
            r->payload_u64[0] = 1ULL | ((uint64_t)emit_hard16 << 8) | ((uint64_t)emit_rand1024 << 16) | ((uint64_t)emit_prg1024 << 32);
            r->payload_u64[1] = emit_theta;
            #pragma clang loop unroll(disable)
            for (uint32_t i = 2u; i < R2_PAYLOAD_U64_COUNT; i++) {
                r->payload_u64[i] = 0ULL;
            }
        }
    }

    res.metric_a = ((uint64_t)best_sc << 4);
    res.xlo = best_sig ^ cur_theta;
    res.xhi = sm64_mix(rng ^ slot_idx);
    return res;
}

// ============================================================================
// Kernel 2: r2_step_batch — Persistent High-Duty-Cycle Batch Evolution
// ============================================================================

KERNEL void r2_step_batch(
    uint8_t* state_arena,
    const uint8_t* const_buf,
    const R2DispatchConfig* cfg,
    R2BatchStats* stats,
    R2CandidateRecord* out_records
) {
    SHARED uint32_t s_pool[30u * 256u];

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

    const HuntAConstBuf* cb = reinterpret_cast<const HuntAConstBuf*>(const_buf);
    R2ArenaSlotA* arena = reinterpret_cast<R2ArenaSlotA*>(state_arena);
    uint64_t num_slots = cfg->arena_bytes >> 7;
    uint64_t tid = (uint64_t)wgid * (uint64_t)bsz + (uint64_t)lid;

    StepResult res = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    if (tid < num_slots) {
        uint64_t slot_idx = mod_u64(cfg->work_offset + tid, num_slots);
        R2ArenaSlotA* slot = &arena[slot_idx];
        uint32_t kind_idx = slot->meta0 & 3u;
        if (kind_idx == 0u) {
            res = step_track1_b2(slot, cb, cfg, slot_idx, lid, s_pool, stats, out_records);
        } else if (kind_idx == 1u) {
            res = step_track2_u2(slot, cb, cfg, slot_idx, lid, s_pool, stats, out_records);
        } else if (kind_idx == 2u) {
            res = step_track3_highn_ge(slot, cb, cfg, slot_idx, lid, s_pool, stats, out_records);
        } else {
            res = step_track4_tensor_rr97(slot, cb, cfg, slot_idx, lid, s_pool, stats, out_records);
        }
    }

    reduce_block_stats(
        lid, bsz, s_pool,
        res.evals, res.hits, res.xlo, res.xhi, res.metric_a, res.metric_b, res.err_code,
        stats
    );
}
