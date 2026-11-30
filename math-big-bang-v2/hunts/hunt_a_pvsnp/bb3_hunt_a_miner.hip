// Frontier Hunt A (PvsNP Rung 3) — Pure-Integer RX 7900 XTX Gate-Elimination
// Potential-Function & Case-Tree Miner (B2 & U2, n <= 6, s <= 12).
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO FP/BF16, ZERO LDS, ZERO scratch spills, ZERO divisions.
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3
//       -std=c++17 -Wall -Wextra -Werror hunts/hunt_a_pvsnp/bb3_hunt_a_miner.hip
//       -o E:\math-big-bang-v2\hunts\hsaco\bb3_hunt_a_miner.hsaco

#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef int int32_t;

// ---------------------------------------------------------------------------
// Frozen ABI Structs
// ---------------------------------------------------------------------------

// Compact 16-byte mining record emitted per work_id by bb3_hunt_a_ge_mine
struct alignas(16) MineRec16 {
    uint64_t meta_lo; // [0]=exact_hit, [1]=neg_hit, [7:2]=hmin, [11:8]=max_vfo,
                      // [15:12]=min_vfo, [16]=g0_is_and, [20:17]=g0_fo,
                      // [24:21]=best_1var, [28:25]=best_2var_const,
                      // [32:29]=best_2var_aff, [36:33]=best_1var_aff,
                      // [40:37]=n_xor, [44:41]=n_fan2_vars, [48:45]=n_fan2_gates,
                      // [49]=pot_ok_1v, [50]=pot_ok_2v, [51]=pot_ok_aff,
                      // [63:52]=best_dphi_clamped (unsigned shifted +2048)
    uint64_t hash_hi; // [31:0]=h32(tt, wid), [63:32]=tt_lo32
};

// Explicit minimal circuit descriptor (64 B, supports n_vars <= 6, n_gates <= 12)
struct alignas(64) MinCircuit64 {
    uint32_t n_vars;      // 2..6
    uint32_t n_gates;     // 1..12
    uint32_t basis_id;    // 0=B2, 1=U2, 2=MON
    uint32_t family_tag;  // user family id
    uint32_t gates[12];   // [3:0]=op, [9:4]=u (0..n+g-1), [15:10]=v (0..n+g-1)
};

// Potential vector descriptor (16 B)
struct alignas(16) PotVec16 {
    int32_t w_g;
    int32_t w_in;
    int32_t w_fan2;
    int32_t w_xor;
};

// Potential grid summary record (16 B per potential vector)
struct alignas(16) PotScore16 {
    int32_t min_dphi_1v_q10;   // min over circuits of (best_1v_dphi * 1024) / w_g (via shift if w_g=pow2, else raw scaled)
    int32_t min_dphi_best_q10; // min over circuits of max(1v, 2v_const/2, 2v_aff/2) scaled by 2
    uint32_t pass_count;       // how many circuits meet threshold
    uint32_t worst_ckt_idx;    // index of tightest circuit
};

static_assert(sizeof(MineRec16) == 16, "MineRec16 must be 16 B");
static_assert(sizeof(MinCircuit64) == 64, "MinCircuit64 must be 64 B");
static_assert(sizeof(PotVec16) == 16, "PotVec16 must be 16 B");
static_assert(sizeof(PotScore16) == 16, "PotScore16 must be 16 B");

// Bit-sliced 64-input truth-table masks for variables x0..x5
static constexpr uint64_t TT_X0 = 0xAAAAAAAAAAAAAAAAULL;
static constexpr uint64_t TT_X1 = 0xCCCCCCCCCCCCCCCCULL;
static constexpr uint64_t TT_X2 = 0xF0F0F0F0F0F0F0F0ULL;
static constexpr uint64_t TT_X3 = 0xFF00FF00FF00FF00ULL;
static constexpr uint64_t TT_X4 = 0xFFFF0000FFFF0000ULL;
static constexpr uint64_t TT_X5 = 0xFFFFFFFF00000000ULL;

// ---------------------------------------------------------------------------
// Canonical 7-Round BLAKE3_u64("SG3:RNG", seed || epoch || kernel_id || work_id)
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
    uint32_t v14 = 32u;
    uint32_t v15 = 75u;

    uint32_t w0 = (uint32_t)(seed & 0xFFFFFFFFULL);
    uint32_t w1 = (uint32_t)(seed >> 32);
    uint32_t w2 = (uint32_t)(epoch & 0xFFFFFFFFULL);
    uint32_t w3 = (uint32_t)(epoch >> 32);
    uint32_t w4 = (uint32_t)(kernel_id & 0xFFFFFFFFULL);
    uint32_t w5 = (uint32_t)(kernel_id >> 32);
    uint32_t w6 = (uint32_t)(work_id & 0xFFFFFFFFULL);
    uint32_t w7 = (uint32_t)(work_id >> 32);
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

// Zero-division exact modulo for 1 <= m <= 32 on x <= 127
DEV uint32_t mod_small(uint32_t x, uint32_t m) {
    if (m <= 1u) return 0u;
    uint32_t r = x & 127u;
    #pragma clang loop unroll(disable)
    for (int32_t bit = 6; bit >= 0; bit--) {
        uint32_t sub = m << (uint32_t)bit;
        if (r >= sub) r -= sub;
    }
    return r;
}

DEV uint64_t eval_b2_u64(uint32_t op, uint64_t a, uint64_t b) {
    uint64_t na = ~a;
    uint64_t nb = ~b;
    uint64_t r = 0ULL;
    if (op & 1u) r |= (na & nb);
    if (op & 2u) r |= (na & b);
    if (op & 4u) r |= (a  & nb);
    if (op & 8u) r |= (a  & b);
    return r;
}

DEV uint64_t domain_mask_u64(uint32_t n_vars) {
    if (n_vars >= 6u) return 0xFFFFFFFFFFFFFFFFULL;
    uint32_t rows = 1u << n_vars;
    return (1ULL << rows) - 1ULL;
}

DEV uint32_t pick_nondeg_op(uint32_t basis_id, uint32_t r) {
    if (basis_id == 2u) {
        return (r & 1u) ? 14u : 8u;
    }
    if (basis_id == 1u) {
        uint32_t k = r & 3u;
        if (k == 0u) return 2u;
        if (k == 1u) return 4u;
        if (k == 2u) return 8u;
        return 14u;
    }
    uint32_t k = mod_small(r & 63u, 5u);
    if (k == 0u) return 2u;
    if (k == 1u) return 4u;
    if (k == 2u) return 6u;
    if (k == 3u) return 8u;
    return 14u;
}

DEV uint32_t is_xor_op(uint32_t op) {
    uint32_t m = op & 15u;
    return (m == 6u || m == 9u) ? 1u : 0u;
}

DEV uint32_t is_and_type_op(uint32_t op) {
    uint32_t pc = (uint32_t)__builtin_popcount(op & 15u);
    return (pc == 1u || pc == 3u) ? 1u : 0u;
}

// Register-only selector for 12 gates + 6 variables (zero scratch!)
DEV uint64_t sel_w12(
    uint32_t w,
    uint32_t nv,
    uint64_t g0, uint64_t g1, uint64_t g2, uint64_t g3,
    uint64_t g4, uint64_t g5, uint64_t g6, uint64_t g7,
    uint64_t g8, uint64_t g9, uint64_t g10, uint64_t g11
) {
    if (w < nv) {
        uint64_t res = TT_X0;
        res = (w == 1u) ? TT_X1 : res;
        res = (w == 2u) ? TT_X2 : res;
        res = (w == 3u) ? TT_X3 : res;
        res = (w == 4u) ? TT_X4 : res;
        res = (w == 5u) ? TT_X5 : res;
        return res;
    }
    uint32_t gi = w - nv;
    uint64_t res = g0;
    res = (gi == 1u)  ? g1  : res;
    res = (gi == 2u)  ? g2  : res;
    res = (gi == 3u)  ? g3  : res;
    res = (gi == 4u)  ? g4  : res;
    res = (gi == 5u)  ? g5  : res;
    res = (gi == 6u)  ? g6  : res;
    res = (gi == 7u)  ? g7  : res;
    res = (gi == 8u)  ? g8  : res;
    res = (gi == 9u)  ? g9  : res;
    res = (gi == 10u) ? g10 : res;
    res = (gi == 11u) ? g11 : res;
    return res;
}

// Exact gate-elimination & potential evaluation under wire-equivalence / constant propagation
// Supports BOTH constant restrictions (fixed_mask, fixed_val) AND 1-variable affine substitution
// (sub_var -> rep_var ^ sub_xor_bit, disabled when sub_var >= 16u)!
// Tracks wire aliases canon_w[w] (bits) & flip_w[w] via bitmasks + scalar registers with ZERO scratch!
// Because nv <= 6 and ng <= 12, total wires <= 18 (< 32 bits!).
// To remain 100% zero-scratch (no dynamic array indexing on local arrays!), we track:
//   - const_mask (18-bit): wire w is constant
//   - val_mask   (18-bit): value of constant wire w
//   - alias_mask (18-bit): wire w equals (alias_target ^ alias_neg[w]) when sub_var < 16u
//   - alias_neg  (18-bit): polarity bit for alias_mask
// And return packed (elim_cnt | (rem_fan2_vars << 8) | (rem_fan2_gates << 16) | (rem_xor << 24))!
DEV uint32_t eval_elim_and_pot_12(
    uint32_t nv,
    uint32_t ng,
    uint32_t fixed_var_mask,
    uint32_t fixed_val_mask,
    uint32_t sub_var,      // >= 16u means no affine sub; else x_{sub_var} := x_{rep_var} ^ sub_flip
    uint32_t rep_var,
    uint32_t sub_flip,
    uint32_t p0, uint32_t p1, uint32_t p2, uint32_t p3,
    uint32_t p4, uint32_t p5, uint32_t p6, uint32_t p7,
    uint32_t p8, uint32_t p9, uint32_t p10, uint32_t p11
) {
    uint32_t const_mask = fixed_var_mask;
    uint32_t val_mask   = fixed_val_mask;
    // alias_mask tracks wires identical (up to polarity alias_neg) to `rep_var`
    uint32_t alias_mask = 0u;
    uint32_t alias_neg  = 0u;
    if (sub_var < nv && rep_var < nv && ((const_mask >> rep_var) & 1u) == 0u) {
        alias_mask = (1u << rep_var) | (1u << sub_var);
        if (sub_flip & 1u) alias_neg = (1u << sub_var);
    }

    uint32_t elim_cnt = 0u;
    uint32_t rem_xor  = 0u;
    // Fanout >= 1 and >= 2 bitmasks over surviving wires (18 bits)
    uint32_t seen1_mask = 0u;
    uint32_t seen2_mask = 0u;

    #define PROP_G(GIDX, PK)                                                             \
        if ((GIDX) < ng) {                                                               \
            uint32_t op = (PK) & 15u;                                                    \
            uint32_t u  = ((PK) >> 4) & 31u;                                             \
            uint32_t v  = ((PK) >> 10) & 31u;                                            \
            uint32_t cu = (const_mask >> u) & 1u;                                        \
            uint32_t cv = (const_mask >> v) & 1u;                                        \
            uint32_t vu = (val_mask >> u) & 1u;                                          \
            uint32_t vv = (val_mask >> v) & 1u;                                          \
            uint32_t au = (alias_mask >> u) & 1u;                                        \
            uint32_t av = (alias_mask >> v) & 1u;                                        \
            uint32_t gw = nv + (GIDX);                                                   \
            if (cu && cv) {                                                              \
                elim_cnt++;                                                              \
                const_mask |= (1u << gw);                                                \
                uint32_t ob = (op >> ((vu << 1) | vv)) & 1u;                             \
                if (ob) val_mask |= (1u << gw);                                          \
            } else if (cu) {                                                             \
                elim_cnt++;                                                              \
                uint32_t b0 = (op >> (vu << 1)) & 1u;                                    \
                uint32_t b1 = (op >> ((vu << 1) | 1u)) & 1u;                             \
                if (b0 == b1) {                                                          \
                    const_mask |= (1u << gw);                                            \
                    if (b0) val_mask |= (1u << gw);                                      \
                } else if (av) {                                                         \
                    alias_mask |= (1u << gw);                                            \
                    uint32_t nv_bit = ((alias_neg >> v) & 1u) ^ (b0 & 1u);               \
                    if (nv_bit) alias_neg |= (1u << gw);                                 \
                }                                                                        \
            } else if (cv) {                                                             \
                elim_cnt++;                                                              \
                uint32_t b0 = (op >> vv) & 1u;                                           \
                uint32_t b1 = (op >> (2u | vv)) & 1u;                                    \
                if (b0 == b1) {                                                          \
                    const_mask |= (1u << gw);                                            \
                    if (b0) val_mask |= (1u << gw);                                      \
                } else if (au) {                                                         \
                    alias_mask |= (1u << gw);                                            \
                    uint32_t nu_bit = ((alias_neg >> u) & 1u) ^ (b0 & 1u);               \
                    if (nu_bit) alias_neg |= (1u << gw);                                 \
                }                                                                        \
            } else if (au && av) {                                                       \
                /* Both inputs are affine aliases of rep_var -> gate collapses! */       \
                elim_cnt++;                                                              \
                uint32_t nu = (alias_neg >> u) & 1u;                                     \
                uint32_t nvb = (alias_neg >> v) & 1u;                                    \
                uint32_t o0 = (op >> ((nu << 1) | nvb)) & 1u;                            \
                uint32_t o1 = (op >> (((nu ^ 1u) << 1) | (nvb ^ 1u))) & 1u;              \
                if (o0 == o1) {                                                          \
                    const_mask |= (1u << gw);                                            \
                    if (o0) val_mask |= (1u << gw);                                      \
                } else {                                                                 \
                    alias_mask |= (1u << gw);                                            \
                    if (o0) alias_neg |= (1u << gw);                                     \
                }                                                                        \
            } else {                                                                     \
                /* Gate survives! Map aliased input to rep_var for fanout tracking */    \
                uint32_t ru = au ? rep_var : u;                                          \
                uint32_t rv = av ? rep_var : v;                                          \
                if (seen1_mask & (1u << ru)) seen2_mask |= (1u << ru);                   \
                seen1_mask |= (1u << ru);                                                \
                if (seen1_mask & (1u << rv)) seen2_mask |= (1u << rv);                   \
                seen1_mask |= (1u << rv);                                                \
                if (is_xor_op(op)) rem_xor++;                                            \
            }                                                                            \
        }

    PROP_G(0u, p0);
    PROP_G(1u, p1);
    PROP_G(2u, p2);
    PROP_G(3u, p3);
    PROP_G(4u, p4);
    PROP_G(5u, p5);
    PROP_G(6u, p6);
    PROP_G(7u, p7);
    PROP_G(8u, p8);
    PROP_G(9u, p9);
    PROP_G(10u, p10);
    PROP_G(11u, p11);
    #undef PROP_G

    uint32_t var_mask = (1u << nv) - 1u;
    uint32_t rem_fan2_vars  = (uint32_t)__builtin_popcount(seen2_mask & var_mask);
    uint32_t rem_fan2_gates = (uint32_t)__builtin_popcount(seen2_mask & (~var_mask));

    return (elim_cnt & 0xFFu)
         | ((rem_fan2_vars & 0xFFu) << 8)
         | ((rem_fan2_gates & 0xFFu) << 16)
         | ((rem_xor & 0xFFu) << 24);
}

DEV int32_t compute_dphi(
    uint32_t ng,
    uint32_t orig_fan2_vars,
    uint32_t orig_fan2_gates,
    uint32_t orig_xor,
    uint32_t packed_res,
    int32_t w_g,
    int32_t w_in,
    int32_t w_fan2,
    int32_t w_xor
) {
    int32_t elim = (int32_t)(packed_res & 0xFFu);
    int32_t rf2v = (int32_t)((packed_res >> 8) & 0xFFu);
    int32_t rf2g = (int32_t)((packed_res >> 16) & 0xFFu);
    int32_t rxor = (int32_t)((packed_res >> 24) & 0xFFu);
    int32_t phi0 = w_g * (int32_t)ng + w_in * (int32_t)orig_fan2_vars + w_fan2 * (int32_t)orig_fan2_gates + w_xor * (int32_t)orig_xor;
    int32_t phi1 = w_g * ((int32_t)ng - elim) + w_in * rf2v + w_fan2 * rf2g + w_xor * rxor;
    return phi0 - phi1;
}

// ---------------------------------------------------------------------------
// Kernel 1: bb3_hunt_a_ge_mine — Massive Bit-Sliced Circuit & GE Case-Tree Miner
// ---------------------------------------------------------------------------

KERNEL void bb3_hunt_a_ge_mine(
    uint64_t seed,
    uint64_t epoch,
    uint32_t n_vars,
    uint32_t n_gates,
    uint32_t basis_id,
    uint32_t start_work_id,
    uint32_t count,
    uint64_t target_tt,
    int32_t w_g,
    int32_t w_in,
    int32_t w_fan2,
    int32_t w_xor,
    int32_t req_dphi_1v,
    int32_t req_dphi_2v,
    MineRec16* out_recs
) {
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (gid >= count) return;

    uint32_t wid = start_work_id + gid;
    uint32_t nv = (n_vars < 2u) ? 2u : ((n_vars > 6u) ? 6u : n_vars);
    uint32_t ng = (n_gates < 1u) ? 1u : ((n_gates > 12u) ? 12u : n_gates);

    uint64_t rng = bb3_sg3_rng_seed(seed, epoch, 11ULL, (uint64_t)wid);

    uint64_t g0 = 0ULL, g1 = 0ULL, g2 = 0ULL, g3 = 0ULL;
    uint64_t g4 = 0ULL, g5 = 0ULL, g6 = 0ULL, g7 = 0ULL;
    uint64_t g8 = 0ULL, g9 = 0ULL, g10 = 0ULL, g11 = 0ULL;
    uint32_t p0 = 0u, p1 = 0u, p2 = 0u, p3 = 0u;
    uint32_t p4 = 0u, p5 = 0u, p6 = 0u, p7 = 0u;
    uint32_t p8 = 0u, p9 = 0u, p10 = 0u, p11 = 0u;

    uint32_t fo_v0 = 0u, fo_v1 = 0u, fo_v2 = 0u, fo_v3 = 0u, fo_v4 = 0u, fo_v5 = 0u;
    uint32_t fo_g0 = 0u;
    uint32_t seen1 = 0u;
    uint32_t seen2 = 0u;
    uint32_t n_xor = 0u;

    #define GEN_G12(IDX, GVAR, PVAR)                                                    \
        if ((IDX) < ng) {                                                               \
            uint64_t draw = sm64_next(rng);                                             \
            uint32_t avail = nv + (IDX);                                                \
            uint32_t u = mod_small((uint32_t)(draw & 127ULL), avail);                   \
            uint32_t v_raw = mod_small((uint32_t)((draw >> 8) & 127ULL), avail - 1u);   \
            uint32_t v = (v_raw >= u) ? (v_raw + 1u) : v_raw;                           \
            if (u > v) { uint32_t t = u; u = v; v = t; }                                \
            uint32_t op = pick_nondeg_op(basis_id, (uint32_t)((draw >> 16) & 63ULL));   \
            PVAR = op | (u << 4) | (v << 10);                                           \
            if (is_xor_op(op)) n_xor++;                                                 \
            if (seen1 & (1u << u)) seen2 |= (1u << u); seen1 |= (1u << u);              \
            if (seen1 & (1u << v)) seen2 |= (1u << v); seen1 |= (1u << v);              \
            if (u == 0u) fo_v0++; if (v == 0u) fo_v0++;                                 \
            if (u == 1u) fo_v1++; if (v == 1u) fo_v1++;                                 \
            if (u == 2u) fo_v2++; if (v == 2u) fo_v2++;                                 \
            if (u == 3u) fo_v3++; if (v == 3u) fo_v3++;                                 \
            if (u == 4u) fo_v4++; if (v == 4u) fo_v4++;                                 \
            if (u == 5u) fo_v5++; if (v == 5u) fo_v5++;                                 \
            if ((IDX) > 0u && (u == nv || v == nv)) fo_g0++;                            \
            uint64_t va = sel_w12(u, nv, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11); \
            uint64_t vb = sel_w12(v, nv, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11); \
            GVAR = eval_b2_u64(op, va, vb);                                             \
        }

    GEN_G12(0u, g0, p0);
    GEN_G12(1u, g1, p1);
    GEN_G12(2u, g2, p2);
    GEN_G12(3u, g3, p3);
    GEN_G12(4u, g4, p4);
    GEN_G12(5u, g5, p5);
    GEN_G12(6u, g6, p6);
    GEN_G12(7u, g7, p7);
    GEN_G12(8u, g8, p8);
    GEN_G12(9u, g9, p9);
    GEN_G12(10u, g10, p10);
    GEN_G12(11u, g11, p11);
    #undef GEN_G12

    uint64_t mask = domain_mask_u64(nv);
    uint64_t tt = sel_w12(nv + ng - 1u, nv, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11) & mask;
    uint64_t tgt = target_tt & mask;
    uint32_t h_pos = (uint32_t)__builtin_popcountll((tt ^ tgt) & mask);
    uint32_t h_neg = (uint32_t)__builtin_popcountll(((~tt) ^ tgt) & mask);
    uint32_t exact_hit = (h_pos == 0u) ? 1u : 0u;
    uint32_t neg_hit = (basis_id != 2u && h_neg == 0u) ? 1u : 0u;
    uint32_t hmin = (basis_id != 2u && h_neg < h_pos) ? h_neg : h_pos;
    if (hmin > 63u) hmin = 63u;

    uint32_t max_vfo = fo_v0;
    uint32_t min_vfo = fo_v0;
    if (nv > 1u) { if (fo_v1 > max_vfo) max_vfo = fo_v1; if (fo_v1 < min_vfo) min_vfo = fo_v1; }
    if (nv > 2u) { if (fo_v2 > max_vfo) max_vfo = fo_v2; if (fo_v2 < min_vfo) min_vfo = fo_v2; }
    if (nv > 3u) { if (fo_v3 > max_vfo) max_vfo = fo_v3; if (fo_v3 < min_vfo) min_vfo = fo_v3; }
    if (nv > 4u) { if (fo_v4 > max_vfo) max_vfo = fo_v4; if (fo_v4 < min_vfo) min_vfo = fo_v4; }
    if (nv > 5u) { if (fo_v5 > max_vfo) max_vfo = fo_v5; if (fo_v5 < min_vfo) min_vfo = fo_v5; }
    if (max_vfo > 15u) max_vfo = 15u;
    if (min_vfo > 15u) min_vfo = 15u;

    uint32_t var_mask = (1u << nv) - 1u;
    uint32_t orig_f2v = (uint32_t)__builtin_popcount(seen2 & var_mask);
    uint32_t orig_f2g = (uint32_t)__builtin_popcount(seen2 & (~var_mask));

    // 1. Best 1-variable constant restriction across all (var, val)
    uint32_t best_1v = 0u;
    int32_t best_dphi_1v = -100000;
    #pragma clang loop unroll(disable)
    for (uint32_t vi = 0u; vi < nv; vi++) {
        uint32_t r0 = eval_elim_and_pot_12(nv, ng, 1u << vi, 0u, 16u, 0u, 0u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
        uint32_t r1 = eval_elim_and_pot_12(nv, ng, 1u << vi, 1u << vi, 16u, 0u, 0u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
        uint32_t e0 = r0 & 0xFFu;
        uint32_t e1 = r1 & 0xFFu;
        if (e0 > best_1v) best_1v = e0;
        if (e1 > best_1v) best_1v = e1;
        int32_t d0 = compute_dphi(ng, orig_f2v, orig_f2g, n_xor, r0, w_g, w_in, w_fan2, w_xor);
        int32_t d1 = compute_dphi(ng, orig_f2v, orig_f2g, n_xor, r1, w_g, w_in, w_fan2, w_xor);
        if (d0 > best_dphi_1v) best_dphi_1v = d0;
        if (d1 > best_dphi_1v) best_dphi_1v = d1;
    }

    // 2. Best 2-variable constant restriction on top-gate pair (u0, v0)
    uint32_t u0 = (p0 >> 4) & 31u;
    uint32_t v0 = (p0 >> 10) & 31u;
    uint32_t best_2v_c = best_1v;
    int32_t best_dphi_2v = -100000;
    uint32_t pair_m = (1u << u0) | (1u << v0);
    #pragma clang loop unroll(disable)
    for (uint32_t ab = 0u; ab < 4u; ab++) {
        uint32_t vm = ((ab & 1u) ? (1u << u0) : 0u) | (((ab >> 1) & 1u) ? (1u << v0) : 0u);
        uint32_t r2 = eval_elim_and_pot_12(nv, ng, pair_m, vm, 16u, 0u, 0u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
        uint32_t e2 = r2 & 0xFFu;
        if (e2 > best_2v_c) best_2v_c = e2;
        int32_t d2 = compute_dphi(ng, orig_f2v, orig_f2g, n_xor, r2, w_g, w_in, w_fan2, w_xor);
        if (d2 > best_dphi_2v) best_dphi_2v = d2;
    }

    // 3. Best 1-equation affine substitution x_{v0} := x_{u0} ^ c (c in {0, 1}, dv = 1)
    uint32_t best_1v_aff = 0u;
    int32_t best_dphi_aff1 = -100000;
    #pragma clang loop unroll(disable)
    for (uint32_t c = 0u; c < 2u; c++) {
        uint32_t ra = eval_elim_and_pot_12(nv, ng, 0u, 0u, v0, u0, c, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
        uint32_t ea = ra & 0xFFu;
        if (ea > best_1v_aff) best_1v_aff = ea;
        int32_t da = compute_dphi(ng, orig_f2v, orig_f2g, n_xor, ra, w_g, w_in, w_fan2, w_xor);
        if (da > best_dphi_aff1) best_dphi_aff1 = da;
    }

    // 4. Opposite-bit MOD3-preserving affine substitution: x_{v0} := ~x_{u0} then free x_{u0} = b (dv = 2)
    // Note: x_{v0} = ~x_{u0} and x_{u0} = b is equivalent to (x_{u0}, x_{v0}) = (b, ~b) for constant elim,
    // PLUS any gate of form x_{u0} ^ x_{v0} becomes constant 1 even before setting u0!
    // In fact, on (b, ~b) BOTH u0 and v0 are fixed constants, so eval_elim_and_pot_12 on (b, ~b)
    // is ALREADY exact for the 2-step cascade! Record max over (0,1) and (1,0):
    uint32_t r_01 = eval_elim_and_pot_12(nv, ng, pair_m, (1u << v0), 16u, 0u, 0u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
    uint32_t r_10 = eval_elim_and_pot_12(nv, ng, pair_m, (1u << u0), 16u, 0u, 0u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
    uint32_t best_2v_aff = (r_01 & 0xFFu);
    if ((r_10 & 0xFFu) > best_2v_aff) best_2v_aff = (r_10 & 0xFFu);

    uint32_t pot_ok_1v  = (best_dphi_1v >= req_dphi_1v) ? 1u : 0u;
    uint32_t pot_ok_2v  = (best_dphi_2v >= req_dphi_2v) ? 1u : 0u;
    uint32_t pot_ok_aff = (best_dphi_aff1 >= req_dphi_1v) ? 1u : 0u;

    int32_t best_dphi_any = best_dphi_1v;
    if (best_dphi_aff1 > best_dphi_any) best_dphi_any = best_dphi_aff1;
    int32_t shifted = best_dphi_any + 2048;
    if (shifted < 0) shifted = 0;
    if (shifted > 4095) shifted = 4095;

    uint32_t g0_is_and = is_and_type_op(p0 & 15u);
    uint32_t g0_fo_c = (fo_g0 > 15u) ? 15u : fo_g0;
    uint32_t b1_c   = (best_1v > 15u) ? 15u : best_1v;
    uint32_t b2c_c  = (best_2v_c > 15u) ? 15u : best_2v_c;
    uint32_t b2a_c  = (best_2v_aff > 15u) ? 15u : best_2v_aff;
    uint32_t b1a_c  = (best_1v_aff > 15u) ? 15u : best_1v_aff;
    uint32_t nx_c   = (n_xor > 15u) ? 15u : n_xor;
    uint32_t f2v_c  = (orig_f2v > 15u) ? 15u : orig_f2v;
    uint32_t f2g_c  = (orig_f2g > 15u) ? 15u : orig_f2g;

    uint64_t meta_lo =
        ((uint64_t)exact_hit) |
        ((uint64_t)neg_hit << 1) |
        ((uint64_t)hmin << 2) |
        ((uint64_t)max_vfo << 8) |
        ((uint64_t)min_vfo << 12) |
        ((uint64_t)g0_is_and << 16) |
        ((uint64_t)g0_fo_c << 17) |
        ((uint64_t)b1_c << 21) |
        ((uint64_t)b2c_c << 25) |
        ((uint64_t)b2a_c << 29) |
        ((uint64_t)b1a_c << 33) |
        ((uint64_t)nx_c << 37) |
        ((uint64_t)f2v_c << 41) |
        ((uint64_t)f2g_c << 45) |
        ((uint64_t)pot_ok_1v << 49) |
        ((uint64_t)pot_ok_2v << 50) |
        ((uint64_t)pot_ok_aff << 51) |
        ((uint64_t)((uint32_t)shifted & 0xFFFu) << 52);

    uint32_t h32 = (uint32_t)(sm64_mix(tt ^ ((uint64_t)wid * 0x9E3779B97F4A7C15ULL)) & 0xFFFFFFFFULL);
    uint64_t hash_hi = ((uint64_t)h32) | ((tt & 0xFFFFFFFFULL) << 32);

    out_recs[gid].meta_lo = meta_lo;
    out_recs[gid].hash_hi = hash_hi;
}

// ---------------------------------------------------------------------------
// Kernel 2: bb3_hunt_a_pot_grid — Exact Potential-Vector Scorer over Minimal Circuits
// ---------------------------------------------------------------------------

KERNEL void bb3_hunt_a_pot_grid(
    const MinCircuit64* ckts,
    uint32_t n_ckts,
    const PotVec16* pots,
    uint32_t n_pots,
    uint32_t allow_affine_1v,
    int32_t req_slope_num,
    int32_t req_slope_den,
    PotScore16* out_scores
) {
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (gid >= n_pots) return;

    int32_t w_g    = pots[gid].w_g;
    int32_t w_in   = pots[gid].w_in;
    int32_t w_fan2 = pots[gid].w_fan2;
    int32_t w_xor  = pots[gid].w_xor;

    int32_t min_1v_scaled   = 1000000000;
    int32_t min_best_scaled = 1000000000;
    uint32_t pass_cnt       = 0u;
    uint32_t worst_idx      = 0u;

    #pragma clang loop unroll(disable)
    for (uint32_t ci = 0u; ci < n_ckts; ci++) {
        uint32_t nv = ckts[ci].n_vars;
        uint32_t ng = ckts[ci].n_gates;
        uint32_t p0  = ckts[ci].gates[0];
        uint32_t p1  = ckts[ci].gates[1];
        uint32_t p2  = ckts[ci].gates[2];
        uint32_t p3  = ckts[ci].gates[3];
        uint32_t p4  = ckts[ci].gates[4];
        uint32_t p5  = ckts[ci].gates[5];
        uint32_t p6  = ckts[ci].gates[6];
        uint32_t p7  = ckts[ci].gates[7];
        uint32_t p8  = ckts[ci].gates[8];
        uint32_t p9  = ckts[ci].gates[9];
        uint32_t p10 = ckts[ci].gates[10];
        uint32_t p11 = ckts[ci].gates[11];

        uint32_t orig_r = eval_elim_and_pot_12(nv, ng, 0u, 0u, 16u, 0u, 0u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
        uint32_t orig_f2v = (orig_r >> 8) & 0xFFu;
        uint32_t orig_f2g = (orig_r >> 16) & 0xFFu;
        uint32_t orig_xor = (orig_r >> 24) & 0xFFu;

        // Best 1-variable constant restriction
        int32_t best_1v_dphi = -1000000;
        #pragma clang loop unroll(disable)
        for (uint32_t vi = 0u; vi < nv; vi++) {
            uint32_t r0 = eval_elim_and_pot_12(nv, ng, 1u << vi, 0u, 16u, 0u, 0u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
            uint32_t r1 = eval_elim_and_pot_12(nv, ng, 1u << vi, 1u << vi, 16u, 0u, 0u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
            int32_t d0 = compute_dphi(ng, orig_f2v, orig_f2g, orig_xor, r0, w_g, w_in, w_fan2, w_xor);
            int32_t d1 = compute_dphi(ng, orig_f2v, orig_f2g, orig_xor, r1, w_g, w_in, w_fan2, w_xor);
            if (d0 > best_1v_dphi) best_1v_dphi = d0;
            if (d1 > best_1v_dphi) best_1v_dphi = d1;
        }

        // Optional 1-equation affine substitutions x_j = x_i ^ c
        if (allow_affine_1v != 0u) {
            #pragma clang loop unroll(disable)
            for (uint32_t vi = 0u; vi < nv; vi++) {
                #pragma clang loop unroll(disable)
                for (uint32_t vj = vi + 1u; vj < nv; vj++) {
                    uint32_t ra0 = eval_elim_and_pot_12(nv, ng, 0u, 0u, vj, vi, 0u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
                    uint32_t ra1 = eval_elim_and_pot_12(nv, ng, 0u, 0u, vj, vi, 1u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
                    int32_t da0 = compute_dphi(ng, orig_f2v, orig_f2g, orig_xor, ra0, w_g, w_in, w_fan2, w_xor);
                    int32_t da1 = compute_dphi(ng, orig_f2v, orig_f2g, orig_xor, ra1, w_g, w_in, w_fan2, w_xor);
                    if (da0 > best_1v_dphi) best_1v_dphi = da0;
                    if (da1 > best_1v_dphi) best_1v_dphi = da1;
                }
            }
        }

        // Best 2-variable constant restriction across all pairs (vi, vj)
        int32_t best_2v_dphi = -1000000;
        #pragma clang loop unroll(disable)
        for (uint32_t vi = 0u; vi < nv; vi++) {
            #pragma clang loop unroll(disable)
            for (uint32_t vj = vi + 1u; vj < nv; vj++) {
                uint32_t pm = (1u << vi) | (1u << vj);
                #pragma clang loop unroll(disable)
                for (uint32_t ab = 0u; ab < 4u; ab++) {
                    uint32_t vm = ((ab & 1u) ? (1u << vi) : 0u) | (((ab >> 1) & 1u) ? (1u << vj) : 0u);
                    uint32_t r2 = eval_elim_and_pot_12(nv, ng, pm, vm, 16u, 0u, 0u, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11);
                    int32_t d2 = compute_dphi(ng, orig_f2v, orig_f2g, orig_xor, r2, w_g, w_in, w_fan2, w_xor);
                    if (d2 > best_2v_dphi) best_2v_dphi = d2;
                }
            }
        }

        // Exact integer comparison scaled by 2 (no division!):
        //   1-var rate = 2 * best_1v_dphi, 2-var rate = best_2v_dphi
        int32_t best_2x = best_1v_dphi * 2;
        if (best_2v_dphi > best_2x) best_2x = best_2v_dphi;

        if (best_1v_dphi * 2 < min_1v_scaled) min_1v_scaled = best_1v_dphi * 2;
        if (best_2x < min_best_scaled) {
            min_best_scaled = best_2x;
            worst_idx = ci;
        }

        // Exact cross-multiplied threshold check:
        //   best_2x / (2 * w_g) >= req_slope_num / req_slope_den
        //   <=> best_2x * req_slope_den >= 2 * w_g * req_slope_num
        if (best_2x * req_slope_den >= 2 * w_g * req_slope_num) {
            pass_cnt++;
        }
    }

    out_scores[gid].min_dphi_1v_q10   = min_1v_scaled;
    out_scores[gid].min_dphi_best_q10 = min_best_scaled;
    out_scores[gid].pass_count        = pass_cnt;
    out_scores[gid].worst_ckt_idx     = worst_idx;
}
