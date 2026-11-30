// Frontier Track PvsNP — Bit-Sliced u64 Adversarial Circuit Falsifier,
// Gate-Elimination Case-Tree Probe & Razborov-Rudich PRG Naturalness Filter.
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO FP/BF16, ZERO LDS, ZERO scratch spills, ZERO integer divisions.
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//       -std=c++17 -Wall -Wextra -Werror kernels/bb3_pvsnp_falsifier.hip \
//       -o E:\math-big-bang-v2\hsaco\bb3_pvsnp_falsifier.hsaco

#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef int int32_t;

// ---------------------------------------------------------------------------
// Frozen ABI Structs (64 B CircuitDesc64, 16 B EvalOutRec)
// ---------------------------------------------------------------------------

struct alignas(64) CircuitDesc64 {
    uint32_t n_vars;      // 1..6
    uint32_t n_gates;     // 0..8
    uint32_t basis_id;    // 0=B2, 1=U2, 2=MON
    uint32_t out_wire;    // 0=const0, 1=const1, 2..2+n-1=inputs, 2+n..2+n+s-1=gates
    uint64_t expected_tt; // target truth table (masked to 2^n_vars bits)
    uint32_t gates[8];    // [3:0]=op, [11:4]=in1, [19:12]=in2, [31:20]=0
    uint64_t pad0;
};

struct alignas(16) EvalOutRec {
    uint64_t tt_out;
    uint32_t flags;       // bit0=acyclic_ok, bit1=basis_ok, bit2=out_ok, bit3=exact_match
    uint32_t hamming_dist;
};

static_assert(sizeof(CircuitDesc64) == 64, "CircuitDesc64 must be 64 B");
static_assert(sizeof(EvalOutRec) == 16, "EvalOutRec must be 16 B");

// Bit-sliced 64-input truth-table masks for variables x0..x5
static constexpr uint64_t TT_X0 = 0xAAAAAAAAAAAAAAAAULL;
static constexpr uint64_t TT_X1 = 0xCCCCCCCCCCCCCCCCULL;
static constexpr uint64_t TT_X2 = 0xF0F0F0F0F0F0F0F0ULL;
static constexpr uint64_t TT_X3 = 0xFF00FF00FF00FF00ULL;
static constexpr uint64_t TT_X4 = 0xFFFF0000FFFF0000ULL;
static constexpr uint64_t TT_X5 = 0xFFFFFFFF00000000ULL;

// Exact 6-variable ANF degree masks and MOD3 truth tables
static constexpr uint64_t DEG_GE2_MASK = 0xFFFFFFFEFFFEFEE8ULL;
static constexpr uint64_t DEG_GE3_MASK = 0xFFFEFEE8FEE8E880ULL;
static constexpr uint64_t DEG_GE5_MASK = 0xE880800080000000ULL;
static constexpr uint64_t MOD3_0_6VAR  = 0x8116166816686881ULL;
static constexpr uint64_t MOD3_1_6VAR  = 0x1668688168818116ULL;
static constexpr uint64_t MOD3_2_6VAR  = 0x6881811681161668ULL;

// ---------------------------------------------------------------------------
// Canonical 7-Round BLAKE3_u64("SG3:RNG", seed || epoch || kernel_id || work_id)
// Precomputed derive_key_context("SG3:RNG") chaining value matching gpu_runtime.py.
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

// Zero-division exact modulo for 1 <= m <= 16 on small x <= 63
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
// Zero-Scratch Bit-Sliced Boolean Circuit Evaluator (n_vars <= 6, n_gates <= 8)
// ---------------------------------------------------------------------------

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

DEV uint32_t is_valid_op_for_basis(uint32_t op, uint32_t basis_id) {
    if (op >= 16u) return 0u;
    if (basis_id == 0u) return 1u;                              // B2: all 16
    if (basis_id == 1u) return (op != 6u && op != 9u) ? 1u : 0u; // U2: B2 \ {XOR, XNOR}
    if (basis_id == 2u) return (op == 8u || op == 14u) ? 1u : 0u; // MON: {AND, OR}
    return 0u;
}

DEV uint64_t domain_mask_u64(uint32_t n_vars) {
    if (n_vars >= 6u) return 0xFFFFFFFFFFFFFFFFULL;
    uint32_t rows = 1u << n_vars;
    return (1ULL << rows) - 1ULL;
}

DEV uint64_t select_wire_u64(
    uint32_t w,
    uint32_t n_vars,
    uint64_t g0, uint64_t g1, uint64_t g2, uint64_t g3,
    uint64_t g4, uint64_t g5, uint64_t g6, uint64_t g7
) {
    if (w == 0u) return 0ULL;
    if (w == 1u) return 0xFFFFFFFFFFFFFFFFULL;
    if (w < 2u + n_vars) {
        uint32_t vi = w - 2u;
        uint64_t res = TT_X0;
        res = (vi == 1u) ? TT_X1 : res;
        res = (vi == 2u) ? TT_X2 : res;
        res = (vi == 3u) ? TT_X3 : res;
        res = (vi == 4u) ? TT_X4 : res;
        res = (vi == 5u) ? TT_X5 : res;
        return res;
    }
    uint32_t gi = w - (2u + n_vars);
    uint64_t res = g0;
    res = (gi == 1u) ? g1 : res;
    res = (gi == 2u) ? g2 : res;
    res = (gi == 3u) ? g3 : res;
    res = (gi == 4u) ? g4 : res;
    res = (gi == 5u) ? g5 : res;
    res = (gi == 6u) ? g6 : res;
    res = (gi == 7u) ? g7 : res;
    return res;
}

DEV uint32_t pick_nondeg_op(uint32_t basis_id, uint32_t r) {
    if (basis_id == 2u) {
        // MON: {AND=8, OR=14}
        return (r & 1u) ? 14u : 8u;
    }
    if (basis_id == 1u) {
        // U2 normal-form non-degenerate ops: {2, 4, 8, 14}
        uint32_t k = r & 3u;
        if (k == 0u) return 2u;
        if (k == 1u) return 4u;
        if (k == 2u) return 8u;
        return 14u;
    }
    // B2 normal-form non-degenerate ops: {2, 4, 6, 8, 14}
    uint32_t k = mod_small(r & 63u, 5u);
    if (k == 0u) return 2u;
    if (k == 1u) return 4u;
    if (k == 2u) return 6u;
    if (k == 3u) return 8u;
    return 14u;
}

DEV uint32_t is_and_type_op(uint32_t op) {
    // Non-degenerate AND-type ops have odd popcount (1 or 3 bits set in truth table)
    uint32_t pc = (uint32_t)__builtin_popcount(op & 15u);
    return (pc == 1u || pc == 3u) ? 1u : 0u;
}

// Compute exact eliminated gate count under a constant-wire bitmask `init_const_mask`
// (bits 0..13 represent wires: 0..n_vars-1 are inputs, n_vars..n_vars+n_gates-1 are gates).
// A gate is eliminated if EITHER input is constant (becoming constant or unary wire);
// it propagates constant-ness if BOTH inputs are constant OR (AND-type gate killed by
// its killing bit). Here we compute exact worst-case (sound) AND killing-value (for AND-type)
// elimination using bitmask propagation with zero scratch!
DEV uint32_t count_elim_under_fixed(
    uint32_t n_vars,
    uint32_t n_gates,
    uint32_t fixed_var_mask,
    uint32_t fixed_val_mask,
    uint32_t p0, uint32_t p1, uint32_t p2, uint32_t p3,
    uint32_t p4, uint32_t p5, uint32_t p6, uint32_t p7
) {
    uint32_t const_mask = fixed_var_mask;
    uint32_t val_mask   = fixed_val_mask;
    uint32_t elim_cnt   = 0u;

    #define STEP_ELIM(GIDX, PK)                                                       \
        if ((GIDX) < n_gates) {                                                       \
            uint32_t op  = (PK) & 15u;                                                \
            uint32_t u   = ((PK) >> 4) & 15u;                                         \
            uint32_t v   = ((PK) >> 8) & 15u;                                         \
            uint32_t cu  = (const_mask >> u) & 1u;                                    \
            uint32_t cv  = (const_mask >> v) & 1u;                                    \
            uint32_t vu  = (val_mask >> u) & 1u;                                      \
            uint32_t vv  = (val_mask >> v) & 1u;                                      \
            uint32_t gw  = n_vars + (GIDX);                                           \
            if (cu && cv) {                                                           \
                elim_cnt++;                                                           \
                const_mask |= (1u << gw);                                             \
                uint32_t ob = (op >> ((vu << 1) | vv)) & 1u;                          \
                if (ob) val_mask |= (1u << gw);                                       \
            } else if (cu) {                                                          \
                elim_cnt++;                                                           \
                uint32_t b0 = (op >> (vu << 1)) & 1u;                                 \
                uint32_t b1 = (op >> ((vu << 1) | 1u)) & 1u;                          \
                if (b0 == b1) {                                                       \
                    const_mask |= (1u << gw);                                         \
                    if (b0) val_mask |= (1u << gw);                                   \
                }                                                                     \
            } else if (cv) {                                                          \
                elim_cnt++;                                                           \
                uint32_t b0 = (op >> vv) & 1u;                                        \
                uint32_t b1 = (op >> (2u | vv)) & 1u;                                 \
                if (b0 == b1) {                                                       \
                    const_mask |= (1u << gw);                                         \
                    if (b0) val_mask |= (1u << gw);                                   \
                }                                                                     \
            }                                                                         \
        }

    STEP_ELIM(0u, p0);
    STEP_ELIM(1u, p1);
    STEP_ELIM(2u, p2);
    STEP_ELIM(3u, p3);
    STEP_ELIM(4u, p4);
    STEP_ELIM(5u, p5);
    STEP_ELIM(6u, p6);
    STEP_ELIM(7u, p7);
    #undef STEP_ELIM

    return elim_cnt;
}

// ---------------------------------------------------------------------------
// Kernel 1: bb3_pvsnp_eval_batch — Exact Explicit Circuit Batch Evaluator
// ---------------------------------------------------------------------------

KERNEL void bb3_pvsnp_eval_batch(
    const CircuitDesc64* circuits,
    uint32_t count,
    EvalOutRec* out_recs
) {
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (gid >= count) return;

    const CircuitDesc64* c = &circuits[gid];
    uint32_t nv = c->n_vars;
    uint32_t ng = c->n_gates;
    uint32_t bid = c->basis_id;

    uint32_t acyclic_ok = (nv >= 1u && nv <= 6u && ng <= 8u) ? 1u : 0u;
    uint32_t basis_ok   = (bid <= 2u) ? 1u : 0u;

    uint64_t g0 = 0ULL, g1 = 0ULL, g2 = 0ULL, g3 = 0ULL;
    uint64_t g4 = 0ULL, g5 = 0ULL, g6 = 0ULL, g7 = 0ULL;

    #define EVAL_G(IDX, GVAR)                                                        \
        if (acyclic_ok && (IDX) < ng) {                                              \
            uint32_t gw = c->gates[(IDX)];                                           \
            uint32_t op = gw & 0xFu;                                                 \
            uint32_t u  = (gw >> 4) & 0xFFu;                                         \
            uint32_t v  = (gw >> 12) & 0xFFu;                                        \
            uint32_t lim = 2u + nv + (IDX);                                          \
            if (u >= lim || v >= lim) acyclic_ok = 0u;                               \
            if (!is_valid_op_for_basis(op, bid)) basis_ok = 0u;                      \
            if (acyclic_ok) {                                                        \
                uint64_t va = select_wire_u64(u, nv, g0, g1, g2, g3, g4, g5, g6, g7);\
                uint64_t vb = select_wire_u64(v, nv, g0, g1, g2, g3, g4, g5, g6, g7);\
                GVAR = eval_b2_u64(op, va, vb);                                      \
            }                                                                        \
        }

    EVAL_G(0u, g0);
    EVAL_G(1u, g1);
    EVAL_G(2u, g2);
    EVAL_G(3u, g3);
    EVAL_G(4u, g4);
    EVAL_G(5u, g5);
    EVAL_G(6u, g6);
    EVAL_G(7u, g7);
    #undef EVAL_G

    uint32_t ow = c->out_wire;
    uint32_t out_ok = (acyclic_ok && ow < (2u + nv + ng)) ? 1u : 0u;
    uint64_t mask = (nv >= 1u && nv <= 6u) ? domain_mask_u64(nv) : 0ULL;
    uint64_t tt = out_ok ? (select_wire_u64(ow, nv, g0, g1, g2, g3, g4, g5, g6, g7) & mask) : 0ULL;
    uint64_t exp_tt = c->expected_tt & mask;
    uint32_t hdist = (uint32_t)__builtin_popcountll((tt ^ exp_tt) & mask);
    uint32_t exact_match = (acyclic_ok && basis_ok && out_ok && (hdist == 0u)) ? 1u : 0u;

    out_recs[gid].tt_out = tt;
    out_recs[gid].flags = (acyclic_ok) | (basis_ok << 1) | (out_ok << 2) | (exact_match << 3);
    out_recs[gid].hamming_dist = hdist;
}

// ---------------------------------------------------------------------------
// Kernel 2: bb3_pvsnp_falsify_hunt — Bit-Sliced RNG Counterexample & Gate-Elim Probe
// ---------------------------------------------------------------------------

KERNEL void bb3_pvsnp_falsify_hunt(
    uint64_t seed,
    uint64_t epoch,
    uint32_t n_vars,
    uint32_t n_gates,
    uint32_t basis_id,
    uint32_t start_work_id,
    uint32_t count,
    uint64_t target_tt,
    uint64_t* out_packed
) {
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (gid >= count) return;

    uint32_t wid = start_work_id + gid;
    uint32_t nv = (n_vars < 2u) ? 2u : ((n_vars > 6u) ? 6u : n_vars);
    uint32_t ng = (n_gates < 1u) ? 1u : ((n_gates > 8u) ? 8u : n_gates);

    uint64_t rng = bb3_sg3_rng_seed(seed, epoch, 1ULL, (uint64_t)wid);

    uint64_t g0 = 0ULL, g1 = 0ULL, g2 = 0ULL, g3 = 0ULL;
    uint64_t g4 = 0ULL, g5 = 0ULL, g6 = 0ULL, g7 = 0ULL;
    uint32_t p0 = 0u, p1 = 0u, p2 = 0u, p3 = 0u;
    uint32_t p4 = 0u, p5 = 0u, p6 = 0u, p7 = 0u;

    uint32_t fo_v0 = 0u, fo_v1 = 0u, fo_v2 = 0u, fo_v3 = 0u, fo_v4 = 0u, fo_v5 = 0u;
    uint32_t fo_g0 = 0u;

    #define GEN_G(IDX, GVAR, PVAR)                                                    \
        if ((IDX) < ng) {                                                             \
            uint64_t draw = sm64_next(rng);                                           \
            uint32_t avail = nv + (IDX);                                              \
            uint32_t u = mod_small((uint32_t)(draw & 63ULL), avail);                  \
            uint32_t v_raw = mod_small((uint32_t)((draw >> 8) & 63ULL), avail - 1u);  \
            uint32_t v = (v_raw >= u) ? (v_raw + 1u) : v_raw;                         \
            if (u > v) { uint32_t t = u; u = v; v = t; }                              \
            uint32_t op = pick_nondeg_op(basis_id, (uint32_t)((draw >> 16) & 63ULL)); \
            PVAR = op | (u << 4) | (v << 8);                                          \
            if (u == 0u) fo_v0++; if (v == 0u) fo_v0++;                               \
            if (u == 1u) fo_v1++; if (v == 1u) fo_v1++;                               \
            if (u == 2u) fo_v2++; if (v == 2u) fo_v2++;                               \
            if (u == 3u) fo_v3++; if (v == 3u) fo_v3++;                               \
            if (u == 4u) fo_v4++; if (v == 4u) fo_v4++;                               \
            if (u == 5u) fo_v5++; if (v == 5u) fo_v5++;                               \
            if ((IDX) > 0u && (u == nv || v == nv)) fo_g0++;                          \
            uint64_t va = select_wire_u64(2u + u, nv, g0, g1, g2, g3, g4, g5, g6, g7);\
            uint64_t vb = select_wire_u64(2u + v, nv, g0, g1, g2, g3, g4, g5, g6, g7);\
            GVAR = eval_b2_u64(op, va, vb);                                           \
        }

    GEN_G(0u, g0, p0);
    GEN_G(1u, g1, p1);
    GEN_G(2u, g2, p2);
    GEN_G(3u, g3, p3);
    GEN_G(4u, g4, p4);
    GEN_G(5u, g5, p5);
    GEN_G(6u, g6, p6);
    GEN_G(7u, g7, p7);
    #undef GEN_G

    uint64_t mask = domain_mask_u64(nv);
    uint64_t tt = select_wire_u64(2u + nv + (ng - 1u), nv, g0, g1, g2, g3, g4, g5, g6, g7) & mask;
    uint64_t tgt = target_tt & mask;
    uint32_t h_pos = (uint32_t)__builtin_popcountll((tt ^ tgt) & mask);
    uint32_t h_neg = (uint32_t)__builtin_popcountll(((~tt) ^ tgt) & mask);
    uint32_t exact_hit = (h_pos == 0u) ? 1u : 0u;
    uint32_t neg_hit = (basis_id != 2u && h_neg == 0u) ? 1u : 0u;
    uint32_t hmin = (basis_id != 2u && h_neg < h_pos) ? h_neg : h_pos;
    if (hmin > 63u) hmin = 63u;

    uint32_t max_fo = fo_v0;
    if (fo_v1 > max_fo) max_fo = fo_v1;
    if (fo_v2 > max_fo) max_fo = fo_v2;
    if (fo_v3 > max_fo) max_fo = fo_v3;
    if (fo_v4 > max_fo) max_fo = fo_v4;
    if (fo_v5 > max_fo) max_fo = fo_v5;
    if (max_fo > 15u) max_fo = 15u;

    // Best 1-variable constant restriction elimination across all (var, val)
    uint32_t best_1 = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t vi = 0u; vi < nv; vi++) {
        uint32_t e0 = count_elim_under_fixed(nv, ng, 1u << vi, 0u, p0, p1, p2, p3, p4, p5, p6, p7);
        uint32_t e1 = count_elim_under_fixed(nv, ng, 1u << vi, 1u << vi, p0, p1, p2, p3, p4, p5, p6, p7);
        if (e0 > best_1) best_1 = e0;
        if (e1 > best_1) best_1 = e1;
    }

    // Best 2-variable restriction elimination on (v0, v1) with all 4 assignments
    uint32_t best_2 = best_1;
    uint32_t u0 = (p0 >> 4) & 15u;
    uint32_t v0 = (p0 >> 8) & 15u;
    uint32_t pair_m = (1u << u0) | (1u << v0);
    #pragma clang loop unroll(disable)
    for (uint32_t ab = 0u; ab < 4u; ab++) {
        uint32_t vm = ((ab & 1u) ? (1u << u0) : 0u) | (((ab >> 1) & 1u) ? (1u << v0) : 0u);
        uint32_t e2 = count_elim_under_fixed(nv, ng, pair_m, vm, p0, p1, p2, p3, p4, p5, p6, p7);
        if (e2 > best_2) best_2 = e2;
    }

    uint32_t g0_meta = is_and_type_op(p0 & 15u) | ((fo_g0 > 7u ? 7u : fo_g0) << 1);
    uint32_t h32 = (uint32_t)(sm64_mix(tt ^ ((uint64_t)wid * 0x9E3779B97F4A7C15ULL)) & 0xFFFFFFFFULL);

    uint64_t packed =
        ((uint64_t)exact_hit) |
        ((uint64_t)neg_hit << 1) |
        ((uint64_t)hmin << 2) |
        ((uint64_t)max_fo << 8) |
        ((uint64_t)(g0_meta & 15u) << 12) |
        ((uint64_t)(best_1 & 0xFFu) << 16) |
        ((uint64_t)(best_2 & 0xFFu) << 24) |
        ((uint64_t)h32 << 32);

    out_packed[gid] = packed;
}

// ---------------------------------------------------------------------------
// Kernel 3: bb3_pvsnp_rr_naturalness — Razborov-Rudich PRG Non-Naturalness Filter
// ---------------------------------------------------------------------------

DEV uint64_t eval_small_arx_prg_tt(uint32_t k0, uint32_t k1) {
    // 2-round BLAKE3-quarter-round ARX mixer evaluated on all 64 inputs x in 0..63
    uint64_t tt = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < 64u; x++) {
        uint32_t a = x ^ k0;
        uint32_t b = k1 ^ 0xBB67AE85u;
        uint32_t c = 0x3C6EF372u + (x * 0x9E3779B9u);
        uint32_t d = 0xA54FF53Au ^ k0;
        B3_G(a, b, c, d, k0, k1);
        B3_G(a, b, c, d, k1 ^ x, k0 + x);
        uint32_t bit = (a ^ b ^ c ^ d) & 1u;
        if (bit) tt |= (1ULL << x);
    }
    return tt;
}

DEV uint32_t compute_total_influence_6var(uint64_t tt) {
    uint32_t inf = 0u;
    inf += (uint32_t)__builtin_popcountll((tt ^ (tt >> 1))  & 0x5555555555555555ULL) << 1;
    inf += (uint32_t)__builtin_popcountll((tt ^ (tt >> 2))  & 0x3333333333333333ULL) << 1;
    inf += (uint32_t)__builtin_popcountll((tt ^ (tt >> 4))  & 0x0F0F0F0F0F0F0F0FULL) << 1;
    inf += (uint32_t)__builtin_popcountll((tt ^ (tt >> 8))  & 0x00FF00FF00FF00FFULL) << 1;
    inf += (uint32_t)__builtin_popcountll((tt ^ (tt >> 16)) & 0x0000FFFF0000FFFFULL) << 1;
    inf += (uint32_t)__builtin_popcountll((tt ^ (tt >> 32)) & 0x00000000FFFFFFFFULL) << 1;
    return inf;
}

KERNEL void bb3_pvsnp_rr_naturalness(
    uint64_t seed,
    uint64_t epoch,
    uint32_t stream_mode,
    uint32_t start_work_id,
    uint32_t count,
    uint32_t* out_prop_masks
) {
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (gid >= count) return;

    uint32_t wid = start_work_id + gid;
    uint64_t rng = bb3_sg3_rng_seed(seed, epoch, 2ULL + (uint64_t)stream_mode, (uint64_t)wid);
    uint64_t draw = sm64_next(rng);

    uint64_t tt = 0ULL;
    if (stream_mode == 0u) {
        tt = draw;
    } else {
        uint32_t k0 = (uint32_t)(draw & 0xFFFFFFFFULL);
        uint32_t k1 = (uint32_t)(draw >> 32);
        tt = eval_small_arx_prg_tt(k0, k1);
    }

    // Exact 6-variable ANF (Mobius transform over GF(2)^6 in 6 bit-ops)
    uint64_t anf = tt;
    anf ^= (anf & 0x5555555555555555ULL) << 1;
    anf ^= (anf & 0x3333333333333333ULL) << 2;
    anf ^= (anf & 0x0F0F0F0F0F0F0F0FULL) << 4;
    anf ^= (anf & 0x00FF00FF00FF00FFULL) << 8;
    anf ^= (anf & 0x0000FFFF0000FFFFULL) << 16;
    anf ^= (anf & 0x00000000FFFFFFFFULL) << 32;

    uint32_t pop = (uint32_t)__builtin_popcountll(tt);
    uint32_t tot_inf = compute_total_influence_6var(tt);

    uint32_t pmask = 0u;
    if ((anf & DEG_GE3_MASK) != 0ULL) pmask |= (1u << 0);                   // P0: ANF deg >= 3
    if ((anf & DEG_GE5_MASK) != 0ULL) pmask |= (1u << 1);                   // P1: ANF deg >= 5
    if (tot_inf >= 128u)              pmask |= (1u << 2);                   // P2: High influence
    if ((anf & DEG_GE2_MASK) != 0ULL) pmask |= (1u << 3);                   // P3: Non-affine
    if (pop >= 24u && pop <= 40u)     pmask |= (1u << 4);                   // P4: Near-balanced
    if (tt == MOD3_0_6VAR || tt == MOD3_1_6VAR || tt == MOD3_2_6VAR) {
        pmask |= (1u << 5);                                                 // P5: Exact MOD3 (non-large!)
    }

    out_prop_masks[gid] = pmask;
}
