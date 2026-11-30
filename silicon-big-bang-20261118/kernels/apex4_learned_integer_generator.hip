// Pure-Silicon Mathematical "Big Bang" — Apex 4 (Epochs 85..88) Kernel Suite
// (`kernels/apex4_learned_integer_generator.hip`:
//   4A: On-GPU Pure-Integer `Q16` (`sum == 65,536`) Cross-Entropy Policy Learner
//       over `32` Generations x `4,096` `64D` Trajectories (`131,072` Rollouts) on
//       Polar `zeta(s)` (`q = 1`) & Pole-Free `L(s, chi_4)` (`q = 4`), Judged at
//       Every Step by the Exact `S512` (`2^-192`) Certified Interval Evaluator!
//   4B: `16,384`-Tree (`8,192` Unlearned Uniform vs `8,192` Learned `Q16` Bigram)
//       Multi-Depth (`Depth 2..5`) Recursive AST `256`-Point `128`-Bit Semantic
//       Signature Engine for Autonomous Conjecture Synthesis Judged by `lean.exe`!).
//
// Zero non-integer types or instructions exist anywhere in this file.
// Mandatory Scope Note: Finite-width / bounded-prime-power Weil or Dirichlet
// positivity certificates say nothing about the zeros of zeta(s) or L(s, chi) over Q;
// every learned candidate is untrusted until verified by the exact checker / Lean 4.

#if defined(BB_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <thread>
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
#define __shared__ __attribute__((shared))
#define BB_SYNC() do { \
    __builtin_amdgcn_fence(__ATOMIC_SEQ_CST, "agent"); \
    __builtin_amdgcn_s_barrier(); \
    __builtin_amdgcn_fence(__ATOMIC_SEQ_CST, "agent"); \
} while (0)
typedef unsigned char uint8_t;
typedef signed char int8_t;
typedef unsigned short uint16_t;
typedef short int16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#endif

static constexpr uint32_t A4_DIM       = 64u;
static constexpr uint32_t A4_ACTIONS   = 9u;    // {-4, -3, -2, -1, 0, +1, +2, +3, +4}
static constexpr uint32_t A4_HALF_POP  = 2048u;
static constexpr uint32_t A4_POP       = 4096u;
static constexpr uint32_t A4_ELITE_K   = 64u;
static constexpr uint32_t A4_GENS      = 32u;
static constexpr uint32_t A4_MAX_INSNS = 16u;
static constexpr uint32_t A4_N_TREES   = 16384u;
static constexpr uint32_t A4_N_PROBES  = 256u;

static constexpr uint64_t BB_MAX_VAL = (1ULL << 62) - 1ULL;
static constexpr uint64_t BB_OVF_VAL = 0xFFFFFFFFFFFFFFFFULL;

// ===========================================================================
// Part I: `S512` (`2^-192`) Exact Certified Interval Arithmetic & Rayleigh Comparator
// ===========================================================================
struct S512 {
    uint64_t w[8];
};
static_assert(sizeof(S512) == 64, "S512 must be 64 bytes");

struct S576 {
    uint64_t w[9]; // unsigned `576`-bit product `q_lo * norm_sq` for exact cross-multiply!
};

DEV S512 s512_zero() {
    S512 z;
    for (uint32_t i = 0u; i < 8u; ++i) z.w[i] = 0ULL;
    return z;
}

DEV bool s512_is_neg(const S512& a) { return (a.w[7] >> 63u) != 0ULL; }

DEV bool s512_is_zero(const S512& a) {
    uint64_t acc = 0ULL;
    for (uint32_t i = 0u; i < 8u; ++i) acc |= a.w[i];
    return acc == 0ULL;
}

DEV bool s512_is_pos(const S512& a) { return !s512_is_neg(a) && !s512_is_zero(a); }

DEV S512 s512_add(const S512& a, const S512& b) {
    S512 r;
    uint64_t c = 0ULL;
    for (uint32_t i = 0u; i < 8u; ++i) {
        uint64_t s1 = a.w[i] + b.w[i];
        uint64_t c1 = (s1 < a.w[i]) ? 1ULL : 0ULL;
        uint64_t s2 = s1 + c;
        uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
        r.w[i] = s2;
        c = c1 | c2;
    }
    return r;
}

DEV S512 s512_neg(const S512& a) {
    S512 inv;
    for (uint32_t i = 0u; i < 8u; ++i) inv.w[i] = ~a.w[i];
    S512 one = s512_zero();
    one.w[0] = 1ULL;
    return s512_add(inv, one);
}

DEV S512 s512_sub(const S512& a, const S512& b) { return s512_add(a, s512_neg(b)); }

DEV S512 s512_mul_u32(const S512& a, uint32_t m) {
    S512 acc = s512_zero();
    S512 cur = a;
    uint32_t v = m;
    while (v != 0u) {
        if ((v & 1u) != 0u) acc = s512_add(acc, cur);
        cur = s512_add(cur, cur);
        v >>= 1u;
    }
    return acc;
}

DEV void mul64_u128_a4(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
    uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32u;
    uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32u;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    lo = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    hi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
}

DEV S576 u512_mul_u32_exact(const S512& q, uint32_t m) {
    S576 r;
    uint64_t carry = 0ULL;
    uint64_t m64 = static_cast<uint64_t>(m);
    for (uint32_t i = 0u; i < 8u; ++i) {
        uint64_t lo, hi;
        mul64_u128_a4(q.w[i], m64, lo, hi);
        uint64_t s = lo + carry;
        uint64_t c = (s < lo) ? 1ULL : 0ULL;
        r.w[i] = s;
        carry  = hi + c;
    }
    r.w[8] = carry;
    return r;
}

// Returns true iff `(qa / na) < (qb / nb)` (or equal and `idx_a < idx_b`) for positive `qa, qb`!
DEV bool rayleigh_strictly_beats(
    const S512& qa, uint32_t na, uint32_t idx_a,
    const S512& qb, uint32_t nb, uint32_t idx_b)
{
    S576 lhs = u512_mul_u32_exact(qa, nb);
    S576 rhs = u512_mul_u32_exact(qb, na);
    for (int k = 8; k >= 0; --k) {
        if (lhs.w[k] != rhs.w[k]) return lhs.w[k] < rhs.w[k];
    }
    return idx_a < idx_b;
}

DEV uint64_t splitmix64_a4(uint64_t& state) {
    state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = state;
    z = (z ^ (z >> 30u)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27u)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31u);
}

// Exact certified `S512` lower bound on `c^T W c` from Toeplitz lag intervals `[lags_lo, lags_hi]`
DEV S512 eval_weil64_s512_lo(
    const int8_t* c,
    const S512* lags_lo,
    const S512* lags_hi,
    uint32_t& norm_sq_out)
{
    uint32_t r0 = 0u;
    for (uint32_t i = 0u; i < A4_DIM; ++i) {
        int32_t v = static_cast<int32_t>(c[i]);
        r0 += static_cast<uint32_t>(v * v);
    }
    norm_sq_out = r0;
    S512 acc = s512_mul_u32(lags_lo[0], r0);

    for (uint32_t d = 1u; d < A4_DIM; ++d) {
        int32_t rd = 0;
        for (uint32_t i = 0u; i + d < A4_DIM; ++i) {
            rd += static_cast<int32_t>(c[i]) * static_cast<int32_t>(c[i + d]);
        }
        int32_t two_rd = 2 * rd;
        if (two_rd > 0) {
            acc = s512_add(acc, s512_mul_u32(lags_lo[d], static_cast<uint32_t>(two_rd)));
        } else if (two_rd < 0) {
            acc = s512_sub(acc, s512_mul_u32(lags_hi[d], static_cast<uint32_t>(-two_rd)));
        }
    }
    return acc;
}

struct A4RolloutOut {
    S512     q_lo;
    uint32_t norm_sq;
    uint32_t certified_pos;
    int8_t   c[A4_DIM];
    uint32_t pad[6];
};
static_assert(sizeof(A4RolloutOut) == 160, "A4RolloutOut must be 160 bytes");

struct ParamsA4Rollout {
    const uint32_t* policy_q16; // `2 * 64 * 9 = 1,152` uint32s (`sum == 65,536` per row)
    const S512*     zeta_lags_lo;
    const S512*     zeta_lags_hi;
    const S512*     chi4_lags_lo;
    const S512*     chi4_lags_hi;
    A4RolloutOut*   rollouts;   // `4,096` rollouts (`0..2047` zeta, `2048..4095` chi4)
    uint32_t        gen_idx;
    uint32_t        pad;
};

DEV void a4_sample_and_eval_one(
    uint32_t rid,
    uint32_t gen_idx,
    const uint32_t* policy_q16,
    const S512* zeta_lo, const S512* zeta_hi,
    const S512* chi4_lo, const S512* chi4_hi,
    A4RolloutOut& out)
{
    uint32_t fam = (rid >= A4_HALF_POP) ? 1u : 0u;
    const uint32_t* pol = policy_q16 + fam * (A4_DIM * A4_ACTIONS);
    uint64_t rng = (static_cast<uint64_t>(gen_idx + 1u) << 32u)
                 ^ (static_cast<uint64_t>(rid) * 0xD1B54A32D192ED03ULL + 0xABC98388FB8FAC03ULL);

    bool nonzero = false;
    for (uint32_t d = 0u; d < A4_DIM; ++d) {
        uint32_t u16 = static_cast<uint32_t>(splitmix64_a4(rng) & 0xFFFFULL);
        uint32_t cdf = 0u;
        uint32_t chosen = A4_ACTIONS - 1u;
        const uint32_t* row = pol + d * A4_ACTIONS;
        for (uint32_t a = 0u; a < A4_ACTIONS; ++a) {
            cdf += row[a];
            if (u16 < cdf) {
                chosen = a;
                break;
            }
        }
        int8_t v = static_cast<int8_t>(static_cast<int32_t>(chosen) - 4);
        out.c[d] = v;
        if (v != 0) nonzero = true;
    }
    if (!nonzero) {
        out.c[31] = 1;
        out.c[32] = -1;
    }

    uint32_t nsq = 0u;
    S512 qlo = (fam == 0u)
        ? eval_weil64_s512_lo(out.c, zeta_lo, zeta_hi, nsq)
        : eval_weil64_s512_lo(out.c, chi4_lo, chi4_hi, nsq);
    out.q_lo          = qlo;
    out.norm_sq       = nsq;
    out.certified_pos = s512_is_pos(qlo) ? 1u : 0u;
    for (uint32_t z = 0u; z < 6u; ++z) out.pad[z] = 0u;
}

KERNEL void k_a4a_cem_rollout_eval(ParamsA4Rollout p) {
#if !defined(BB_HOST_MAIN)
    uint32_t rid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (rid < A4_POP) {
        a4_sample_and_eval_one(
            rid, p.gen_idx, p.policy_q16,
            p.zeta_lags_lo, p.zeta_lags_hi, p.chi4_lags_lo, p.chi4_lags_hi,
            p.rollouts[rid]
        );
    }
#else
    (void)p;
#endif
}

struct ParamsA4Update {
    uint32_t*           policy_q16;
    const A4RolloutOut* rollouts;
    A4RolloutOut*       gen_best_out; // `A4_GENS * 2` records (`[gen * 2 + fam]`)
    uint32_t*           all_pos_accum;// `2` counters accumulating certified_pos across all gens!
    uint32_t            gen_idx;
    uint32_t            pad;
};

DEV void a4_update_row_q16(uint32_t* row, const uint32_t* cnt) {
    uint32_t updated[A4_ACTIONS];
    uint32_t sum = 0u;
    uint32_t best_a = 0u;
    for (uint32_t a = 0u; a < A4_ACTIONS; ++a) {
        uint32_t target = cnt[a] * 1024u; // `64 * 1024 == 65,536`!
        uint32_t v = (row[a] + target) >> 1u;
        if (v < 64u) v = 64u;
        updated[a] = v;
        sum += v;
        if (v > updated[best_a]) best_a = a;
    }
    if (sum < 65536u) {
        updated[best_a] += (65536u - sum);
    } else if (sum > 65536u) {
        updated[best_a] -= (sum - 65536u);
    }
    for (uint32_t a = 0u; a < A4_ACTIONS; ++a) row[a] = updated[a];
}

KERNEL void k_a4a_cem_policy_update(ParamsA4Update p) {
#if !defined(BB_HOST_MAIN)
    __shared__ uint32_t sh_elites[A4_ELITE_K];
    __shared__ uint32_t sh_pos_cnt[256];

    uint32_t fam = __builtin_amdgcn_workgroup_id_x();
    uint32_t tid = __builtin_amdgcn_workitem_id_x();
    if (fam >= 2u || p.gen_idx >= A4_GENS) return;

    const A4RolloutOut* fam_rolls = p.rollouts + fam * A4_HALF_POP;
    uint32_t local_pos = 0u;

    for (uint32_t i = tid; i < A4_HALF_POP; i += 256u) {
        local_pos += fam_rolls[i].certified_pos;
        uint32_t better = 0u;
        const S512& qi  = fam_rolls[i].q_lo;
        uint32_t ni     = fam_rolls[i].norm_sq;
        for (uint32_t j = 0u; j < A4_HALF_POP; ++j) {
            if (j == i) continue;
            if (rayleigh_strictly_beats(fam_rolls[j].q_lo, fam_rolls[j].norm_sq, j, qi, ni, i)) {
                ++better;
                if (better >= A4_ELITE_K) break;
            }
        }
        if (better == 0u) {
            p.gen_best_out[p.gen_idx * 2u + fam] = fam_rolls[i];
        }
        if (better < A4_ELITE_K) {
            sh_elites[better] = i;
        }
    }
    sh_pos_cnt[tid] = local_pos;
    BB_SYNC();

    if (tid == 0u) {
        uint32_t tot_p = 0u;
        for (uint32_t k = 0u; k < 256u; ++k) tot_p += sh_pos_cnt[k];
        p.all_pos_accum[fam] += tot_p;
    }

    if (tid < A4_DIM) {
        uint32_t cnt[A4_ACTIONS] = {0u};
        for (uint32_t e = 0u; e < A4_ELITE_K; ++e) {
            int32_t val = static_cast<int32_t>(fam_rolls[sh_elites[e]].c[tid]);
            uint32_t act = static_cast<uint32_t>(val + 4);
            if (act < A4_ACTIONS) cnt[act] += 1u;
        }
        uint32_t* row = p.policy_q16 + fam * (A4_DIM * A4_ACTIONS) + tid * A4_ACTIONS;
        a4_update_row_q16(row, cnt);
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Part II: Multi-Depth (`Depth 2..5`) Learned vs Unlearned AST `256`-Point
//          Semantic Signature Engine (`k_a4b_learned_ast_eval_256`)
// ===========================================================================
enum OpKindA4 : uint8_t {
    OPK_CONST0 = 0,
    OPK_CONST1 = 1,
    OPK_VAR0   = 2,
    OPK_VAR1   = 3,
    OPK_VAR2   = 4,
    OPK_SCAN0  = 5,
    OPK_SCAN1  = 6,
    OPK_BINREC = 7
};

struct PrimOpA4 {
    uint8_t  kind;
    uint8_t  arity;
    uint16_t mux_cost;
    uint32_t param;
    uint32_t arena_id;
    uint32_t pad;
};
static_assert(sizeof(PrimOpA4) == 16, "PrimOpA4 must be 16 bytes");

struct MiniDagA4 {
    uint8_t  mode;
    uint8_t  op1;
    uint8_t  op2;
    uint8_t  leaf_a;
    uint8_t  leaf_b;
    uint8_t  leaf_c;
    uint16_t cost;
};
static_assert(sizeof(MiniDagA4) == 8, "MiniDagA4 must be 8 bytes");

struct BinRecDefA4 {
    MiniDagA4 base_dag;
    MiniDagA4 step0_dag;
    MiniDagA4 step1_dag;
    uint32_t  arena_id;
    uint32_t  pad;
};
static_assert(sizeof(BinRecDefA4) == 32, "BinRecDefA4 must be 32 bytes");

struct AstInsn {
    uint8_t kind; // 0 = const(`op`), 1 = var(`op`), 2 = primop(`op`, reg[`l`], reg[`r`])
    uint8_t op;
    uint8_t l;
    uint8_t r;
};
static_assert(sizeof(AstInsn) == 4, "AstInsn must be 4 bytes");

struct FlatAst16 {
    uint8_t  n_insns;
    uint8_t  tree_depth;
    uint8_t  is_learned;
    uint8_t  pad0;
    uint32_t pad1;
    AstInsn  insns[A4_MAX_INSNS];
};
static_assert(sizeof(FlatAst16) == 72, "FlatAst16 must be 72 bytes");

struct A4TreeSigOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t ovf_cnt;
    uint32_t is_const;
    uint64_t first_val;
};
static_assert(sizeof(A4TreeSigOut) == 32, "A4TreeSigOut must be 32 bytes");

DEV uint32_t bitlen64_a4(uint64_t x) {
    if (x == 0ULL) return 0u;
    return 64u - static_cast<uint32_t>(__builtin_clzll(x));
}

DEV uint64_t eval_transducer_a4(uint32_t cfg, uint64_t x, uint64_t y) {
    uint32_t out_tt = cfg & 0xFFu;
    uint32_t st_tt  = (cfg >> 8u) & 0xFFu;
    uint32_t s      = (cfg >> 16u) & 1u;
    uint32_t tail   = (cfg >> 17u) & 1u;
    uint32_t mode   = (cfg >> 18u) & 1u;

    if (mode == 1u) {
        uint64_t u = x | y;
        while (u != 0ULL) {
            uint32_t idx = s | static_cast<uint32_t>((x & 1ULL) << 1u) | static_cast<uint32_t>((y & 1ULL) << 2u);
            s = (st_tt >> idx) & 1u;
            x >>= 1u; y >>= 1u; u >>= 1u;
        }
        return static_cast<uint64_t>(s);
    }

    uint64_t res = 0ULL;
    uint32_t shift = 0u;
    uint64_t u = x | y;
    while (u != 0ULL) {
        uint32_t idx = s | static_cast<uint32_t>((x & 1ULL) << 1u) | static_cast<uint32_t>((y & 1ULL) << 2u);
        uint32_t ob  = (out_tt >> idx) & 1u;
        s            = (st_tt >> idx) & 1u;
        if (ob != 0u) {
            if (shift >= 62u) return BB_OVF_VAL;
            res |= (1ULL << shift);
        }
        ++shift;
        x >>= 1u; y >>= 1u; u >>= 1u;
    }
    if (tail != 0u) {
        uint32_t ob = (out_tt >> s) & 1u;
        if (ob != 0u) {
            if (shift >= 62u) return BB_OVF_VAL;
            res |= (1ULL << shift);
        }
    }
    return res;
}

DEV uint64_t eval_leaf_a4(uint8_t leaf, uint64_t v0, uint64_t v1, uint64_t v2) {
    switch (leaf) {
        case 0u: return 0ULL;
        case 1u: return 1ULL;
        case 2u: return v0;
        case 3u: return v1;
        default: return v2;
    }
}

DEV uint64_t eval_primop_t0_a4(const PrimOpA4& op, uint64_t a, uint64_t b) {
    if (a == BB_OVF_VAL || b == BB_OVF_VAL) return BB_OVF_VAL;
    switch (op.kind) {
        case OPK_CONST0: return 0ULL;
        case OPK_CONST1: return 1ULL;
        case OPK_VAR0:   return a;
        case OPK_VAR1:   return b;
        case OPK_SCAN0:
        case OPK_SCAN1:  return eval_transducer_a4(op.param, a, b);
        default:         return BB_OVF_VAL;
    }
}

DEV uint64_t eval_minidag_t0_a4(const MiniDagA4& d, uint64_t v0, uint64_t v1, uint64_t v2, const PrimOpA4* ops) {
    uint64_t la = eval_leaf_a4(d.leaf_a, v0, v1, v2);
    if (d.mode == 0u) return la;
    uint64_t lb = eval_leaf_a4(d.leaf_b, v0, v1, v2);
    if (d.mode == 1u) return eval_primop_t0_a4(ops[d.op1], la, lb);
    uint64_t lc = eval_leaf_a4(d.leaf_c, v0, v1, v2);
    if (d.mode == 2u) {
        uint64_t mid = eval_primop_t0_a4(ops[d.op2], la, lb);
        return eval_primop_t0_a4(ops[d.op1], mid, lc);
    }
    uint64_t mid = eval_primop_t0_a4(ops[d.op2], lb, lc);
    return eval_primop_t0_a4(ops[d.op1], la, mid);
}

DEV uint64_t eval_primop_t1_a4(
    const PrimOpA4& op, uint64_t a, uint64_t b,
    const PrimOpA4* ops, const BinRecDefA4* recs)
{
    if (a == BB_OVF_VAL || b == BB_OVF_VAL) return BB_OVF_VAL;
    if (op.kind != OPK_BINREC) return eval_primop_t0_a4(op, a, b);
    const BinRecDefA4& rd = recs[op.param];
    uint64_t acc = eval_minidag_t0_a4(rd.base_dag, a, 0ULL, 0ULL, ops);
    if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    if (b == 0ULL) return acc;
    uint32_t L = bitlen64_a4(b);
    for (uint32_t step = 0u; step < L; ++step) {
        uint32_t bit_i = L - 1u - step;
        uint64_t pref  = (bit_i + 1u < 64u) ? (b >> (bit_i + 1u)) : 0ULL;
        uint32_t bit   = static_cast<uint32_t>((b >> bit_i) & 1ULL);
        acc = (bit == 0u)
            ? eval_minidag_t0_a4(rd.step0_dag, a, pref, acc, ops)
            : eval_minidag_t0_a4(rd.step1_dag, a, pref, acc, ops);
        if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    }
    return acc;
}

DEV uint64_t eval_minidag_t1_a4(
    const MiniDagA4& d, uint64_t v0, uint64_t v1, uint64_t v2,
    const PrimOpA4* ops, const BinRecDefA4* recs)
{
    uint64_t la = eval_leaf_a4(d.leaf_a, v0, v1, v2);
    if (d.mode == 0u) return la;
    uint64_t lb = eval_leaf_a4(d.leaf_b, v0, v1, v2);
    if (d.mode == 1u) return eval_primop_t1_a4(ops[d.op1], la, lb, ops, recs);
    uint64_t lc = eval_leaf_a4(d.leaf_c, v0, v1, v2);
    if (d.mode == 2u) {
        uint64_t mid = eval_primop_t1_a4(ops[d.op2], la, lb, ops, recs);
        return eval_primop_t1_a4(ops[d.op1], mid, lc, ops, recs);
    }
    uint64_t mid = eval_primop_t1_a4(ops[d.op2], lb, lc, ops, recs);
    return eval_primop_t1_a4(ops[d.op1], la, mid, ops, recs);
}

DEV uint64_t eval_primop_t2_a4(
    const PrimOpA4& op, uint64_t a, uint64_t b,
    const PrimOpA4* ops, const BinRecDefA4* recs)
{
    if (a == BB_OVF_VAL || b == BB_OVF_VAL) return BB_OVF_VAL;
    if (op.kind != OPK_BINREC) return eval_primop_t0_a4(op, a, b);
    const BinRecDefA4& rd = recs[op.param];
    uint64_t acc = eval_minidag_t1_a4(rd.base_dag, a, 0ULL, 0ULL, ops, recs);
    if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    if (b == 0ULL) return acc;
    uint32_t L = bitlen64_a4(b);
    for (uint32_t step = 0u; step < L; ++step) {
        uint32_t bit_i = L - 1u - step;
        uint64_t pref  = (bit_i + 1u < 64u) ? (b >> (bit_i + 1u)) : 0ULL;
        uint32_t bit   = static_cast<uint32_t>((b >> bit_i) & 1ULL);
        acc = (bit == 0u)
            ? eval_minidag_t1_a4(rd.step0_dag, a, pref, acc, ops, recs)
            : eval_minidag_t1_a4(rd.step1_dag, a, pref, acc, ops, recs);
        if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    }
    return acc;
}

DEV uint64_t eval_flat_ast16(
    const FlatAst16& ast,
    uint64_t x0, uint64_t x1, uint64_t x2,
    const PrimOpA4* ops, const BinRecDefA4* recs)
{
    uint64_t regs[A4_MAX_INSNS] = {0ULL};
    uint32_t n = ast.n_insns;
    for (uint32_t k = 0u; k < n; ++k) {
        const AstInsn& in = ast.insns[k];
        if (in.kind == 0u) {
            regs[k] = static_cast<uint64_t>(in.op);
        } else if (in.kind == 1u) {
            regs[k] = (in.op == 0u) ? x0 : ((in.op == 1u) ? x1 : x2);
        } else {
            regs[k] = eval_primop_t2_a4(ops[in.op], regs[in.l], regs[in.r], ops, recs);
        }
    }
    return (n > 0u) ? regs[n - 1u] : 0ULL;
}

DEV A4TreeSigOut eval_tree_sig_256(
    const FlatAst16& ast,
    const PrimOpA4* ops,
    const BinRecDefA4* recs,
    const uint64_t* px, const uint64_t* py, const uint64_t* pz)
{
    A4TreeSigOut out;
    uint64_t h0 = 0x243F6A8885A308D3ULL;
    uint64_t h1 = 0x13198A2E03707344ULL;
    uint32_t ovf = 0u;
    uint64_t v0  = 0ULL;
    uint32_t cst = 1u;

    for (uint32_t p = 0u; p < A4_N_PROBES; ++p) {
        uint64_t v = eval_flat_ast16(ast, px[p], py[p], pz[p], ops, recs);
        if (v == BB_OVF_VAL) ++ovf;
        if (p == 0u) v0 = v;
        else if (v != v0) cst = 0u;

        uint64_t m0 = v + 0x9E3779B97F4A7C15ULL + (static_cast<uint64_t>(p) * 0xBF58476D1CE4E5B9ULL);
        m0 = (m0 ^ (m0 >> 30u)) * 0xBF58476D1CE4E5B9ULL;
        h0 ^= m0 ^ (m0 >> 27u);
        h0 = (h0 << 13u) | (h0 >> 51u);
        h0 = h0 * 5ULL + 0x52DCE729ULL;

        uint64_t m1 = v + 0xD1B54A32D192ED03ULL + (static_cast<uint64_t>(p) * 0x94D049BB133111EBULL);
        m1 = (m1 ^ (m1 >> 29u)) * 0x94D049BB133111EBULL;
        h1 ^= m1 ^ (m1 >> 31u);
        h1 = (h1 << 17u) | (h1 >> 47u);
        h1 = h1 * 9ULL + 0x38495AB5ULL;
    }
    out.sig_lo    = h0;
    out.sig_hi    = h1;
    out.ovf_cnt   = ovf;
    out.is_const  = cst;
    out.first_val = v0;
    return out;
}

struct ParamsA4Trees {
    const FlatAst16*   trees;
    const PrimOpA4*    ops;
    const BinRecDefA4* recs;
    const uint64_t*    px;
    const uint64_t*    py;
    const uint64_t*    pz;
    A4TreeSigOut*      out;
};

KERNEL void k_a4b_learned_ast_eval_256(ParamsA4Trees p) {
#if !defined(BB_HOST_MAIN)
    uint32_t tid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (tid < A4_N_TREES) {
        p.out[tid] = eval_tree_sig_256(p.trees[tid], p.ops, p.recs, p.px, p.py, p.pz);
    }
#else
    (void)p;
#endif
}

// ===========================================================================
// Host Multi-Threaded Exact Differential CPU Replay (`BB_HOST_MAIN`)
// ===========================================================================
#if defined(BB_HOST_MAIN)
int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr, "Usage: %s <in_bundle.bin> <out_bundle.bin>\n", argv[0]);
        return 1;
    }
    std::vector<uint32_t> policy(2u * A4_DIM * A4_ACTIONS);
    std::vector<S512> z_lo(A4_DIM), z_hi(A4_DIM), c_lo(A4_DIM), c_hi(A4_DIM);
    uint32_t n_ops = 0u, n_recs = 0u;
    std::vector<PrimOpA4> ops;
    std::vector<BinRecDefA4> recs;
    std::vector<uint64_t> px(A4_N_PROBES), py(A4_N_PROBES), pz(A4_N_PROBES);
    std::vector<FlatAst16> trees(A4_N_TREES);

    {
        FILE* f = std::fopen(argv[1], "rb");
        if (!f) return 2;
        if (std::fread(policy.data(), sizeof(uint32_t), policy.size(), f) != policy.size()) return 3;
        if (std::fread(z_lo.data(), sizeof(S512), A4_DIM, f) != A4_DIM) return 4;
        if (std::fread(z_hi.data(), sizeof(S512), A4_DIM, f) != A4_DIM) return 5;
        if (std::fread(c_lo.data(), sizeof(S512), A4_DIM, f) != A4_DIM) return 6;
        if (std::fread(c_hi.data(), sizeof(S512), A4_DIM, f) != A4_DIM) return 7;
        if (std::fread(&n_ops, sizeof(uint32_t), 1u, f) != 1u) return 8;
        if (std::fread(&n_recs, sizeof(uint32_t), 1u, f) != 1u) return 9;
        ops.resize(n_ops);
        recs.resize(n_recs);
        if (std::fread(ops.data(), sizeof(PrimOpA4), n_ops, f) != n_ops) return 10;
        if (std::fread(recs.data(), sizeof(BinRecDefA4), n_recs, f) != n_recs) return 11;
        if (std::fread(px.data(), sizeof(uint64_t), A4_N_PROBES, f) != A4_N_PROBES) return 12;
        if (std::fread(py.data(), sizeof(uint64_t), A4_N_PROBES, f) != A4_N_PROBES) return 13;
        if (std::fread(pz.data(), sizeof(uint64_t), A4_N_PROBES, f) != A4_N_PROBES) return 14;
        if (std::fread(trees.data(), sizeof(FlatAst16), A4_N_TREES, f) != A4_N_TREES) return 15;
        std::fclose(f);
    }

    std::vector<A4RolloutOut> rollouts(A4_POP);
    std::vector<A4RolloutOut> gen_best(A4_GENS * 2u);
    uint32_t all_pos_accum[2] = {0u, 0u};

    uint32_t n_threads = 16u;
    for (uint32_t gen = 0u; gen < A4_GENS; ++gen) {
        std::vector<std::thread> pool;
        for (uint32_t th = 0u; th < n_threads; ++th) {
            pool.emplace_back([&, th, gen]() {
                for (uint32_t rid = th; rid < A4_POP; rid += n_threads) {
                    a4_sample_and_eval_one(
                        rid, gen, policy.data(),
                        z_lo.data(), z_hi.data(), c_lo.data(), c_hi.data(),
                        rollouts[rid]
                    );
                }
            });
        }
        for (auto& t : pool) t.join();

        for (uint32_t fam = 0u; fam < 2u; ++fam) {
            const A4RolloutOut* fam_rolls = rollouts.data() + fam * A4_HALF_POP;
            uint32_t elites[A4_ELITE_K] = {0u};
            uint32_t pos_tot = 0u;
            for (uint32_t i = 0u; i < A4_HALF_POP; ++i) {
                pos_tot += fam_rolls[i].certified_pos;
                uint32_t better = 0u;
                for (uint32_t j = 0u; j < A4_HALF_POP; ++j) {
                    if (j == i) continue;
                    if (rayleigh_strictly_beats(fam_rolls[j].q_lo, fam_rolls[j].norm_sq, j, fam_rolls[i].q_lo, fam_rolls[i].norm_sq, i)) {
                        ++better;
                        if (better >= A4_ELITE_K) break;
                    }
                }
                if (better == 0u) gen_best[gen * 2u + fam] = fam_rolls[i];
                if (better < A4_ELITE_K) elites[better] = i;
            }
            all_pos_accum[fam] += pos_tot;
            for (uint32_t d = 0u; d < A4_DIM; ++d) {
                uint32_t cnt[A4_ACTIONS] = {0u};
                for (uint32_t e = 0u; e < A4_ELITE_K; ++e) {
                    int32_t val = static_cast<int32_t>(fam_rolls[elites[e]].c[d]);
                    uint32_t act = static_cast<uint32_t>(val + 4);
                    if (act < A4_ACTIONS) cnt[act] += 1u;
                }
                uint32_t* row = policy.data() + fam * (A4_DIM * A4_ACTIONS) + d * A4_ACTIONS;
                a4_update_row_q16(row, cnt);
            }
        }
    }

    std::vector<A4TreeSigOut> tree_sigs(A4_N_TREES);
    {
        std::vector<std::thread> pool;
        for (uint32_t th = 0u; th < n_threads; ++th) {
            pool.emplace_back([&, th]() {
                for (uint32_t tid = th; tid < A4_N_TREES; tid += n_threads) {
                    tree_sigs[tid] = eval_tree_sig_256(
                        trees[tid], ops.data(), recs.data(), px.data(), py.data(), pz.data()
                    );
                }
            });
        }
        for (auto& t : pool) t.join();
    }

    FILE* fout = std::fopen(argv[2], "wb");
    if (!fout) return 16;
    std::fwrite(policy.data(), sizeof(uint32_t), policy.size(), fout);
    std::fwrite(gen_best.data(), sizeof(A4RolloutOut), gen_best.size(), fout);
    std::fwrite(all_pos_accum, sizeof(uint32_t), 2u, fout);
    std::fwrite(tree_sigs.data(), sizeof(A4TreeSigOut), tree_sigs.size(), fout);
    std::fclose(fout);
    return 0;
}
#endif
