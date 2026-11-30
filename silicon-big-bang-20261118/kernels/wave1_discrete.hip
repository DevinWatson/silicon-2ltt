// Pure-Silicon Mathematical "Big Bang" — Wave 1 (Epochs 13..14) Kernel Suite
// (`wave1_discrete.hip`: Closing All 4 Discrete Near-Misses).
//
// Zero human fraction, Euclidean division, LCM, mod-3, or Goldbach formulas are
// hardcoded as primitives:
//   - Kernel W1a (`k_w1a_localize`, `TAG_MONOID_FRAC`): Synthesizes pair operations
//     `(P(a,s,b,t), Q(a,s,b,t))` over cancellative localization submonoids `S` in
//     `Z` (`S = Z_{>0}` -> Q), `Z` (`S = 2^N` -> Z[1/2]), and `F_2[x]` (`S = F_2[x]\{0}` -> F_2(x)),
//     filtered purely by denominator closure (`FLAW_DEN_IN_S`), congruence welldefinedness
//     (`FLAW_CONG`), and ring/field inverse laws (`FLAW_MUL_INV`).
//   - Kernel W1b (`k_w1b_ternary_witness`, `TAG_TERNARY_MAX` & `TAG_BOUND_MIN`):
//     Synthesizes non-separable ternary witness operators (`max { d <= x | R(op(d,y), x) }`,
//     `argmin_{d <= x} rem(x, mul(d,y))`, and `min { m in 1..op(x,y) | R(x,m) & R(y,m) }`),
//     condensing `div(x,y)`, `cldiv(x,P)`, `lcm(x,y)`, and `lcm_F2[x](A,B)`.
//   - Kernel W1c (`k_w1c_scan2bit_dfa` & `k_w1c_scan2bit_stream`, `TAG_SCAN2BIT`):
//     Exhaustively scans `2,097,152` 4-state (`2`-bit state) binary recognizers and
//     `10,941,048` (`222^3`) 2-input 4-state binary stream transducers over Epoch-3's
//     `222` 4-bit NPN classes, condensing single-pass `3*x`, `x + 2*y`, `x mod 3 == 0`,
//     and `x mod 6 == 0`.
//   - Kernel W1d (`k_w1d_pi2_skolem`, `TAG_PI2_SKOLEM`):
//     Scans bounded Pi_2 quantifier alternations `forall n <= X, exists w <= n, P(w, n)`
//     and extracts minimal Skolem witnesses `w*(n)`.
//
// Zero non-integer types or instructions exist anywhere in this file.
// Finite and fixed-width results say nothing about the zeros.

#if defined(W1_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define W1_GID() (0ULL)
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#define W1_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

static constexpr uint64_t W1_OVF_U64 = 0xFFFFFFFFFFFFFFFFULL;
static constexpr int64_t  W1_OVF_I64 = (int64_t)0x7FFFFFFFFFFFFFFFULL;

// Localization Fraction Law Flags (`k_w1a_localize`)
static constexpr uint32_t FLAW_DEN_IN_S = 1u << 0;
static constexpr uint32_t FLAW_CONG     = 1u << 1;
static constexpr uint32_t FLAW_COMM     = 1u << 2;
static constexpr uint32_t FLAW_ASSOC    = 1u << 3;
static constexpr uint32_t FLAW_ZERO_ID  = 1u << 4;
static constexpr uint32_t FLAW_ADD_INV  = 1u << 5;
static constexpr uint32_t FLAW_UNIT_ID  = 1u << 6;
static constexpr uint32_t FLAW_MUL_INV  = 1u << 7;
static constexpr uint32_t FLAW_DISTRIB  = 1u << 8;

// Ternary Witness & Bound-Min Law Flags (`k_w1b_ternary_witness`)
static constexpr uint32_t TLAW_NONTRIV      = 1u << 0;
static constexpr uint32_t TLAW_COMM         = 1u << 1;
static constexpr uint32_t TLAW_ASSOC        = 1u << 2;
static constexpr uint32_t TLAW_IDEMP        = 1u << 3;
static constexpr uint32_t TLAW_UNIT1_RIGHT  = 1u << 4; // f(x, 1) == x
static constexpr uint32_t TLAW_DIAG_UNIT1   = 1u << 5; // f(x, x) == 1 for x >= 1
static constexpr uint32_t TLAW_EUCLID_N     = 1u << 6; // y * f(x,y) + (x mod y) == x
static constexpr uint32_t TLAW_EUCLID_F2X   = 1u << 7; // clmul(y, f(x,y)) ^ clmod(x,y) == x
static constexpr uint32_t TLAW_GCD_LCM_N    = 1u << 8; // gcd(x,y) * f(x,y) == x * y
static constexpr uint32_t TLAW_GCD_LCM_F2X  = 1u << 9; // clmul(gcd_F2x(x,y), f(x,y)) == clmul(x,y)

// 2-Bit-State DFA & Stream Law Flags (`k_w1c_scan2bit_*`)
static constexpr uint32_t S2_NONCONST     = 1u << 0;
static constexpr uint32_t S2_PERIODIC     = 1u << 1;
static constexpr uint32_t S2_ADD_IDEAL    = 1u << 2; // f(1)==0 & (f(x)&&f(y) => f(x+y))
static constexpr uint32_t S2_COMM         = 1u << 3;
static constexpr uint32_t S2_ASSOC        = 1u << 4;
static constexpr uint32_t S2_ID0          = 1u << 5;
static constexpr uint32_t S2_CANCEL       = 1u << 6;
static constexpr uint32_t S2_ADD_HOM      = 1u << 7; // f(x1+x2, y1+y2) == f(x1,y1) + f(x2,y2)

DEV uint64_t mix64_w1(uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

DEV uint64_t clmul_w1(uint64_t a, uint64_t b) {
    uint64_t r = 0ULL;
    while (b != 0ULL) {
        if (b & 1ULL) r ^= a;
        a <<= 1;
        b >>= 1;
    }
    return r;
}

DEV uint32_t bitlen_w1(uint64_t x) {
    uint32_t n = 0u;
    while (x != 0ULL) {
        n++;
        x >>= 1;
    }
    return n;
}

DEV uint64_t clmod_w1(uint64_t a, uint64_t p) {
    if (p == 0ULL) return a;
    uint32_t dp = bitlen_w1(p);
    while (a != 0ULL) {
        uint32_t da = bitlen_w1(a);
        if (da < dp) break;
        a ^= (p << (da - dp));
    }
    return a;
}

DEV uint64_t gcd_n_w1(uint64_t a, uint64_t b) {
    while (b != 0ULL) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

DEV uint64_t gcd_f2x_w1(uint64_t a, uint64_t b) {
    while (b != 0ULL) {
        uint64_t t = clmod_w1(a, b);
        a = b;
        b = t;
    }
    return a;
}

// ===========================================================================
// Kernel W1a: Multiplicative/Cancellative Localization (`TAG_MONOID_FRAC`)
// ===========================================================================
// Family 0: R = Z (signed via Grothendieck Epoch 10), S = Z_{>0}
// Family 1: R = Z, S = { 2^k | k >= 0 } (dyadic powers)
// Family 2: R = F_2[x], S = F_2[x] \ {0}
DEV int64_t ring_add_w1(uint32_t fam, int64_t x, int64_t y) {
    if (x == W1_OVF_I64 || y == W1_OVF_I64) return W1_OVF_I64;
    if (fam == 2u) return (int64_t)((uint64_t)x ^ (uint64_t)y);
    int64_t s = x + y;
    if (s > 1000000000LL || s < -1000000000LL) return W1_OVF_I64;
    return s;
}

DEV int64_t ring_sub_w1(uint32_t fam, int64_t x, int64_t y) {
    if (x == W1_OVF_I64 || y == W1_OVF_I64) return W1_OVF_I64;
    if (fam == 2u) return (int64_t)((uint64_t)x ^ (uint64_t)y);
    int64_t s = x - y;
    if (s > 1000000000LL || s < -1000000000LL) return W1_OVF_I64;
    return s;
}

DEV int64_t ring_mul_w1(uint32_t fam, int64_t x, int64_t y) {
    if (x == W1_OVF_I64 || y == W1_OVF_I64) return W1_OVF_I64;
    if (fam == 2u) {
        if (x < 0 || y < 0 || x > 65535LL || y > 65535LL) return W1_OVF_I64;
        return (int64_t)clmul_w1((uint64_t)x, (uint64_t)y);
    }
    if (x > 100000000LL || x < -100000000LL || y > 100000000LL || y < -100000000LL) return W1_OVF_I64;
    return x * y;
}

DEV int64_t ring_op_w1(uint32_t fam, uint32_t op_code, int64_t x, int64_t y) {
    if (op_code == 0u) return ring_add_w1(fam, x, y);
    if (op_code == 1u) return ring_sub_w1(fam, x, y);
    return ring_mul_w1(fam, x, y);
}

DEV bool in_submonoid_w1(uint32_t fam, int64_t s) {
    if (s == W1_OVF_I64 || s <= 0LL) return false;
    if (fam == 0u) return true;
    if (fam == 1u) {
        uint64_t u = (uint64_t)s;
        return (u & (u - 1ULL)) == 0ULL;
    }
    return true;
}

DEV bool frac_eq_w1(uint32_t fam, int64_t a, int64_t s, int64_t b, int64_t t) {
    if (!in_submonoid_w1(fam, s) || !in_submonoid_w1(fam, t)) return false;
    int64_t lhs = ring_mul_w1(fam, a, t);
    int64_t rhs = ring_mul_w1(fam, b, s);
    if (lhs == W1_OVF_I64 || rhs == W1_OVF_I64) return false;
    return lhs == rhs;
}

struct FracCompDag {
    uint8_t mode;
    uint8_t op1;
    uint8_t op2;
    uint8_t op3;
    uint8_t l0;
    uint8_t l1;
    uint8_t l2;
    uint8_t l3;
    uint16_t cost;
    uint16_t pad;
};

struct W1AOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t cand_idx;
    uint32_t family;
    uint32_t law_mask;
    uint16_t cost;
    uint8_t  non_trivial;
    uint8_t  pad;
};

struct ParamsW1A {
    const FracCompDag* comp_dags;
    W1AOut* out;
    uint32_t n_comp;
    uint32_t start_idx;
    uint32_t count;
    uint32_t pad;
};

DEV int64_t eval_frac_comp(uint32_t fam, const FracCompDag& d, int64_t a, int64_t s, int64_t b, int64_t t) {
    const int64_t leaves[6] = {0LL, 1LL, a, s, b, t};
    if (d.mode == 0u) return leaves[d.l0];
    if (d.mode == 1u) return ring_op_w1(fam, d.op1, leaves[d.l0], leaves[d.l1]);
    int64_t u = ring_op_w1(fam, d.op2, leaves[d.l0], leaves[d.l1]);
    int64_t v = ring_op_w1(fam, d.op3, leaves[d.l2], leaves[d.l3]);
    return ring_op_w1(fam, d.op1, u, v);
}

DEV void run_w1a_one(uint32_t local_id, const ParamsW1A& p) {
    uint32_t gid = p.start_idx + local_id;
    uint32_t n2 = p.n_comp * p.n_comp;
    uint32_t fam = gid / n2;
    uint32_t rem = gid % n2;
    uint32_t idx_p = rem / p.n_comp;
    uint32_t idx_q = rem % p.n_comp;
    FracCompDag dp = p.comp_dags[idx_p];
    FracCompDag dq = p.comp_dags[idx_q];
    uint16_t cost = (uint16_t)(dp.cost + dq.cost);

    const int64_t num_vals_z[6]  = {0LL, 1LL, -1LL, 2LL, -3LL, 5LL};
    const int64_t num_vals_f2[6] = {0LL, 1LL, 2LL, 3LL, 5LL, 7LL};
    const int64_t den_z[4]       = {1LL, 2LL, 3LL, 5LL};
    const int64_t den_dy[4]      = {1LL, 2LL, 4LL, 8LL};
    const int64_t den_f2[4]      = {1LL, 2LL, 3LL, 7LL};

    const int64_t* nums = (fam == 2u) ? num_vals_f2 : num_vals_z;
    const int64_t* dens = (fam == 0u) ? den_z : ((fam == 1u) ? den_dy : den_f2);

    bool den_ok = true;
    bool cong_ok = true;
    for (uint32_t i = 0u; i < 6u && (den_ok && cong_ok); ++i) {
        int64_t a = nums[i];
        int64_t s = dens[i & 3u];
        for (uint32_t j = 0u; j < 6u; ++j) {
            int64_t b = nums[j];
            int64_t t = dens[(j + 1u) & 3u];
            int64_t P0 = eval_frac_comp(fam, dp, a, s, b, t);
            int64_t Q0 = eval_frac_comp(fam, dq, a, s, b, t);
            if (P0 == W1_OVF_I64 || !in_submonoid_w1(fam, Q0)) {
                den_ok = false;
                break;
            }
            for (uint32_t ki = 1u; ki < 3u; ++ki) {
                int64_t k = dens[ki];
                int64_t ak = ring_mul_w1(fam, a, k);
                int64_t sk = ring_mul_w1(fam, s, k);
                int64_t P1 = eval_frac_comp(fam, dp, ak, sk, b, t);
                int64_t Q1 = eval_frac_comp(fam, dq, ak, sk, b, t);
                if (!frac_eq_w1(fam, P0, Q0, P1, Q1)) { cong_ok = false; break; }
                int64_t bk = ring_mul_w1(fam, b, k);
                int64_t tk = ring_mul_w1(fam, t, k);
                int64_t P2 = eval_frac_comp(fam, dp, a, s, bk, tk);
                int64_t Q2 = eval_frac_comp(fam, dq, a, s, bk, tk);
                if (!frac_eq_w1(fam, P0, Q0, P2, Q2)) { cong_ok = false; break; }
            }
            if (!cong_ok) break;
        }
    }

    W1AOut o{};
    o.cand_idx = gid;
    o.family = fam;
    o.cost = cost;
    if (!den_ok || !cong_ok) {
        o.law_mask = den_ok ? FLAW_DEN_IN_S : 0u;
        p.out[local_id] = o;
        return;
    }

    uint32_t laws = FLAW_DEN_IN_S | FLAW_CONG;
    bool comm = true, assoc = true, zero_id = true, add_inv = true, unit_id = true, mul_inv = true, distrib = true;
    uint64_t h_lo = 0x243f6a8885a308d3ULL ^ ((uint64_t)fam << 40);
    uint64_t h_hi = 0x13198a2e03707344ULL ^ ((uint64_t)fam << 24);
    int64_t ref_p = eval_frac_comp(fam, dp, nums[1], dens[0], nums[3], dens[1]);
    int64_t ref_q = eval_frac_comp(fam, dq, nums[1], dens[0], nums[3], dens[1]);
    bool non_triv = false;

    for (uint32_t i = 0u; i < 6u; ++i) {
        int64_t a = nums[i];
        int64_t s = dens[i & 3u];
        int64_t neg_a = (fam == 2u) ? a : -a;

        // Zero ID: F((a,s), (0,1)) ~ (a,s) & F((0,1), (a,s)) ~ (a,s)
        int64_t pz1 = eval_frac_comp(fam, dp, a, s, 0LL, 1LL);
        int64_t qz1 = eval_frac_comp(fam, dq, a, s, 0LL, 1LL);
        int64_t pz2 = eval_frac_comp(fam, dp, 0LL, 1LL, a, s);
        int64_t qz2 = eval_frac_comp(fam, dq, 0LL, 1LL, a, s);
        if (!frac_eq_w1(fam, pz1, qz1, a, s) || !frac_eq_w1(fam, pz2, qz2, a, s)) zero_id = false;

        // Additive Inverse: F((a,s), (-a,s)) ~ (0, 1)
        int64_t pinv = eval_frac_comp(fam, dp, a, s, neg_a, s);
        int64_t qinv = eval_frac_comp(fam, dq, a, s, neg_a, s);
        if (!frac_eq_w1(fam, pinv, qinv, 0LL, 1LL)) add_inv = false;

        // Unit ID + Zero Annihilation: F((a,s), (1,1)) ~ (a,s) & F((a,s), (0,1)) ~ (0,1)
        int64_t pu1 = eval_frac_comp(fam, dp, a, s, 1LL, 1LL);
        int64_t qu1 = eval_frac_comp(fam, dq, a, s, 1LL, 1LL);
        if (!frac_eq_w1(fam, pu1, qu1, a, s) || !frac_eq_w1(fam, pz1, qz1, 0LL, 1LL)) unit_id = false;

        // Multiplicative Field/Localization Inverse: for a in S, F((a, s), (s, a)) ~ (1, 1)
        if (in_submonoid_w1(fam, a)) {
            int64_t pm = eval_frac_comp(fam, dp, a, s, s, a);
            int64_t qm = eval_frac_comp(fam, dq, a, s, s, a);
            if (!frac_eq_w1(fam, pm, qm, 1LL, 1LL)) mul_inv = false;
        }

        for (uint32_t j = 0u; j < 6u; ++j) {
            int64_t b = nums[j];
            int64_t t = dens[(j + 1u) & 3u];
            int64_t Pxy = eval_frac_comp(fam, dp, a, s, b, t);
            int64_t Qxy = eval_frac_comp(fam, dq, a, s, b, t);
            int64_t Pyx = eval_frac_comp(fam, dp, b, t, a, s);
            int64_t Qyx = eval_frac_comp(fam, dq, b, t, a, s);
            if (!frac_eq_w1(fam, Pxy, Qxy, Pyx, Qyx)) comm = false;
            if (!frac_eq_w1(fam, Pxy, Qxy, ref_p, ref_q)) non_triv = true;

            // Canonical reduced signature encoding for exact semantic deduplication!
            uint64_t u_abs = (Pxy >= 0LL) ? (uint64_t)Pxy : (uint64_t)(-Pxy);
            uint64_t v_abs = (uint64_t)Qxy;
            uint64_t g = (fam == 2u) ? gcd_f2x_w1(u_abs, v_abs) : gcd_n_w1(u_abs, v_abs);
            if (g == 0ULL) g = 1ULL;
            uint64_t rn = (Pxy == 0LL) ? 0ULL : (u_abs / g);
            uint64_t rd = (Pxy == 0LL) ? 1ULL : (v_abs / g);
            uint64_t sgn = (Pxy < 0LL) ? 1ULL : 0ULL;
            uint64_t tok = (rn << 20) ^ (rd << 2) ^ sgn;
            uint32_t step = i * 6u + j;
            h_lo = mix64_w1(h_lo ^ mix64_w1(tok + (uint64_t)step * 0x9e3779b97f4a7c15ULL));
            h_hi = mix64_w1(h_hi + mix64_w1(tok ^ ((uint64_t)(step + 1u) * 0x517cc1b727220a95ULL)));
        }
    }

    for (uint32_t i = 0u; i < 4u && (assoc || distrib); ++i) {
        int64_t a = nums[i + 1u], s = dens[i & 3u];
        int64_t b = nums[(i + 2u) % 6u], t = dens[(i + 1u) & 3u];
        int64_t c = nums[(i + 3u) % 6u], u = dens[(i + 2u) & 3u];

        int64_t p_ab = eval_frac_comp(fam, dp, a, s, b, t);
        int64_t q_ab = eval_frac_comp(fam, dq, a, s, b, t);
        int64_t p_bc = eval_frac_comp(fam, dp, b, t, c, u);
        int64_t q_bc = eval_frac_comp(fam, dq, b, t, c, u);
        if (in_submonoid_w1(fam, q_ab) && in_submonoid_w1(fam, q_bc)) {
            int64_t p_l = eval_frac_comp(fam, dp, p_ab, q_ab, c, u);
            int64_t q_l = eval_frac_comp(fam, dq, p_ab, q_ab, c, u);
            int64_t p_r = eval_frac_comp(fam, dp, a, s, p_bc, q_bc);
            int64_t q_r = eval_frac_comp(fam, dq, a, s, p_bc, q_bc);
            if (!frac_eq_w1(fam, p_l, q_l, p_r, q_r)) assoc = false;
        } else {
            assoc = false;
        }

        // Distributivity over canonical fraction sum `(b*u + c*t, t*u)`
        int64_t sum_p = ring_add_w1(fam, ring_mul_w1(fam, b, u), ring_mul_w1(fam, c, t));
        int64_t sum_q = ring_mul_w1(fam, t, u);
        int64_t p_ac  = eval_frac_comp(fam, dp, a, s, c, u);
        int64_t q_ac  = eval_frac_comp(fam, dq, a, s, c, u);
        if (in_submonoid_w1(fam, sum_q) && in_submonoid_w1(fam, q_ab) && in_submonoid_w1(fam, q_ac)) {
            int64_t dl_p = eval_frac_comp(fam, dp, a, s, sum_p, sum_q);
            int64_t dl_q = eval_frac_comp(fam, dq, a, s, sum_p, sum_q);
            int64_t dr_p = ring_add_w1(fam, ring_mul_w1(fam, p_ab, q_ac), ring_mul_w1(fam, p_ac, q_ab));
            int64_t dr_q = ring_mul_w1(fam, q_ab, q_ac);
            if (!frac_eq_w1(fam, dl_p, dl_q, dr_p, dr_q)) distrib = false;
        } else {
            distrib = false;
        }
    }

    if (comm)    laws |= FLAW_COMM;
    if (assoc)   laws |= FLAW_ASSOC;
    if (zero_id) laws |= FLAW_ZERO_ID;
    if (add_inv) laws |= FLAW_ADD_INV;
    if (unit_id) laws |= FLAW_UNIT_ID;
    if (mul_inv) laws |= FLAW_MUL_INV;
    if (distrib) laws |= FLAW_DISTRIB;

    o.sig_lo = h_lo;
    o.sig_hi = h_hi;
    o.law_mask = laws;
    o.non_trivial = non_triv ? 1u : 0u;
    p.out[local_id] = o;
}

KERNEL void k_w1a_localize(ParamsW1A p) {
    uint64_t tid = W1_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w1a_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W1b: Non-Separable Ternary Witness & Bound-Min (`TAG_TERNARY_MAX` / `TAG_BOUND_MIN`)
// ===========================================================================
// Mode 0 (`TAG_TERNARY_MAX`):  `f(x, y) = max { d in 0..x | R(op(d, y), x) }`
// Mode 1 (`TAG_TERNARY_REM`):  `f(x, y) = argmin_{d in 0..x} rem_op(x, mul_op(d, y))`
// Mode 2 (`TAG_BOUND_MIN`):    `f(x, y) = min { m in 1..op(x, y) | R(x, m) && R(y, m) }`
struct W1BCand {
    uint16_t mode;
    uint16_t a_idx; // rel_idx (modes 0,2) or rem_op_idx (mode 1)
    uint16_t b_idx; // op_idx (modes 0,2) or mul_op_idx (mode 1)
    uint16_t cost;
};

struct W1BOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t cand_idx;
    uint32_t law_mask;
    uint16_t vals16[16]; // sample values at (x, y) probes for human post-hoc glossing
};

struct ParamsW1B {
    const uint64_t* op_tab;   // n_ops * 256 * 256
    const uint8_t*  rel_tab;  // n_rels * 256 * 256
    const W1BCand*  cands;
    W1BOut*         out;
    uint32_t        count;
    uint32_t        pad;
};

DEV uint64_t eval_w1b_cell(
    const uint64_t* op_tab,
    const uint8_t* rel_tab,
    const W1BCand& c,
    uint32_t x,
    uint32_t y
) {
    if (y == 0u) return 0ULL;
    if (c.mode == 0u) {
        uint64_t best = W1_OVF_U64;
        const uint8_t* rbase = rel_tab + ((uint64_t)c.a_idx << 16);
        const uint64_t* obase = op_tab + ((uint64_t)c.b_idx << 16);
        for (uint32_t d = 0u; d <= x; ++d) {
            uint64_t u = obase[(d << 8) | y];
            if (u < 256ULL && rbase[(u << 8) | x] != 0u) {
                best = (uint64_t)d;
            }
        }
        return (best == W1_OVF_U64) ? 0ULL : best;
    }
    if (c.mode == 1u) {
        uint64_t best_rem = W1_OVF_U64;
        uint64_t best_d = 0ULL;
        const uint64_t* r_op = op_tab + ((uint64_t)c.a_idx << 16);
        const uint64_t* m_op = op_tab + ((uint64_t)c.b_idx << 16);
        for (uint32_t d = 0u; d <= x; ++d) {
            uint64_t prod = m_op[(d << 8) | y];
            if (prod >= 256ULL) continue;
            uint64_t rem = r_op[(x << 8) | prod];
            if (rem < best_rem) {
                best_rem = rem;
                best_d = (uint64_t)d;
            }
        }
        return (best_rem == W1_OVF_U64) ? W1_OVF_U64 : best_d;
    }
    // mode == 2: TAG_BOUND_MIN `min { m in 1..op(x, y) | R(x, m) && R(y, m) }`
    if (x == 0u) return 0ULL;
    uint64_t bnd = op_tab[((uint64_t)c.b_idx << 16) | (x << 8) | y];
    if (bnd == 0ULL || bnd >= 256ULL) return W1_OVF_U64;
    const uint8_t* rbase = rel_tab + ((uint64_t)c.a_idx << 16);
    for (uint32_t m = 1u; m <= (uint32_t)bnd; ++m) {
        if (rbase[(x << 8) | m] != 0u && rbase[(y << 8) | m] != 0u) {
            return (uint64_t)m;
        }
    }
    return W1_OVF_U64;
}

DEV void run_w1b_one(uint32_t gid, const ParamsW1B& p) {
    W1BCand c = p.cands[gid];
    uint64_t tab[16][16];
    bool valid = true;
    for (uint32_t x = 1u; x <= 15u && valid; ++x) {
        for (uint32_t y = 1u; y <= 15u; ++y) {
            uint64_t v = eval_w1b_cell(p.op_tab, p.rel_tab, c, x, y);
            if (v == W1_OVF_U64) { valid = false; break; }
            tab[x][y] = v;
        }
    }

    W1BOut o{};
    o.cand_idx = gid;
    if (!valid) {
        p.out[gid] = o;
        return;
    }

    bool comm = true, assoc = true, idemp = true, unit1_r = true, diag_u1 = true;
    bool euclid_n = true, euclid_f2x = true, gcd_lcm_n = true, gcd_lcm_f2x = true;
    bool non_triv = false;
    uint64_t ref_v = tab[2][3];
    uint64_t h_lo = 0x243f6a8885a308d3ULL;
    uint64_t h_hi = 0x13198a2e03707344ULL;

    for (uint32_t x = 1u; x <= 15u; ++x) {
        if (tab[x][x] != (uint64_t)x) idemp = false;
        if (tab[x][1] != (uint64_t)x) unit1_r = false;
        if (tab[x][x] != 1ULL) diag_u1 = false;
        for (uint32_t y = 1u; y <= 15u; ++y) {
            uint64_t v = tab[x][y];
            if (v != tab[y][x]) comm = false;
            if (x >= 2u && y >= 2u && v != ref_v && v != (uint64_t)x && v != (uint64_t)y) non_triv = true;
            if ((uint64_t)y * v + (uint64_t)(x % y) != (uint64_t)x) euclid_n = false;
            if ((clmul_w1((uint64_t)y, v) ^ clmod_w1((uint64_t)x, (uint64_t)y)) != (uint64_t)x) euclid_f2x = false;
            if (gcd_n_w1((uint64_t)x, (uint64_t)y) * v != (uint64_t)(x * y)) gcd_lcm_n = false;
            if (clmul_w1(gcd_f2x_w1((uint64_t)x, (uint64_t)y), v) != clmul_w1((uint64_t)x, (uint64_t)y)) gcd_lcm_f2x = false;

            if (x >= 2u && y >= 2u) {
                uint32_t idx = (x - 2u) * 14u + (y - 2u);
                h_lo = mix64_w1(h_lo ^ mix64_w1(v + (uint64_t)idx * 0x9e3779b97f4a7c15ULL));
                h_hi = mix64_w1(h_hi + mix64_w1(v ^ ((uint64_t)(idx + 1u) * 0x517cc1b727220a95ULL)));
            }
        }
    }

    for (uint32_t x = 1u; x <= 6u && assoc; ++x) {
        for (uint32_t y = 1u; y <= 6u && assoc; ++y) {
            for (uint32_t z = 1u; z <= 6u; ++z) {
                uint64_t xy = tab[x][y];
                uint64_t yz = tab[y][z];
                uint64_t lhs = (xy <= 15ULL && xy >= 1ULL) ? tab[(uint32_t)xy][z] : eval_w1b_cell(p.op_tab, p.rel_tab, c, (uint32_t)xy, z);
                uint64_t rhs = (yz <= 15ULL && yz >= 1ULL) ? tab[x][(uint32_t)yz] : eval_w1b_cell(p.op_tab, p.rel_tab, c, x, (uint32_t)yz);
                if (lhs == W1_OVF_U64 || rhs == W1_OVF_U64 || lhs != rhs) { assoc = false; break; }
            }
        }
    }

    uint32_t laws = 0u;
    if (non_triv)    laws |= TLAW_NONTRIV;
    if (comm)        laws |= TLAW_COMM;
    if (assoc)       laws |= TLAW_ASSOC;
    if (idemp)       laws |= TLAW_IDEMP;
    if (unit1_r)     laws |= TLAW_UNIT1_RIGHT;
    if (diag_u1)     laws |= TLAW_DIAG_UNIT1;
    if (euclid_n)    laws |= TLAW_EUCLID_N;
    if (euclid_f2x)  laws |= TLAW_EUCLID_F2X;
    if (gcd_lcm_n)   laws |= TLAW_GCD_LCM_N;
    if (gcd_lcm_f2x) laws |= TLAW_GCD_LCM_F2X;

    const uint32_t px16[16] = {7u, 9u, 12u, 15u, 13u, 14u, 6u, 10u, 12u, 15u, 8u, 11u, 9u, 14u, 10u, 15u};
    const uint32_t py16[16] = {2u, 3u,  5u,  4u,  3u,  5u, 4u,  6u,  8u, 10u, 6u,  7u, 6u,  7u, 15u, 12u};
    for (uint32_t k = 0u; k < 16u; ++k) {
        o.vals16[k] = (uint16_t)tab[px16[k]][py16[k]];
    }
    o.sig_lo = h_lo;
    o.sig_hi = h_hi;
    o.law_mask = laws;
    p.out[gid] = o;
}

KERNEL void k_w1b_ternary_witness(ParamsW1B p) {
    uint64_t tid = W1_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w1b_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W1c-DFA: Exhaustive `2,097,152` 4-State (`2`-Bit State) Binary Recognizers
// ===========================================================================
// `gid` in `0 .. 2,097,151`:
//   ns0_tt8   = gid & 0xFF               (`(s0, s1, bit) -> ns0`)
//   ns1_tt8   = (gid >> 8) & 0xFF        (`(s0, s1, bit) -> ns1`)
//   acc_mask4 = (gid >> 16) & 0xF        (`final_s in 0..3 -> {0,1}`)
//   msb_first = (gid >> 20) & 0x1        (`0 = LSB-first`, `1 = MSB-first`)
struct W1CDfaOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t cfg_idx;
    uint32_t law_mask;
    uint16_t min_period;
    uint16_t ones_cnt;
};

struct ParamsW1CDfa {
    W1CDfaOut* out;
    uint32_t   start_idx;
    uint32_t   count;
};

DEV uint32_t eval_dfa4(uint32_t cfg, uint32_t x) {
    uint32_t ns0_tt = cfg & 0xFFu;
    uint32_t ns1_tt = (cfg >> 8) & 0xFFu;
    uint32_t acc    = (cfg >> 16) & 0xFu;
    uint32_t msb    = (cfg >> 20) & 0x1u;
    uint32_t s = 0u;
    if (x == 0u) return (acc >> 0u) & 1u;
    if (msb == 0u) {
        while (x != 0u) {
            uint32_t b = x & 1u;
            uint32_t idx = s | (b << 2);
            uint32_t n0 = (ns0_tt >> idx) & 1u;
            uint32_t n1 = (ns1_tt >> idx) & 1u;
            s = n0 | (n1 << 1);
            x >>= 1;
        }
    } else {
        uint32_t len = bitlen_w1((uint64_t)x);
        for (uint32_t k = 0u; k < len; ++k) {
            uint32_t b = (x >> (len - 1u - k)) & 1u;
            uint32_t idx = s | (b << 2);
            uint32_t n0 = (ns0_tt >> idx) & 1u;
            uint32_t n1 = (ns1_tt >> idx) & 1u;
            s = n0 | (n1 << 1);
        }
    }
    return (acc >> s) & 1u;
}

DEV void run_w1c_dfa_one(uint32_t local_id, const ParamsW1CDfa& p) {
    uint32_t cfg = p.start_idx + local_id;
    uint8_t vals[256];
    uint32_t ones = 0u;
    uint64_t h_lo = 0x243f6a8885a308d3ULL;
    uint64_t h_hi = 0x13198a2e03707344ULL;
    for (uint32_t x = 1u; x <= 255u; ++x) {
        uint32_t v = eval_dfa4(cfg, x);
        vals[x] = (uint8_t)v;
        ones += v;
        if ((x & 63u) == 1u) {
            h_lo = mix64_w1(h_lo ^ (uint64_t)x);
        }
        h_lo = mix64_w1(h_lo ^ (((uint64_t)v << (x & 63u)) + (uint64_t)x * 0x9e3779b97f4a7c15ULL));
        h_hi = mix64_w1(h_hi + (((uint64_t)v << ((x * 7u) & 63u)) ^ ((uint64_t)x * 0x517cc1b727220a95ULL)));
    }

    W1CDfaOut o{};
    o.cfg_idx = cfg;
    o.sig_lo = h_lo;
    o.sig_hi = h_hi;
    o.ones_cnt = (uint16_t)ones;
    if (ones == 0u || ones == 255u) {
        p.out[local_id] = o;
        return;
    }

    uint32_t laws = S2_NONCONST;
    uint16_t best_per = 0u;
    for (uint32_t per = 2u; per <= 16u; ++per) {
        bool ok = true;
        for (uint32_t x = 1u; x <= 255u - per; ++x) {
            if (vals[x] != vals[x + per]) { ok = false; break; }
        }
        if (ok) {
            best_per = (uint16_t)per;
            laws |= S2_PERIODIC;
            break;
        }
    }

    bool ideal = (vals[1] == 0u);
    for (uint32_t x = 1u; x <= 120u && ideal; ++x) {
        if (vals[x] == 0u) continue;
        for (uint32_t y = x; y <= 255u - x; ++y) {
            if (vals[y] != 0u && vals[x + y] == 0u) { ideal = false; break; }
        }
    }
    if (ideal) laws |= S2_ADD_IDEAL;

    o.law_mask = laws;
    o.min_period = best_per;
    p.out[local_id] = o;
}

KERNEL void k_w1c_scan2bit_dfa(ParamsW1CDfa p) {
    uint64_t tid = W1_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w1c_dfa_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W1c-Stream: `10,941,048` (`222^3`) 2-Bit-State Stream Transducers
// ===========================================================================
// Synthesizes 2-input 4-state synchronous stream transducers `(out_tt16, ns0_tt16, ns1_tt16)`
// over Epoch-3's exact `222` 4-bit NPN truth tables (`(s0, s1, bL, bR) -> bit`, anchored to `f(0)=0`).
struct W1CStreamOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t cand_idx;
    uint32_t law_mask;
    uint16_t cost;
    uint8_t  dep_mask;
    uint8_t  ovf_cnt;
};

struct ParamsW1CStream {
    const uint16_t* npn_tts;
    const uint16_t* npn_costs;
    W1CStreamOut*   out;
    uint32_t        n_npn;
    uint32_t        start_idx;
    uint32_t        count;
    uint32_t        pad;
};

DEV uint64_t eval_stream2bit(uint16_t out_tt, uint16_t ns0_tt, uint16_t ns1_tt, uint64_t x, uint64_t y) {
    uint32_t s = 0u;
    uint64_t res = 0ULL;
    uint32_t bit_pos = 0u;
    while (x != 0ULL || y != 0ULL) {
        uint32_t bL = (uint32_t)(x & 1ULL);
        uint32_t bR = (uint32_t)(y & 1ULL);
        uint32_t idx = s | (bL << 2) | (bR << 3);
        uint32_t ob = (out_tt >> idx) & 1u;
        uint32_t n0 = (ns0_tt >> idx) & 1u;
        uint32_t n1 = (ns1_tt >> idx) & 1u;
        if (ob != 0u) res |= (1ULL << bit_pos);
        s = n0 | (n1 << 1);
        x >>= 1;
        y >>= 1;
        bit_pos++;
        if (bit_pos > 56u) return W1_OVF_U64;
    }
    // Bounded 4-state carry flush on trailing `(0, 0)` inputs until returning to resting state `s == 0`!
    for (uint32_t fl = 0u; fl < 4u && s != 0u; ++fl) {
        uint32_t idx = s; // bL = 0, bR = 0
        uint32_t ob = (out_tt >> idx) & 1u;
        uint32_t n0 = (ns0_tt >> idx) & 1u;
        uint32_t n1 = (ns1_tt >> idx) & 1u;
        if (ob != 0u) res |= (1ULL << bit_pos);
        s = n0 | (n1 << 1);
        bit_pos++;
    }
    if (s != 0u) return W1_OVF_U64;
    return res;
}

DEV void run_w1c_stream_one(uint32_t local_id, const ParamsW1CStream& p) {
    uint32_t gid = p.start_idx + local_id;
    uint32_t n = p.n_npn;
    uint32_t io  = gid % n;
    uint32_t tmp = gid / n;
    uint32_t in0 = tmp % n;
    uint32_t in1 = tmp / n;

    uint16_t out_tt = p.npn_tts[io];
    uint16_t ns0_tt = p.npn_tts[in0];
    uint16_t ns1_tt = p.npn_tts[in1];
    uint16_t cost   = (uint16_t)(p.npn_costs[io] + p.npn_costs[in0] + p.npn_costs[in1]);

    W1CStreamOut o{};
    o.cand_idx = gid;
    o.cost = cost;

    uint64_t tab[12][12];
    for (uint32_t x = 0u; x < 12u; ++x) {
        for (uint32_t y = 0u; y < 12u; ++y) {
            uint64_t v = eval_stream2bit(out_tt, ns0_tt, ns1_tt, (uint64_t)x, (uint64_t)y);
            if (v == W1_OVF_U64) {
                o.ovf_cnt = 1u;
                p.out[local_id] = o;
                return;
            }
            tab[x][y] = v;
        }
    }

    uint8_t dep = 0u;
    bool comm = true, id0 = true, cancel = true, add_hom = true, assoc = true;
    uint64_t h_lo = 0x243f6a8885a308d3ULL;
    uint64_t h_hi = 0x13198a2e03707344ULL;

    for (uint32_t x = 0u; x < 12u; ++x) {
        if (tab[x][0] != (uint64_t)x || tab[0][x] != (uint64_t)x) id0 = false;
        for (uint32_t y = 0u; y < 12u; ++y) {
            uint64_t v = tab[x][y];
            if (v != tab[0][y]) dep |= 1u;
            if (v != tab[x][0]) dep |= 2u;
            if (v != tab[y][x]) comm = false;
            uint32_t idx = x * 12u + y;
            h_lo = mix64_w1(h_lo ^ mix64_w1(v + (uint64_t)idx * 0x9e3779b97f4a7c15ULL));
            h_hi = mix64_w1(h_hi + mix64_w1(v ^ ((uint64_t)(idx + 1u) * 0x517cc1b727220a95ULL)));
        }
        for (uint32_t y1 = 0u; y1 < 12u && cancel; ++y1) {
            for (uint32_t y2 = y1 + 1u; y2 < 12u; ++y2) {
                if (tab[x][y1] == tab[x][y2] || tab[y1][x] == tab[y2][x]) {
                    cancel = false;
                    break;
                }
            }
        }
    }

    for (uint32_t x1 = 0u; x1 < 6u && add_hom; ++x1) {
        for (uint32_t x2 = 0u; x2 < 6u && add_hom; ++x2) {
            for (uint32_t y1 = 0u; y1 < 6u && add_hom; ++y1) {
                for (uint32_t y2 = 0u; y2 < 6u; ++y2) {
                    if (tab[x1 + x2][y1 + y2] != tab[x1][y1] + tab[x2][y2]) {
                        add_hom = false;
                        break;
                    }
                }
            }
        }
    }

    for (uint32_t x = 0u; x < 6u && assoc; ++x) {
        for (uint32_t y = 0u; y < 6u && assoc; ++y) {
            for (uint32_t z = 0u; z < 6u; ++z) {
                uint64_t xy = tab[x][y];
                uint64_t yz = tab[y][z];
                uint64_t lhs = (xy < 12ULL) ? tab[(uint32_t)xy][z] : eval_stream2bit(out_tt, ns0_tt, ns1_tt, xy, (uint64_t)z);
                uint64_t rhs = (yz < 12ULL) ? tab[x][(uint32_t)yz] : eval_stream2bit(out_tt, ns0_tt, ns1_tt, (uint64_t)x, yz);
                if (lhs == W1_OVF_U64 || rhs == W1_OVF_U64 || lhs != rhs) { assoc = false; break; }
            }
        }
    }

    uint32_t laws = 0u;
    if (dep != 0u) laws |= S2_NONCONST;
    if (comm)      laws |= S2_COMM;
    if (assoc)     laws |= S2_ASSOC;
    if (id0)       laws |= S2_ID0;
    if (cancel)    laws |= S2_CANCEL;
    if (add_hom)   laws |= S2_ADD_HOM;

    o.sig_lo = h_lo;
    o.sig_hi = h_hi;
    o.law_mask = laws;
    o.dep_mask = dep;
    p.out[local_id] = o;
}

KERNEL void k_w1c_scan2bit_stream(ParamsW1CStream p) {
    uint64_t tid = W1_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w1c_stream_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W1d: Pi_2 Quantifier Alternation & Minimal Skolem Witness (`TAG_PI2_SKOLEM`)
// ===========================================================================
// Scans candidate binary predicates `P(w, n)` on `n = 2..512`, testing universal
// existence `forall n in Domain, exists w in 1..n: P(w, n)` and recording the
// canonical minimal Skolem witness `w*(n) = min { w | P(w, n) }`!
struct W1DSkolemCand {
    uint16_t kind;     // 0: U1(w) & U2(op(n,w)), 1: (a*w mod n)==1, 2: sum-of-k-squares==n
    uint16_t pred1;    // 0: True, 1: IsPrime, 2: IsIrred_F2x, 3: IsSq, 4: IsOdd
    uint16_t pred2;    // same codes
    uint16_t op_code;  // 0: n - w, 1: n ^ w, 2: k_squares (1..4)
};

struct W1DSkolemOut {
    uint32_t cand_idx;
    uint32_t holds_all_ge4;
    uint32_t holds_even_ge4;
    uint32_t holds_odd_ge5;
    uint32_t holds_f2_odd_ge4; // n >= 4 with (n & 1) == 1 or clmod(n, 3) != 0
    uint32_t valid_count;
    uint32_t max_witness;
    uint32_t pad;
    uint16_t skolem_w[64]; // w*(n) for n = 0..63
};

struct ParamsW1D {
    const W1DSkolemCand* cands;
    W1DSkolemOut*        out;
    uint32_t             count;
    uint32_t             pad;
};

DEV bool is_prime_w1(uint32_t n) {
    if (n < 2u) return false;
    if (n == 2u) return true;
    if ((n & 1u) == 0u) return false;
    for (uint32_t d = 3u; d * d <= n; d += 2u) {
        if (n % d == 0u) return false;
    }
    return true;
}

DEV bool is_irred_f2x_w1(uint32_t p) {
    if (p < 2u) return false;
    uint32_t deg = bitlen_w1((uint64_t)p) - 1u;
    uint32_t lim = 1u << ((deg / 2u) + 1u);
    for (uint32_t d = 2u; d < lim && d < p; ++d) {
        if (clmod_w1((uint64_t)p, (uint64_t)d) == 0ULL) return false;
    }
    return true;
}

DEV bool is_sq_w1(uint32_t n) {
    for (uint32_t r = 0u; r * r <= n; ++r) {
        if (r * r == n) return true;
    }
    return false;
}

DEV bool eval_upred_w1(uint16_t code, uint32_t v) {
    if (code == 0u) return true;
    if (code == 1u) return is_prime_w1(v);
    if (code == 2u) return is_irred_f2x_w1(v);
    if (code == 3u) return is_sq_w1(v);
    return (v & 1u) == 1u;
}

DEV uint32_t min_k_sq_witness(uint32_t k_sq, uint32_t n) {
    // Returns 1 + smallest first square root `a` (`0` if impossible!), so `>0` means witness exists!
    if (k_sq == 1u) {
        for (uint32_t a = 0u; a * a <= n; ++a) {
            if (a * a == n) return a + 1u;
        }
        return 0u;
    }
    if (k_sq == 2u) {
        for (uint32_t a = 0u; 2u * a * a <= n; ++a) {
            if (is_sq_w1(n - a * a)) return a + 1u;
        }
        return 0u;
    }
    if (k_sq == 3u) {
        for (uint32_t a = 0u; 3u * a * a <= n; ++a) {
            uint32_t rem1 = n - a * a;
            for (uint32_t b = a; 2u * b * b <= rem1; ++b) {
                if (is_sq_w1(rem1 - b * b)) return a + 1u;
            }
        }
        return 0u;
    }
    for (uint32_t a = 0u; 4u * a * a <= n; ++a) {
        uint32_t rem1 = n - a * a;
        for (uint32_t b = a; 3u * b * b <= rem1; ++b) {
            uint32_t rem2 = rem1 - b * b;
            for (uint32_t c = b; 2u * c * c <= rem2; ++c) {
                if (is_sq_w1(rem2 - c * c)) return a + 1u;
            }
        }
    }
    return 0u;
}

DEV void run_w1d_one(uint32_t gid, const ParamsW1D& p) {
    W1DSkolemCand c = p.cands[gid];
    W1DSkolemOut o{};
    o.cand_idx = gid;
    o.holds_all_ge4 = 1u;
    o.holds_even_ge4 = 1u;
    o.holds_odd_ge5 = 1u;
    o.holds_f2_odd_ge4 = 1u;

    for (uint32_t n = 0u; n <= 512u; ++n) {
        uint32_t wit = 0u;
        if (c.kind == 0u) {
            for (uint32_t w = 1u; w <= n; ++w) {
                if (!eval_upred_w1(c.pred1, w)) continue;
                uint32_t u = (c.op_code == 0u) ? (n - w) : (n ^ w);
                if (eval_upred_w1(c.pred2, u)) {
                    wit = w;
                    break;
                }
            }
        } else if (c.kind == 1u) {
            // Bezout / Multiplicative Inverse Skolem witness for `a = c.pred1` mod `n` (when coprime!)
            uint32_t a = (uint32_t)c.pred1;
            if (n >= 2u && gcd_n_w1((uint64_t)a, (uint64_t)n) == 1ULL) {
                for (uint32_t w = 1u; w < n; ++w) {
                    if ((a * w) % n == 1u) { wit = w; break; }
                }
            } else {
                wit = 1u; // vacuously true outside coprime domain
            }
        } else {
            wit = min_k_sq_witness((uint32_t)c.op_code, n);
        }

        if (n < 64u) o.skolem_w[n] = (uint16_t)wit;
        if (wit != 0u) {
            o.valid_count++;
            if (wit > o.max_witness) o.max_witness = wit;
        } else {
            if (n >= 4u) o.holds_all_ge4 = 0u;
            if (n >= 4u && (n & 1u) == 0u) o.holds_even_ge4 = 0u;
            if (n >= 5u && (n & 1u) == 1u) o.holds_odd_ge5 = 0u;
            if (n >= 4u && (n & 1u) == 1u && (__builtin_popcount(n) & 1) == 1) o.holds_f2_odd_ge4 = 0u;
        }
    }
    p.out[gid] = o;
}

KERNEL void k_w1d_pi2_skolem(ParamsW1D p) {
    uint64_t tid = W1_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w1d_one((uint32_t)tid, p);
}

#if defined(W1_HOST_MAIN)
int main(int argc, char** argv) {
    if (argc < 4) {
        std::fprintf(stderr, "Usage: %s <w1a|w1b|w1c_dfa|w1c_stream|w1d> <in.bin> <out.bin>\n", argv[0]);
        return 2;
    }
    std::string mode = argv[1];
    FILE* fi = std::fopen(argv[2], "rb");
    if (!fi) return 3;
    std::fseek(fi, 0, SEEK_END);
    size_t sz = (size_t)std::ftell(fi);
    std::fseek(fi, 0, SEEK_SET);
    std::vector<uint8_t> buf(sz);
    if (sz > 0 && std::fread(buf.data(), 1, sz, fi) != sz) { std::fclose(fi); return 4; }
    std::fclose(fi);

    FILE* fo = std::fopen(argv[3], "wb");
    if (!fo) return 5;

    if (mode == "w1a") {
        uint32_t hdr[4];
        std::memcpy(hdr, buf.data(), 16);
        uint32_t n_comp = hdr[0], start_idx = hdr[1], count = hdr[2];
        const FracCompDag* dags = reinterpret_cast<const FracCompDag*>(buf.data() + 16);
        std::vector<W1AOut> out(count);
        ParamsW1A p{dags, out.data(), n_comp, start_idx, count, 0u};
        for (uint32_t i = 0u; i < count; ++i) run_w1a_one(i, p);
        std::fwrite(out.data(), sizeof(W1AOut), count, fo);
    } else if (mode == "w1b") {
        uint32_t hdr[4];
        std::memcpy(hdr, buf.data(), 16);
        uint32_t n_ops = hdr[0], n_rels = hdr[1], count = hdr[2];
        size_t off1 = 16;
        size_t off2 = off1 + (size_t)n_ops * 65536ULL * sizeof(uint64_t);
        size_t off3 = off2 + (size_t)n_rels * 65536ULL * sizeof(uint8_t);
        const uint64_t* op_tab = reinterpret_cast<const uint64_t*>(buf.data() + off1);
        const uint8_t* rel_tab = reinterpret_cast<const uint8_t*>(buf.data() + off2);
        const W1BCand* cands   = reinterpret_cast<const W1BCand*>(buf.data() + off3);
        std::vector<W1BOut> out(count);
        ParamsW1B p{op_tab, rel_tab, cands, out.data(), count, 0u};
        for (uint32_t i = 0u; i < count; ++i) run_w1b_one(i, p);
        std::fwrite(out.data(), sizeof(W1BOut), count, fo);
    } else if (mode == "w1c_dfa") {
        uint32_t hdr[2];
        std::memcpy(hdr, buf.data(), 8);
        uint32_t start_idx = hdr[0], count = hdr[1];
        std::vector<W1CDfaOut> out(count);
        ParamsW1CDfa p{out.data(), start_idx, count};
        for (uint32_t i = 0u; i < count; ++i) run_w1c_dfa_one(i, p);
        std::fwrite(out.data(), sizeof(W1CDfaOut), count, fo);
    } else if (mode == "w1c_stream") {
        uint32_t hdr[4];
        std::memcpy(hdr, buf.data(), 16);
        uint32_t n_npn = hdr[0], start_idx = hdr[1], count = hdr[2];
        const uint16_t* tts   = reinterpret_cast<const uint16_t*>(buf.data() + 16);
        const uint16_t* costs = reinterpret_cast<const uint16_t*>(buf.data() + 16 + (size_t)n_npn * sizeof(uint16_t));
        std::vector<W1CStreamOut> out(count);
        ParamsW1CStream p{tts, costs, out.data(), n_npn, start_idx, count, 0u};
        for (uint32_t i = 0u; i < count; ++i) run_w1c_stream_one(i, p);
        std::fwrite(out.data(), sizeof(W1CStreamOut), count, fo);
    } else if (mode == "w1d") {
        uint32_t hdr[2];
        std::memcpy(hdr, buf.data(), 8);
        uint32_t count = hdr[0];
        const W1DSkolemCand* cands = reinterpret_cast<const W1DSkolemCand*>(buf.data() + 8);
        std::vector<W1DSkolemOut> out(count);
        ParamsW1D p{cands, out.data(), count, 0u};
        for (uint32_t i = 0u; i < count; ++i) run_w1d_one(i, p);
        std::fwrite(out.data(), sizeof(W1DSkolemOut), count, fo);
    } else {
        std::fclose(fo);
        return 6;
    }

    std::fclose(fo);
    return 0;
}
#endif
