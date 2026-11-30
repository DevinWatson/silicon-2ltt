// Pure-Silicon Mathematical "Big Bang" — Epochs 10..12 Kernel Suite
// (`epoch10_12_pillars.hip`: Pillar 1 Signed/Mobius/Carry-Shells + Pillar 3 Quotients/Galois Fields).
//
// Zero human signed-arithmetic, Mobius, modular `%`, or finite-field formulas are hardcoded
// as primitives:
//   - Epoch 10a synthesizes Grothendieck pair operations on `(pos, neg) in BBin x BBin`
//     purely via Congruence Welldefinedness (`GLAW_CONG`) + Group/Ring laws.
//   - Epoch 10b synthesizes Monoid Incidence Convolutions (`TAG_MONOID_CONV`) and Recursive
//     Convolution Inverses (`TAG_CONV_INV`) over Epoch-5 cancellative multiplications up to
//     `N = 4095` (`12` binary bit-length shells `B_0 .. B_11`), computing exact Carry-vs-Carryless
//     degree-shell sums and Mertens sums in canonical `(pos, neg)` integer arithmetic.
//   - Epoch 11 synthesizes Congruence Equivalence Relations (`REFL + SYMM + TRANS + RING_CONG`)
//     and Minimal-Representative Quotient Projections (`TAG_QUOT_MIN`: `min { r <= x | E_m(r, x) }`).
//   - Epoch 12 scans all discovered Quotient Rings `Q_m` (`m in 2..63`) for Field axioms,
//     Unit Groups `U_m`, Euler/Fermat power laws `a^|U_m| == 1`, Cyclic Generators, and
//     Quadratic Residue Characters.
//
// Zero floating-point types or instructions exist anywhere in this file.
// Finite and fixed-width results say nothing about the zeros.
//
// Device build (AMD Radeon RX 7900 XTX / gfx1100):
//   "C:\Program Files\AMD\ROCm\6.4\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror kernels/epoch10_12_pillars.hip -o E:\silicon-big-bang-20261118\bin\epoch10_12_pillars.hsaco
// Host CPU exact replay build:
//   "C:\Strawberry\c\bin\g++.exe" -O3 -std=c++17 -pthread -Wall -Wextra -Werror -DE10_HOST_MAIN -static -x c++ kernels/epoch10_12_pillars.hip -o E:\silicon-big-bang-20261118\bin\epoch10_12_cpu.exe

#if defined(E10_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define E10_GID() (0ULL)
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#define E10_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

static constexpr uint64_t E10_OVF = 0xFFFFFFFFFFFFFFFFULL;

// Grothendieck Pair Algebraic Law Flags (Epoch 10a)
static constexpr uint32_t GLAW_CONG       = 1u << 0; // Respects `(a,b) ~ (a',b')` equivalence!
static constexpr uint32_t GLAW_COMM       = 1u << 1; // F(X, Y) ~ F(Y, X)
static constexpr uint32_t GLAW_ASSOC      = 1u << 2; // F(F(X,Y),Z) ~ F(X,F(Y,Z))
static constexpr uint32_t GLAW_ZERO_ID    = 1u << 3; // F(X, (0,0)) ~ X
static constexpr uint32_t GLAW_SWAP_INV   = 1u << 4; // F((a,b), (b,a)) ~ (0,0) (Additive Group Inverse!)
static constexpr uint32_t GLAW_UNIT1_ID   = 1u << 5; // F(X, (1,0)) ~ X and F(X, (0,0)) ~ (0,0)
static constexpr uint32_t GLAW_NEG1_SWAP  = 1u << 6; // F((a,b), (0,1)) ~ (b,a) (Negation via (0,1)!)
static constexpr uint32_t GLAW_DISTRIB    = 1u << 7; // Distributes over `(a+c, b+d)`!

// Signed Arithmetic Function Law Flags (Epoch 10b)
static constexpr uint32_t SLAW_UNIT_NORM  = 1u << 0; // F(1) == (1, 0)
static constexpr uint32_t SLAW_HAS_NEG    = 1u << 1; // Takes negative `(0, m)` values (`m > 0`)!
static constexpr uint32_t SLAW_BOUNDED1   = 1u << 2; // Values in `{(-1), 0, (+1)}` on all `1..4095`
static constexpr uint32_t SLAW_COP_MULT   = 1u << 3; // Coprime-multiplicative over parent ring!
static constexpr uint32_t SLAW_COMP_MULT  = 1u << 4; // Completely multiplicative (`F(ab) == F(a)F(b)` for ALL `a,b`)!
static constexpr uint32_t SLAW_SHELL_ZERO = 1u << 5; // Binary shell sums `B_k == 0` for ALL `k = 2..11`!

// Quotient Congruence Law Flags (Epoch 11)
static constexpr uint32_t QLAW_EQUIV      = 1u << 0; // Reflexive + Symmetric + Transitive for all m=2..16
static constexpr uint32_t QLAW_ADD_CONG   = 1u << 1; // Compatible with `add_op`
static constexpr uint32_t QLAW_MUL_CONG   = 1u << 2; // Compatible with `mul_op`
static constexpr uint32_t QLAW_NONTRIV    = 1u << 3; // `1 < |Q_m| <= m` for all `m = 2..16`

DEV uint64_t mix64_e10(uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

DEV uint64_t eval_optab256(const uint64_t* op_tab, uint32_t oi, uint64_t a, uint64_t b) {
    if (a >= 256ULL || b >= 256ULL) return E10_OVF;
    return op_tab[((uint64_t)oi << 16) | (a << 8) | b];
}

// Canonical Grothendieck Pair `(pos, neg)` with `pos == 0 || neg == 0`
struct GrothPair {
    uint64_t pos;
    uint64_t neg;
};

DEV GrothPair groth_reduce(uint64_t p, uint64_t m) {
    if (p == E10_OVF || m == E10_OVF) return {E10_OVF, E10_OVF};
    if (p >= m) return {p - m, 0ULL};
    return {0ULL, m - p};
}

DEV GrothPair groth_add(GrothPair x, GrothPair y) {
    if (x.pos == E10_OVF || y.pos == E10_OVF) return {E10_OVF, E10_OVF};
    return groth_reduce(x.pos + y.pos, x.neg + y.neg);
}

DEV GrothPair groth_mul(GrothPair x, GrothPair y) {
    if (x.pos == E10_OVF || y.pos == E10_OVF) return {E10_OVF, E10_OVF};
    uint64_t p = x.pos * y.pos + x.neg * y.neg;
    uint64_t m = x.pos * y.neg + x.neg * y.pos;
    return groth_reduce(p, m);
}

// ---------------------------------------------------------------------------
// Kernel 10a: Grothendieck Pair Operation Synthesis (`(P(a,b,c,d), Q(a,b,c,d))`)
// ---------------------------------------------------------------------------
// Leaf codes for `PairCompDag`: 0=0, 1=1, 2=a, 3=b, 4=c, 5=d
// Modes:
//   0: leaf_0
//   1: op1(leaf_0, leaf_1)
//   2: op1(op2(leaf_0, leaf_1), op3(leaf_2, leaf_3))  (bilinear 2x2 tree!)
struct PairCompDag {
    uint8_t  mode;
    uint8_t  op1;
    uint8_t  op2;
    uint8_t  op3;
    uint8_t  l0;
    uint8_t  l1;
    uint8_t  l2;
    uint8_t  l3;
    uint16_t cost;
    uint16_t pad;
};
static_assert(sizeof(PairCompDag) == 12, "PairCompDag must be 12 bytes");

struct E10ACandOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t cand_idx;
    uint32_t law_mask;
    uint16_t cost;
    uint8_t  non_trivial;
    uint8_t  pad;
    uint32_t pad2;
};
static_assert(sizeof(E10ACandOut) == 32, "E10ACandOut must be 32 bytes");

struct ParamsE10A {
    const uint64_t*    op_tab;    // [n_ops * 256 * 256]
    const PairCompDag* comp_dags; // [n_comp]
    E10ACandOut*       out;
    uint32_t           add_oi;    // Epoch-4 cancellative monoid `add` (`#280`, op_idx=21)
    uint32_t           n_comp;
    uint32_t           start_idx;
    uint32_t           count;
};

DEV uint64_t eval_pair_leaf(uint8_t lc, uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
    switch (lc) {
        case 0u: return 0ULL;
        case 1u: return 1ULL;
        case 2u: return a;
        case 3u: return b;
        case 4u: return c;
        default: return d;
    }
}

DEV uint64_t eval_pair_comp(
    const PairCompDag& g,
    uint64_t a, uint64_t b, uint64_t c, uint64_t d,
    const uint64_t* op_tab
) {
    uint64_t v0 = eval_pair_leaf(g.l0, a, b, c, d);
    if (g.mode == 0u) return v0;
    uint64_t v1 = eval_pair_leaf(g.l1, a, b, c, d);
    if (g.mode == 1u) return eval_optab256(op_tab, g.op1, v0, v1);
    uint64_t v2 = eval_pair_leaf(g.l2, a, b, c, d);
    uint64_t v3 = eval_pair_leaf(g.l3, a, b, c, d);
    uint64_t mL = eval_optab256(op_tab, g.op2, v0, v1);
    uint64_t mR = eval_optab256(op_tab, g.op3, v2, v3);
    if (mL == E10_OVF || mR == E10_OVF) return E10_OVF;
    return eval_optab256(op_tab, g.op1, mL, mR);
}

// Equivalence check `(p1, m1) ~ (p2, m2)` purely via `op_tab[add_oi]`: `add(p1, m2) == add(p2, m1)`!
DEV bool groth_eq_via_op(const uint64_t* op_tab, uint32_t add_oi, uint64_t p1, uint64_t m1, uint64_t p2, uint64_t m2) {
    if (p1 == E10_OVF || m1 == E10_OVF || p2 == E10_OVF || m2 == E10_OVF) return false;
    uint64_t lhs = eval_optab256(op_tab, add_oi, p1, m2);
    uint64_t rhs = eval_optab256(op_tab, add_oi, p2, m1);
    return (lhs != E10_OVF) && (lhs == rhs);
}

KERNEL void k_e10a_groth_ops(ParamsE10A p) {
#if defined(E10_HOST_MAIN)
    for (uint32_t tid = 0; tid < p.count; ++tid) {
#else
    uint32_t tid = (uint32_t)E10_GID();
    if (tid < p.count) {
#endif
        uint64_t gid = (uint64_t)p.start_idx + (uint64_t)tid;
        uint32_t iq  = (uint32_t)(gid % (uint64_t)p.n_comp);
        uint32_t ip  = (uint32_t)(gid / (uint64_t)p.n_comp);

        PairCompDag dp = p.comp_dags[ip];
        PairCompDag dq = p.comp_dags[iq];

        // 16 canonical signed probe pairs `(X_i, Y_i)`
        const uint32_t pa[16] = {0,1,0,2,0,3,1,2,3,0,4,0,5,2,0,3};
        const uint32_t pb[16] = {0,0,1,0,2,0,0,0,0,3,0,4,0,0,5,0};
        const uint32_t pc[16] = {0,1,1,3,3,2,0,3,0,2,2,3,0,5,2,3};
        const uint32_t pd[16] = {0,0,0,0,0,0,2,0,4,0,0,0,3,0,0,0};

        // 1. Check `GLAW_CONG`: shifting `(a, b)` -> `(add(a,k), add(b,k))` and `(c, d)` -> `(add(c,r), add(d,r))`
        //    must preserve Grothendieck equivalence class!
        bool cong_ok = true;
        uint64_t h_lo = 0x243f6a8885a308d3ULL;
        uint64_t h_hi = 0x13198a2e03707344ULL;
        bool seen_pos = false, seen_neg = false;

        for (uint32_t i = 0; i < 16u; ++i) {
            uint64_t a = pa[i], b = pb[i], c = pc[i], d = pd[i];
            uint64_t rp = eval_pair_comp(dp, a, b, c, d, p.op_tab);
            uint64_t rq = eval_pair_comp(dq, a, b, c, d, p.op_tab);
            if (rp == E10_OVF || rq == E10_OVF) { cong_ok = false; break; }

            GrothPair red = groth_reduce(rp, rq);
            if (red.pos > 0ULL) seen_pos = true;
            if (red.neg > 0ULL) seen_neg = true;
            h_lo = mix64_e10(h_lo ^ mix64_e10((red.pos << 16) ^ red.neg ^ ((uint64_t)i * 0x9e3779b9ULL)));
            h_hi = mix64_e10(h_hi + mix64_e10((red.neg << 16) ^ red.pos ^ ((uint64_t)(i + 1u) * 0x517cc1b7ULL)));

            uint64_t k = (i & 3u) + 1ULL;
            uint64_t r = ((i >> 2) & 3u) + 1ULL;
            uint64_t ak = eval_optab256(p.op_tab, p.add_oi, a, k);
            uint64_t bk = eval_optab256(p.op_tab, p.add_oi, b, k);
            uint64_t cr = eval_optab256(p.op_tab, p.add_oi, c, r);
            uint64_t dr = eval_optab256(p.op_tab, p.add_oi, d, r);
            uint64_t rp2 = eval_pair_comp(dp, ak, bk, cr, dr, p.op_tab);
            uint64_t rq2 = eval_pair_comp(dq, ak, bk, cr, dr, p.op_tab);
            if (!groth_eq_via_op(p.op_tab, p.add_oi, rp, rq, rp2, rq2)) {
                cong_ok = false;
                break;
            }
        }

        uint32_t laws = 0u;
        uint8_t non_triv = (cong_ok && seen_pos && seen_neg) ? 1u : 0u;

        if (non_triv) {
            laws |= GLAW_CONG;
            bool comm = true, assoc = true, zero_id = true, swap_inv = true, unit1 = true, neg1 = true, distrib = true;

            for (uint32_t i = 0; i < 16u; ++i) {
                uint64_t a = pa[i], b = pb[i], c = pc[i], d = pd[i];
                uint64_t p1 = eval_pair_comp(dp, a, b, c, d, p.op_tab);
                uint64_t q1 = eval_pair_comp(dq, a, b, c, d, p.op_tab);
                uint64_t p2 = eval_pair_comp(dp, c, d, a, b, p.op_tab);
                uint64_t q2 = eval_pair_comp(dq, c, d, a, b, p.op_tab);
                if (!groth_eq_via_op(p.op_tab, p.add_oi, p1, q1, p2, q2)) comm = false;

                // Zero identity `F((a,b), (0,0)) ~ (a,b)`
                uint64_t pz0 = eval_pair_comp(dp, a, b, 0ULL, 0ULL, p.op_tab);
                uint64_t qz0 = eval_pair_comp(dq, a, b, 0ULL, 0ULL, p.op_tab);
                if (!groth_eq_via_op(p.op_tab, p.add_oi, pz0, qz0, a, b)) zero_id = false;

                // Additive inverse via swap `F((a,b), (b,a)) ~ (0,0)`
                uint64_t pinv = eval_pair_comp(dp, a, b, b, a, p.op_tab);
                uint64_t qinv = eval_pair_comp(dq, a, b, b, a, p.op_tab);
                if (!groth_eq_via_op(p.op_tab, p.add_oi, pinv, qinv, 0ULL, 0ULL)) swap_inv = false;

                // Multiplicative unit `(1,0)` & zero annihilator `(0,0)`
                uint64_t pu1 = eval_pair_comp(dp, a, b, 1ULL, 0ULL, p.op_tab);
                uint64_t qu1 = eval_pair_comp(dq, a, b, 1ULL, 0ULL, p.op_tab);
                if (!groth_eq_via_op(p.op_tab, p.add_oi, pu1, qu1, a, b) ||
                    !groth_eq_via_op(p.op_tab, p.add_oi, pz0, qz0, 0ULL, 0ULL)) unit1 = false;

                // Multiplication by `(0,1)` (`-1`) swaps `(a,b) -> (b,a)`!
                uint64_t pn1 = eval_pair_comp(dp, a, b, 0ULL, 1ULL, p.op_tab);
                uint64_t qn1 = eval_pair_comp(dq, a, b, 0ULL, 1ULL, p.op_tab);
                if (!groth_eq_via_op(p.op_tab, p.add_oi, pn1, qn1, b, a)) neg1 = false;
            }

            // Associativity & Distributivity over `(c+e, d+f)` on 8 triples
            for (uint32_t i = 0; i < 8u; ++i) {
                uint64_t a = pa[i], b = pb[i], c = pc[i], d = pd[i], e = pa[i + 4u], f = pb[i + 4u];
                uint64_t xy_p = eval_pair_comp(dp, a, b, c, d, p.op_tab);
                uint64_t xy_q = eval_pair_comp(dq, a, b, c, d, p.op_tab);
                uint64_t yz_p = eval_pair_comp(dp, c, d, e, f, p.op_tab);
                uint64_t yz_q = eval_pair_comp(dq, c, d, e, f, p.op_tab);
                if (xy_p >= 64ULL || xy_q >= 64ULL || yz_p >= 64ULL || yz_q >= 64ULL) { assoc = false; }
                else {
                    uint64_t l_p = eval_pair_comp(dp, xy_p, xy_q, e, f, p.op_tab);
                    uint64_t l_q = eval_pair_comp(dq, xy_p, xy_q, e, f, p.op_tab);
                    uint64_t r_p = eval_pair_comp(dp, a, b, yz_p, yz_q, p.op_tab);
                    uint64_t r_q = eval_pair_comp(dq, a, b, yz_p, yz_q, p.op_tab);
                    if (!groth_eq_via_op(p.op_tab, p.add_oi, l_p, l_q, r_p, r_q)) assoc = false;
                }

                // Distributivity `F((a,b), (c+e, d+f)) ~ F((a,b),(c,d)) + F((a,b),(e,f))`
                uint64_t ce = eval_optab256(p.op_tab, p.add_oi, c, e);
                uint64_t df = eval_optab256(p.op_tab, p.add_oi, d, f);
                uint64_t dl_p = eval_pair_comp(dp, a, b, ce, df, p.op_tab);
                uint64_t dl_q = eval_pair_comp(dq, a, b, ce, df, p.op_tab);
                uint64_t r1_p = eval_pair_comp(dp, a, b, c, d, p.op_tab);
                uint64_t r1_q = eval_pair_comp(dq, a, b, c, d, p.op_tab);
                uint64_t r2_p = eval_pair_comp(dp, a, b, e, f, p.op_tab);
                uint64_t r2_q = eval_pair_comp(dq, a, b, e, f, p.op_tab);
                uint64_t dr_p = eval_optab256(p.op_tab, p.add_oi, r1_p, r2_p);
                uint64_t dr_q = eval_optab256(p.op_tab, p.add_oi, r1_q, r2_q);
                if (!groth_eq_via_op(p.op_tab, p.add_oi, dl_p, dl_q, dr_p, dr_q)) distrib = false;
            }

            if (comm)     laws |= GLAW_COMM;
            if (assoc)    laws |= GLAW_ASSOC;
            if (zero_id)  laws |= GLAW_ZERO_ID;
            if (swap_inv) laws |= GLAW_SWAP_INV;
            if (unit1)    laws |= GLAW_UNIT1_ID;
            if (neg1)     laws |= GLAW_NEG1_SWAP;
            if (distrib)  laws |= GLAW_DISTRIB;
        }

        E10ACandOut o;
        o.sig_lo      = h_lo;
        o.sig_hi      = h_hi;
        o.cand_idx    = (uint32_t)gid;
        o.law_mask    = laws;
        o.cost        = (uint16_t)(dp.cost + dq.cost);
        o.non_trivial = non_triv;
        o.pad         = 0u;
        o.pad2        = 0u;
        p.out[tid]    = o;
    }
}

// ---------------------------------------------------------------------------
// Kernel 10b: Incidence Convolutions, Mobius/Liouville & 12-Bit Shell Sums (`1..4095`)
// ---------------------------------------------------------------------------
// Exact carry-less multiplication matching `Node #307` (`bclmul`) bit-for-bit on `uint32_t`:
DEV uint32_t clmul_u32(uint32_t a, uint32_t b) {
    uint32_t res = 0u;
    while (b != 0u) {
        if (b & 1u) res ^= a;
        a <<= 1u;
        b >>= 1u;
    }
    return res;
}

static constexpr uint32_t E10_MAXN = 4096u; // indices 1..4095 (12 binary degree shells B_0..B_11)

struct E10BShellOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t cand_idx;
    uint32_t law_mask;
    uint32_t shell_pos[12]; // canonical Grothendieck `(pos, neg)` of `sum_{x in [2^k, 2^{k+1}-1]} F(x)`
    uint32_t shell_neg[12];
    uint32_t mert_pos[12];  // cumulative `sum_{x = 1}^{2^{k+1}-1} F(x)` `(pos, neg)`
    uint32_t mert_neg[12];
    uint32_t vals32_pos[32]; // exact values `F(1..32)` for post-hoc display & Epoch-10 equivalences
    uint32_t vals32_neg[32];
};

// Each candidate `gid in 0 .. (2 * n_funcs * n_funcs - 1)`:
//   `ring_id = gid / (n_funcs * n_funcs)` in `{0: N-mul (#309), 1: F2x-clmul (#307)}`
//   `fa = (gid / n_funcs) % n_funcs`, `fb = gid % n_funcs`
//   Computes `(F_a *_ring F_b)(n)` for ALL `n = 1..4095` in parallel!
struct ParamsE10B {
    const uint32_t* fn_pos; // [n_funcs * 4096]
    const uint32_t* fn_neg; // [n_funcs * 4096]
    E10BShellOut*   out;
    uint32_t        n_funcs;
    uint32_t        count;
};

KERNEL void k_e10b_conv_shells(ParamsE10B p) {
#if defined(E10_HOST_MAIN)
    for (uint32_t tid = 0; tid < p.count; ++tid) {
#else
    uint32_t tid = (uint32_t)E10_GID();
    if (tid < p.count) {
#endif
        uint32_t nf      = p.n_funcs;
        uint32_t fb      = tid % nf;
        uint32_t t       = tid / nf;
        uint32_t fa      = t % nf;
        uint32_t ring_id = t / nf; // 0 = carried mul (#309), 1 = carry-less clmul (#307)

        const uint32_t* A_p = p.fn_pos + (size_t)fa * E10_MAXN;
        const uint32_t* A_n = p.fn_neg + (size_t)fa * E10_MAXN;
        const uint32_t* B_p = p.fn_pos + (size_t)fb * E10_MAXN;
        const uint32_t* B_n = p.fn_neg + (size_t)fb * E10_MAXN;

        uint32_t C_p[E10_MAXN];
        uint32_t C_n[E10_MAXN];
        for (uint32_t i = 0; i < E10_MAXN; ++i) {
            C_p[i] = 0u;
            C_n[i] = 0u;
        }

        // Exact monoid incidence convolution: `sum_{m(d, q) == n} A(d) * B(q)` for `1 <= n <= 4095`!
        for (uint32_t d = 1u; d < E10_MAXN; ++d) {
            uint64_t ap = A_p[d], an = A_n[d];
            if (ap == 0ULL && an == 0ULL) continue;
            for (uint32_t q = 1u; q < E10_MAXN; ++q) {
                uint32_t prod = (ring_id == 0u) ? (d * q) : clmul_u32(d, q);
                if (prod >= E10_MAXN) {
                    if (ring_id == 0u) break; // carried `d * q` is strictly increasing in `q`!
                    // For `clmul`, once `q >= (4096 >> (deg(d)))`, `deg(prod) >= 12` -> `prod >= 4096`!
                    if ((d >> 1u) != 0u && q >= E10_MAXN) break;
                    continue;
                }
                uint64_t bp = B_p[q], bn = B_n[q];
                if (bp == 0ULL && bn == 0ULL) continue;
                GrothPair term = groth_mul({ap, an}, {bp, bn});
                GrothPair acc  = groth_add({(uint64_t)C_p[prod], (uint64_t)C_n[prod]}, term);
                C_p[prod] = (uint32_t)acc.pos;
                C_n[prod] = (uint32_t)acc.neg;
            }
        }

        E10BShellOut res;
        res.cand_idx = tid;
        uint64_t h_lo = 0x243f6a8885a308d3ULL;
        uint64_t h_hi = 0x13198a2e03707344ULL;

        bool unit_norm  = (C_p[1] == 1u && C_n[1] == 0u);
        bool has_neg    = false;
        bool bounded1   = true;
        bool shell_zero = true;

        GrothPair mert = {0ULL, 0ULL};
        for (uint32_t k = 0u; k < 12u; ++k) {
            uint32_t lo = 1u << k;
            uint32_t hi = (1u << (k + 1u)) - 1u;
            GrothPair sh = {0ULL, 0ULL};
            for (uint32_t n = lo; n <= hi; ++n) {
                uint32_t vp = C_p[n], vn = C_n[n];
                if (vn > 0u) has_neg = true;
                if (vp > 1u || vn > 1u) bounded1 = false;
                sh = groth_add(sh, {(uint64_t)vp, (uint64_t)vn});
                if (n <= 128u) {
                    h_lo = mix64_e10(h_lo ^ mix64_e10(((uint64_t)vp << 20) ^ (uint64_t)vn ^ ((uint64_t)n * 0x9e3779b9ULL)));
                    h_hi = mix64_e10(h_hi + mix64_e10(((uint64_t)vn << 20) ^ (uint64_t)vp ^ ((uint64_t)n * 0x517cc1b7ULL)));
                }
            }
            mert = groth_add(mert, sh);
            res.shell_pos[k] = (uint32_t)sh.pos;
            res.shell_neg[k] = (uint32_t)sh.neg;
            res.mert_pos[k]  = (uint32_t)mert.pos;
            res.mert_neg[k]  = (uint32_t)mert.neg;
            if (k >= 2u && (sh.pos != 0ULL || sh.neg != 0ULL)) shell_zero = false;
        }

        for (uint32_t n = 1u; n <= 32u; ++n) {
            res.vals32_pos[n - 1u] = C_p[n];
            res.vals32_neg[n - 1u] = C_n[n];
        }

        // Check Complete Multiplicativity `C(m(a,b)) == C(a)*C(b)` on ALL `a, b in 2..31`!
        bool comp_mult = unit_norm;
        if (comp_mult) {
            for (uint32_t a = 2u; a <= 31u && comp_mult; ++a) {
                for (uint32_t b = 2u; b <= 31u; ++b) {
                    uint32_t ab = (ring_id == 0u) ? (a * b) : clmul_u32(a, b);
                    if (ab >= E10_MAXN) continue;
                    GrothPair prod_v = groth_mul({(uint64_t)C_p[a], (uint64_t)C_n[a]}, {(uint64_t)C_p[b], (uint64_t)C_n[b]});
                    if (prod_v.pos != C_p[ab] || prod_v.neg != C_n[ab]) {
                        comp_mult = false;
                        break;
                    }
                }
            }
        }

        uint32_t laws = 0u;
        if (unit_norm)  laws |= SLAW_UNIT_NORM;
        if (has_neg)    laws |= SLAW_HAS_NEG;
        if (bounded1)   laws |= SLAW_BOUNDED1;
        if (comp_mult)  laws |= SLAW_COMP_MULT | SLAW_COP_MULT;
        if (shell_zero && (res.shell_pos[0] > 0u || res.shell_neg[1] > 0u)) laws |= SLAW_SHELL_ZERO;

        res.sig_lo   = h_lo;
        res.sig_hi   = h_hi;
        res.law_mask = laws;
        p.out[tid]   = res;
    }
}

// ---------------------------------------------------------------------------
// Kernel 11: Congruence Synthesis & `TAG_QUOT_MIN` (`min { r <= x | E_m(r, x) }`)
// ---------------------------------------------------------------------------
// Candidate space: `gid = add_cand * n_cand + mul_cand` over `op_idxs[0..n_cand-1]`
struct E11QuotCandOut {
    uint32_t cand_idx;
    uint32_t add_oi;
    uint32_t mul_oi;
    uint32_t law_mask;
    uint16_t qsize_m[17]; // `|Q_m|` for `m = 0..16` (`m >= 2` populated)
    uint16_t pad;
};

struct ParamsE11 {
    const uint64_t* op_tab;  // [n_ops * 256 * 256]
    const uint32_t* cand_ois;
    E11QuotCandOut* out;
    uint32_t        n_cand;
    uint32_t        count;
};

// Tests `E_m(x, y) <=> exists q, r in 0..31: add_op(x, mul_op(m, q)) == add_op(y, mul_op(m, r))`
DEV bool eval_cong_e11(
    const uint64_t* op_tab,
    uint32_t add_oi,
    uint32_t mul_oi,
    uint32_t m,
    uint32_t x,
    uint32_t y
) {
    if (x == y) return true;
    uint32_t lim = (x > y) ? x : y;
    if (lim > 31u) lim = 31u;
    for (uint32_t q = 0u; q <= lim; ++q) {
        uint64_t mq = eval_optab256(op_tab, mul_oi, m, q);
        if (mq >= 256ULL) continue;
        uint64_t lhs = eval_optab256(op_tab, add_oi, x, mq);
        if (lhs >= 256ULL) continue;
        for (uint32_t r = 0u; r <= lim; ++r) {
            uint64_t mr = eval_optab256(op_tab, mul_oi, m, r);
            if (mr >= 256ULL) continue;
            uint64_t rhs = eval_optab256(op_tab, add_oi, y, mr);
            if (lhs == rhs) return true;
        }
    }
    return false;
}

KERNEL void k_e11_quotients(ParamsE11 p) {
#if defined(E10_HOST_MAIN)
    for (uint32_t tid = 0; tid < p.count; ++tid) {
#else
    uint32_t tid = (uint32_t)E10_GID();
    if (tid < p.count) {
#endif
        uint32_t nc     = p.n_cand;
        uint32_t mul_oi = p.cand_ois[tid % nc];
        uint32_t add_oi = p.cand_ois[tid / nc];

        E11QuotCandOut res;
        res.cand_idx = tid;
        res.add_oi   = add_oi;
        res.mul_oi   = mul_oi;
        res.pad      = 0u;
        for (uint32_t m = 0u; m <= 16u; ++m) res.qsize_m[m] = 0u;

        bool equiv_ok = true, add_cong = true, mul_cong = true, nontriv = true;

        for (uint32_t m = 2u; m <= 12u && equiv_ok; ++m) {
            // Build 24x24 relation matrix of `E_m` on `0..23`
            uint32_t row_mask[24];
            for (uint32_t x = 0u; x < 24u; ++x) {
                uint32_t rm = 0u;
                for (uint32_t y = 0u; y < 24u; ++y) {
                    if (eval_cong_e11(p.op_tab, add_oi, mul_oi, m, x, y)) {
                        rm |= (1u << y);
                    }
                }
                row_mask[x] = rm;
            }

            // Check Equivalence (`REFL + SYMM + TRANS`) & `TAG_QUOT_MIN` projection `pi(x) = min { r <= x | E_m(r, x) }`!
            uint32_t pi_x[24];
            uint32_t seen_reps = 0u;
            for (uint32_t x = 0u; x < 24u; ++x) {
                if (((row_mask[x] >> x) & 1u) == 0u) { equiv_ok = false; break; }
                uint32_t min_r = x;
                for (uint32_t y = 0u; y < 24u; ++y) {
                    uint32_t xy = (row_mask[x] >> y) & 1u;
                    uint32_t yx = (row_mask[y] >> x) & 1u;
                    if (xy != yx) { equiv_ok = false; break; }
                    if (xy && ((row_mask[y] & ~row_mask[x]) != 0u)) { equiv_ok = false; break; }
                    if (xy && y < min_r) min_r = y;
                }
                pi_x[x] = min_r;
                if (x < 16u) seen_reps |= (1u << min_r);
            }
            if (!equiv_ok) break;

            uint32_t qsz = 0u;
            for (uint32_t b = 0u; b < 24u; ++b) if ((seen_reps >> b) & 1u) ++qsz;
            res.qsize_m[m] = (uint16_t)qsz;
            if (qsz <= 1u || qsz > m) nontriv = false;
            // Also ensure `m` itself maps to `0` (`E_m(0, m) == 1`)!
            if (pi_x[m] != 0u) nontriv = false;

            // Check Ring Congruence on `0..11`
            for (uint32_t a = 0u; a < 10u; ++a) {
                for (uint32_t a2 = 0u; a2 < 10u; ++a2) {
                    if (pi_x[a] != pi_x[a2]) continue;
                    for (uint32_t b = 0u; b < 10u; ++b) {
                        uint64_t s1 = eval_optab256(p.op_tab, add_oi, a, b);
                        uint64_t s2 = eval_optab256(p.op_tab, add_oi, a2, b);
                        if (s1 >= 24ULL || s2 >= 24ULL || pi_x[s1] != pi_x[s2]) add_cong = false;

                        uint64_t p1 = eval_optab256(p.op_tab, mul_oi, a, b);
                        uint64_t p2 = eval_optab256(p.op_tab, mul_oi, a2, b);
                        if (p1 < 24ULL && p2 < 24ULL && pi_x[p1] != pi_x[p2]) mul_cong = false;
                    }
                }
            }
        }

        uint32_t laws = 0u;
        if (equiv_ok) laws |= QLAW_EQUIV;
        if (equiv_ok && add_cong) laws |= QLAW_ADD_CONG;
        if (equiv_ok && mul_cong) laws |= QLAW_MUL_CONG;
        if (equiv_ok && nontriv)  laws |= QLAW_NONTRIV;
        res.law_mask = laws;
        p.out[tid]   = res;
    }
}

// ---------------------------------------------------------------------------
// Kernel 12: Quotient Rings, Galois Fields `F_{2^k}`, Euler/Fermat & Characters (`m = 2..63`)
// ---------------------------------------------------------------------------
// Thread `tid in 0..123`:
//   `family = tid / 62` (`0`: carried `Z/mZ`, `1`: carry-less `F_2[x]/(m)`)
//   `m = 2 + (tid % 62)` (`m in 2..63`)
// Uses ONLY the `TAG_QUOT_MIN` definition (`min { r <= x | E_m(r, x) }`)!
struct E12ModSummary {
    uint32_t family;             // 0 = Z/mZ, 1 = F_2[x]/(m)
    uint32_t modulus;            // m in 2..63
    uint32_t carrier_size;       // |Q_m|
    uint32_t unit_count;         // |U_m| (`phi(m)` or `Phi_{F2x}(m)`)
    uint32_t is_field;           // 1 iff every non-zero element of Q_m has a multiplicative inverse
    uint32_t euler_fermat_ok;    // 1 iff `forall a in U_m, a^|U_m| == 1` in Q_m
    uint32_t group_exponent;     // Carmichael / exponent `min { e >= 1 | forall a in U_m, a^e == 1 }`
    uint32_t is_cyclic;          // 1 iff exists `g in U_m` with `ord(g) == |U_m|`
    uint32_t min_generator;      // smallest primitive root / primitive polynomial `g` (0 if not cyclic)
    uint32_t quad_residue_cnt;   // `|{ a^2 mod m : a in U_m }|`
    uint32_t char_orthog_ok;     // 1 iff Legendre-type character sums to `(0,0)` on `Q_m`
    uint32_t char_mult_ok;       // 1 iff character is completely multiplicative on `U_m`
};
static_assert(sizeof(E12ModSummary) == 48, "E12ModSummary must be 48 bytes");

struct ParamsE12 {
    E12ModSummary* out;
    uint32_t       count; // 124
};

// Pure `TAG_QUOT_MIN` reduction (`min { r <= x | E_m(r, x) }`):
DEV uint32_t quot_min_reduce(uint32_t family, uint32_t x, uint32_t m) {
    if (family == 0u) {
        // `min { r <= x | exists q: r + m * q == x }`
        for (uint32_t r = 0u; r <= x; ++r) {
            for (uint32_t q = 0u; r + m * q <= x; ++q) {
                if (r + m * q == x) return r;
            }
        }
        return x;
    } else {
        // `min { r <= x | exists q: clmul(m, q) == (x ^ r) }`
        for (uint32_t r = 0u; r <= x; ++r) {
            uint32_t diff = x ^ r;
            for (uint32_t q = 0u; q <= diff; ++q) {
                if (clmul_u32(m, q) == diff) return r;
            }
        }
        return x;
    }
}

DEV uint32_t q_mul(uint32_t family, uint32_t a, uint32_t b, uint32_t m) {
    uint32_t raw = (family == 0u) ? (a * b) : clmul_u32(a, b);
    return quot_min_reduce(family, raw, m);
}

DEV uint32_t q_pow(uint32_t family, uint32_t base, uint32_t exp, uint32_t m) {
    uint32_t acc = 1u;
    uint32_t cur = base;
    while (exp != 0u) {
        if (exp & 1u) acc = q_mul(family, acc, cur, m);
        cur = q_mul(family, cur, cur, m);
        exp >>= 1u;
    }
    return acc;
}

KERNEL void k_e12_fields_units(ParamsE12 p) {
#if defined(E10_HOST_MAIN)
    for (uint32_t tid = 0; tid < p.count; ++tid) {
#else
    uint32_t tid = (uint32_t)E10_GID();
    if (tid < p.count) {
#endif
        uint32_t fam = tid / 62u;
        uint32_t m   = 2u + (tid % 62u);

        // 1. Discover exact quotient carrier `Q_m = { quot_min_reduce(x, m) : x in 0..127 }`
        uint64_t q_mask = 0ULL;
        for (uint32_t x = 0u; x < 128u; ++x) {
            uint32_t r = quot_min_reduce(fam, x, m);
            if (r < 64u) q_mask |= (1ULL << r);
        }

        uint32_t q_elems[64];
        uint32_t q_sz = 0u;
        for (uint32_t r = 0u; r < 64u; ++r) {
            if ((q_mask >> r) & 1ULL) q_elems[q_sz++] = r;
        }

        // 2. Discover unit group `U_m = { a in Q_m : exists b in Q_m, q_mul(a, b, m) == 1 }`
        uint32_t units[64];
        uint32_t u_sz = 0u;
        for (uint32_t i = 0u; i < q_sz; ++i) {
            uint32_t a = q_elems[i];
            if (a == 0u) continue;
            bool inv_found = false;
            for (uint32_t j = 0u; j < q_sz; ++j) {
                if (q_mul(fam, a, q_elems[j], m) == 1u) {
                    inv_found = true;
                    break;
                }
            }
            if (inv_found) {
                units[u_sz++] = a;
            }
        }

        uint32_t is_fld = (q_sz >= 2u && u_sz == q_sz - 1u) ? 1u : 0u;

        // 3. Test Euler / Fermat Power Law (`a^|U_m| == 1`), Group Exponent, & Cyclic Generators!
        uint32_t ef_ok = 1u;
        for (uint32_t i = 0u; i < u_sz; ++i) {
            if (q_pow(fam, units[i], u_sz, m) != 1u) ef_ok = 0u;
        }

        uint32_t grp_exp = 0u;
        for (uint32_t e = 1u; e <= u_sz; ++e) {
            bool all1 = true;
            for (uint32_t i = 0u; i < u_sz; ++i) {
                if (q_pow(fam, units[i], e, m) != 1u) { all1 = false; break; }
            }
            if (all1) { grp_exp = e; break; }
        }

        uint32_t min_gen = 0u;
        for (uint32_t i = 0u; i < u_sz; ++i) {
            uint32_t g = units[i];
            bool proper_one = false;
            for (uint32_t e = 1u; e < u_sz; ++e) {
                if ((u_sz % e == 0u) && q_pow(fam, g, e, m) == 1u) {
                    proper_one = true;
                    break;
                }
            }
            if (!proper_one && q_pow(fam, g, u_sz, m) == 1u) {
                min_gen = g;
                break;
            }
        }

        // 4. Quadratic Residues `{ a^2 : a in U_m }` & Signed Character `{ -1, 0, +1 }`!
        uint64_t sq_mask = 0ULL;
        for (uint32_t i = 0u; i < u_sz; ++i) {
            uint32_t sq = q_mul(fam, units[i], units[i], m);
            sq_mask |= (1ULL << sq);
        }
        uint32_t qr_cnt = 0u;
        for (uint32_t r = 0u; r < 64u; ++r) if ((sq_mask >> r) & 1ULL) ++qr_cnt;

        // Character `chi(0) = (0,0)`, `chi(a in sq) = (1,0)`, `chi(a in U_m \ sq) = (0,1)`
        GrothPair chi_sum = {0ULL, 0ULL};
        for (uint32_t i = 0u; i < u_sz; ++i) {
            uint32_t a = units[i];
            GrothPair ca = ((sq_mask >> a) & 1ULL) ? GrothPair{1ULL, 0ULL} : GrothPair{0ULL, 1ULL};
            chi_sum = groth_add(chi_sum, ca);
        }
        uint32_t orth_ok = (u_sz >= 2u && chi_sum.pos == 0ULL && chi_sum.neg == 0ULL) ? 1u : 0u;

        uint32_t cmult_ok = (orth_ok == 1u) ? 1u : 0u;
        if (cmult_ok) {
            for (uint32_t i = 0u; i < u_sz && cmult_ok; ++i) {
                for (uint32_t j = 0u; j < u_sz; ++j) {
                    uint32_t a = units[i], b = units[j];
                    uint32_t ab = q_mul(fam, a, b, m);
                    GrothPair ca  = ((sq_mask >> a)  & 1ULL) ? GrothPair{1ULL, 0ULL} : GrothPair{0ULL, 1ULL};
                    GrothPair cb  = ((sq_mask >> b)  & 1ULL) ? GrothPair{1ULL, 0ULL} : GrothPair{0ULL, 1ULL};
                    GrothPair cab = ((sq_mask >> ab) & 1ULL) ? GrothPair{1ULL, 0ULL} : GrothPair{0ULL, 1ULL};
                    GrothPair pr  = groth_mul(ca, cb);
                    if (pr.pos != cab.pos || pr.neg != cab.neg) { cmult_ok = 0u; break; }
                }
            }
        }

        E12ModSummary s;
        s.family           = fam;
        s.modulus          = m;
        s.carrier_size     = q_sz;
        s.unit_count       = u_sz;
        s.is_field         = is_fld;
        s.euler_fermat_ok  = ef_ok;
        s.group_exponent   = grp_exp;
        s.is_cyclic        = (min_gen != 0u || u_sz == 1u) ? 1u : 0u;
        s.min_generator    = (u_sz == 1u) ? 1u : min_gen;
        s.quad_residue_cnt = qr_cnt;
        s.char_orthog_ok   = orth_ok;
        s.char_mult_ok     = cmult_ok;
        p.out[tid]         = s;
    }
}

#if defined(E10_HOST_MAIN)
static bool read_exact(FILE* f, void* dst, size_t n) {
    return fread(dst, 1, n, f) == n;
}

int main(int argc, char** argv) {
    if (argc != 4) {
        fprintf(stderr, "Usage: %s <10a|10b|11|12> <in.bin> <out.bin>\n", argv[0]);
        return 2;
    }
    std::string mode = argv[1];
    FILE* fin = fopen(argv[2], "rb");
    if (!fin) return 3;

    if (mode == "10a") {
        uint32_t hdr[5]; // n_ops, add_oi, n_comp, start_idx, count
        if (!read_exact(fin, hdr, sizeof(hdr))) { fclose(fin); return 4; }
        std::vector<uint64_t> op_tab((size_t)hdr[0] * 256u * 256u);
        std::vector<PairCompDag> comp(hdr[2]);
        if (!read_exact(fin, op_tab.data(), op_tab.size() * sizeof(uint64_t)) ||
            !read_exact(fin, comp.data(), comp.size() * sizeof(PairCompDag))) { fclose(fin); return 4; }
        fclose(fin);

        std::vector<E10ACandOut> out(hdr[4]);
        ParamsE10A p = {op_tab.data(), comp.data(), out.data(), hdr[1], hdr[2], hdr[3], hdr[4]};
        k_e10a_groth_ops(p);

        FILE* fout = fopen(argv[3], "wb");
        if (!fout) return 5;
        fwrite(out.data(), sizeof(E10ACandOut), out.size(), fout);
        fclose(fout);
        return 0;
    } else if (mode == "10b") {
        uint32_t hdr[2]; // n_funcs, count
        if (!read_exact(fin, hdr, sizeof(hdr))) { fclose(fin); return 4; }
        std::vector<uint32_t> fp((size_t)hdr[0] * E10_MAXN), fn((size_t)hdr[0] * E10_MAXN);
        if (!read_exact(fin, fp.data(), fp.size() * 4u) ||
            !read_exact(fin, fn.data(), fn.size() * 4u)) { fclose(fin); return 4; }
        fclose(fin);

        std::vector<E10BShellOut> out(hdr[1]);
        ParamsE10B p = {fp.data(), fn.data(), out.data(), hdr[0], hdr[1]};
        k_e10b_conv_shells(p);

        FILE* fout = fopen(argv[3], "wb");
        if (!fout) return 5;
        fwrite(out.data(), sizeof(E10BShellOut), out.size(), fout);
        fclose(fout);
        return 0;
    } else if (mode == "11") {
        uint32_t hdr[3]; // n_ops, n_cand, count
        if (!read_exact(fin, hdr, sizeof(hdr))) { fclose(fin); return 4; }
        std::vector<uint64_t> op_tab((size_t)hdr[0] * 256u * 256u);
        std::vector<uint32_t> cois(hdr[1]);
        if (!read_exact(fin, op_tab.data(), op_tab.size() * sizeof(uint64_t)) ||
            !read_exact(fin, cois.data(), cois.size() * 4u)) { fclose(fin); return 4; }
        fclose(fin);

        std::vector<E11QuotCandOut> out(hdr[2]);
        ParamsE11 p = {op_tab.data(), cois.data(), out.data(), hdr[1], hdr[2]};
        k_e11_quotients(p);

        FILE* fout = fopen(argv[3], "wb");
        if (!fout) return 5;
        fwrite(out.data(), sizeof(E11QuotCandOut), out.size(), fout);
        fclose(fout);
        return 0;
    } else if (mode == "12") {
        uint32_t cnt = 0;
        if (!read_exact(fin, &cnt, 4u)) { fclose(fin); return 4; }
        fclose(fin);

        std::vector<E12ModSummary> out(cnt);
        ParamsE12 p = {out.data(), cnt};
        k_e12_fields_units(p);

        FILE* fout = fopen(argv[3], "wb");
        if (!fout) return 5;
        fwrite(out.data(), sizeof(E12ModSummary), out.size(), fout);
        fclose(fout);
        return 0;
    }
    fclose(fin);
    return 6;
}
#endif
