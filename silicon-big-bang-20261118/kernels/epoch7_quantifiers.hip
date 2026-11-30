// Pure-Silicon Mathematical "Big Bang" — Epochs 7..9 Quantifier & Number-Theory Kernel Suite
// (`epoch7_quantifiers.hip`).
//
// Builds strictly on top of the Epoch 0..6 unified `Node16` arena using ONLY the 4
// pure bounded first-order / counting quantifier constructors:
//   - TAG_BOUND_EX  (exists w <= B, P)
//   - TAG_BOUND_ALL (forall w <= B, P)
//   - TAG_BOUND_MAX (max { w <= B | P })
//   - TAG_BOUND_CNT (sum_{1 <= w <= B} P)
// combined via Stage-A `MUX` 3-bit truth tables (0..255).
//
// Zero human number-theoretic operations (divides, prime, coprime, gcd, mod, totient,
// divisor count) are hardcoded anywhere in this file.
// Zero floating-point types or instructions exist in this file.
// Finite and fixed-width results say nothing about the zeros.
//
// Device build (AMD Radeon RX 7900 XTX / gfx1100):
//   "C:\Program Files\AMD\ROCm\6.4\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror kernels/epoch7_quantifiers.hip -o E:\silicon-big-bang-20261118\bin\epoch7_quantifiers.hsaco
// Host CPU exact replay build:
//   "C:\Strawberry\c\bin\g++.exe" -O3 -std=c++17 -pthread -Wall -Wextra -Werror -DE7_HOST_MAIN -static -x c++ kernels/epoch7_quantifiers.hip -o E:\silicon-big-bang-20261118\bin\epoch7_cpu.exe

#if defined(E7_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define E7_GID() (0ULL)
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#define E7_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

static constexpr uint64_t E7_OVF = 0xFFFFFFFFFFFFFFFFULL;

// Intrinsic relational & arithmetic symmetry flags
static constexpr uint32_t RLAW_REFL    = 1u << 0; // R(x, x) == 1 for x >= 1
static constexpr uint32_t RLAW_IRREFL  = 1u << 1; // R(x, x) == 0 for all x
static constexpr uint32_t RLAW_SYMM    = 1u << 2; // R(x, y) == R(y, x)
static constexpr uint32_t RLAW_ANTISYM = 1u << 3; // x,y>=1: R(x,y)&R(y,x) => x==y
static constexpr uint32_t RLAW_TRANS   = 1u << 4; // x,y,z>=1: R(x,y)&R(y,z) => R(x,z)
static constexpr uint32_t RLAW_TOTAL   = 1u << 5; // x,y>=1: R(x,y)|R(y,x) == 1
static constexpr uint32_t ALAW_COMM    = 1u << 6; // f(x, y) == f(y, x)
static constexpr uint32_t ALAW_ASSOC   = 1u << 7; // f(f(x, y), z) == f(x, f(y, z))
static constexpr uint32_t ALAW_IDEMP    = 1u << 8;  // f(x, x) == x
static constexpr uint32_t ALAW_MULT     = 1u << 9;  // Coprime(a,b) => f(a*b) == f(a)*f(b) (unary in x!)
static constexpr uint32_t RLAW_UNIQ_WIT = 1u << 10; // Unique existential witness (exists! w) on x,y >= 1

struct E7Dag {
    uint8_t  mode;   // 0: leaf_a; 1: op1(a,b); 2: op1(op2(a,b),c); 3: op1(a,op2(b,c))
    uint8_t  op1;    // Index into pre-evaluated E6 op table (0..n_ops-1)
    uint8_t  op2;
    uint8_t  leaf_a; // 0=0, 1=1, 2=x, 3=y, 4=w
    uint8_t  leaf_b;
    uint8_t  leaf_c;
    uint16_t cost;
};
static_assert(sizeof(E7Dag) == 8, "E7Dag must be 8 bytes");

struct E7CandOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t cand_idx;
    uint32_t law_mask;
    uint8_t  dep_mask;  // bit0: x, bit1: y
    uint8_t  non_const; // 1 if neither identically 0 nor identically 1 on probes
    uint16_t cost;
    uint32_t true_cnt;  // count of 1s (for predicates) or sum hash
};
static_assert(sizeof(E7CandOut) == 32, "E7CandOut must be 32 bytes");

DEV uint64_t mix64_e7(uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

// Fast exact lookup of Epoch-6 binary operator `op_idx` on `[0..255] x [0..255]`
// (`op_table` has shape `[n_ops][256][256]` of `uint64_t`, so `127 * 127 = 16129` is exact!)
DEV uint64_t eval_e6_table(const uint64_t* op_tab, uint32_t op_idx, uint64_t a, uint64_t b) {
    if (a >= 256ULL || b >= 256ULL) return E7_OVF;
    return op_tab[((uint64_t)op_idx << 16) | (a << 8) | b];
}

DEV uint64_t eval_e7_leaf(uint8_t lf, uint64_t x, uint64_t y, uint64_t w) {
    switch (lf) {
        case 0u: return 0ULL;
        case 1u: return 1ULL;
        case 2u: return x;
        case 3u: return y;
        default: return w;
    }
}

DEV uint64_t eval_e7_dag(const E7Dag& d, uint64_t x, uint64_t y, uint64_t w, const uint64_t* op_tab) {
    uint64_t a = eval_e7_leaf(d.leaf_a, x, y, w);
    if (d.mode == 0u) return a;
    uint64_t b = eval_e7_leaf(d.leaf_b, x, y, w);
    if (d.mode == 1u) return eval_e6_table(op_tab, d.op1, a, b);
    uint64_t c = eval_e7_leaf(d.leaf_c, x, y, w);
    if (d.mode == 2u) {
        uint64_t m = eval_e6_table(op_tab, d.op2, a, b);
        return eval_e6_table(op_tab, d.op1, m, c);
    }
    uint64_t m = eval_e6_table(op_tab, d.op2, b, c);
    return eval_e6_table(op_tab, d.op1, a, m);
}

// ---------------------------------------------------------------------------
// Kernel 7a: Existential Witness Relations `exists w <= B(x,y), Guard & (L == R)`
// ---------------------------------------------------------------------------
// Candidate space: `cfg in 0..7` (bound_mode in {y, x} x guard in {w>=0, w>=1, w>=2, 1<=w<x})
//                  x `lhs_idx in 0..n_lhs-1` x `rhs_idx in 0..n_rhs-1`
struct ParamsE7A {
    const uint32_t* qx;      // 128 probe x in [0..96]
    const uint32_t* qy;      // 128 probe y in [0..96]
    const uint64_t* op_tab;  // [n_ops * 256 * 256]
    const E7Dag*    lhs_dags;
    const E7Dag*    rhs_dags;
    E7CandOut*      out;
    uint32_t        n_lhs;
    uint32_t        n_rhs;
    uint32_t        start_idx;
    uint32_t        count;
};

DEV uint32_t eval_cand_7a(
    uint32_t cfg,
    const E7Dag& dl,
    const E7Dag& dr,
    uint32_t x,
    uint32_t y,
    const uint64_t* op_tab
) {
    uint32_t bmode = cfg & 1u;        // 0: bound = y; 1: bound = x
    uint32_t gmode = (cfg >> 1) & 3u; // 0: w>=0; 1: w>=1; 2: w>=2; 3: 1<=w && w<x
    uint32_t bnd   = (bmode == 0u) ? y : x;
    uint32_t w_min = (gmode == 0u) ? 0u : (gmode == 2u ? 2u : 1u);
    uint32_t w_max = (gmode == 3u) ? ((x > 0u) ? (x - 1u) : 0u) : bnd;
    if (gmode == 3u && x <= 1u) return 0u;
    if (w_max > bnd) w_max = bnd;

    for (uint32_t w = w_min; w <= w_max; ++w) {
        uint64_t vl = eval_e7_dag(dl, (uint64_t)x, (uint64_t)y, (uint64_t)w, op_tab);
        uint64_t vr = eval_e7_dag(dr, (uint64_t)x, (uint64_t)y, (uint64_t)w, op_tab);
        if (vl != E7_OVF && vl == vr) {
            return 1u;
        }
    }
    return 0u;
}

DEV uint32_t count_wit_7a_cap2(
    uint32_t cfg,
    const E7Dag& dl,
    const E7Dag& dr,
    uint32_t x,
    uint32_t y,
    const uint64_t* op_tab
) {
    uint32_t bmode = cfg & 1u;
    uint32_t gmode = (cfg >> 1) & 3u;
    uint32_t bnd   = (bmode == 0u) ? y : x;
    uint32_t w_min = (gmode == 0u) ? 0u : (gmode == 2u ? 2u : 1u);
    uint32_t w_max = (gmode == 3u) ? ((x > 0u) ? (x - 1u) : 0u) : bnd;
    if (gmode == 3u && x <= 1u) return 0u;
    if (w_max > bnd) w_max = bnd;

    uint32_t hits = 0u;
    for (uint32_t w = w_min; w <= w_max; ++w) {
        uint64_t vl = eval_e7_dag(dl, (uint64_t)x, (uint64_t)y, (uint64_t)w, op_tab);
        uint64_t vr = eval_e7_dag(dr, (uint64_t)x, (uint64_t)y, (uint64_t)w, op_tab);
        if (vl != E7_OVF && vl == vr) {
            ++hits;
            if (hits >= 2u) return 2u;
        }
    }
    return hits;
}

KERNEL void k_e7a_existential(ParamsE7A p) {
#if defined(E7_HOST_MAIN)
    for (uint32_t tid = 0; tid < p.count; ++tid) {
#else
    uint32_t tid = (uint32_t)E7_GID();
    if (tid < p.count) {
#endif
        uint64_t gid = (uint64_t)p.start_idx + (uint64_t)tid;
        uint64_t nr  = (uint64_t)p.n_rhs;
        uint64_t nl  = (uint64_t)p.n_lhs;
        uint32_t ir  = (uint32_t)(gid % nr);
        uint64_t t   = gid / nr;
        uint32_t il  = (uint32_t)(t % nl);
        uint32_t cfg = (uint32_t)(t / nl);

        E7Dag dl = p.lhs_dags[il];
        E7Dag dr = p.rhs_dags[ir];

        uint64_t sig_lo = 0ULL;
        uint64_t sig_hi = 0ULL;
        uint32_t ones   = 0u;

        for (uint32_t i = 0; i < 128u; ++i) {
            uint32_t bit = eval_cand_7a(cfg, dl, dr, p.qx[i], p.qy[i], p.op_tab);
            ones += bit;
            if (bit) {
                if (i < 64u) sig_lo |= (1ULL << i);
                else         sig_hi |= (1ULL << (i - 64u));
            }
        }

        uint8_t non_const = (ones > 0u && ones < 128u) ? 1u : 0u;
        uint8_t dep = 0u;
        uint32_t laws = 0u;

        if (non_const) {
            for (uint32_t i = 48u; i < 96u; ++i) {
                uint32_t a = p.qx[i], b = p.qy[i], c = p.qx[48u + ((i + 7u) & 31u)];
                if (eval_cand_7a(cfg, dl, dr, a, c, p.op_tab) != eval_cand_7a(cfg, dl, dr, b, c, p.op_tab)) dep |= 1u;
                if (eval_cand_7a(cfg, dl, dr, c, a, p.op_tab) != eval_cand_7a(cfg, dl, dr, c, b, p.op_tab)) dep |= 2u;
            }

            if (dep == 3u) {
                // Evaluate 16x16 small grid [1..16] for fast exact relational law screening!
                uint16_t mat[17];
                for (uint32_t a = 1u; a <= 16u; ++a) {
                    uint16_t row_m = 0u;
                    for (uint32_t b = 1u; b <= 16u; ++b) {
                        if (eval_cand_7a(cfg, dl, dr, a, b, p.op_tab)) {
                            row_m |= (uint16_t)(1u << (b - 1u));
                        }
                    }
                    mat[a] = row_m;
                }
                bool refl = true, irrefl = true, symm = true, antisym = true, trans = true, total = true;
                if (eval_cand_7a(cfg, dl, dr, 0u, 0u, p.op_tab)) irrefl = false;
                for (uint32_t a = 1u; a <= 16u; ++a) {
                    uint32_t aa = (mat[a] >> (a - 1u)) & 1u;
                    if (!aa) refl = false;
                    if (aa)  irrefl = false;
                    for (uint32_t b = 1u; b <= 16u; ++b) {
                        uint32_t ab = (mat[a] >> (b - 1u)) & 1u;
                        uint32_t ba = (mat[b] >> (a - 1u)) & 1u;
                        if (ab != ba) symm = false;
                        if ((ab & ba) && (a != b)) antisym = false;
                        if ((ab | ba) == 0u) total = false;
                        if (ab) {
                            // If R(a, b), then every c with R(b, c) must satisfy R(a, c): (mat[b] & ~mat[a]) == 0!
                            if ((mat[b] & (uint16_t)(~mat[a])) != 0u) trans = false;
                        }
                    }
                }
                if (refl)    laws |= RLAW_REFL;
                if (irrefl)  laws |= RLAW_IRREFL;
                if (symm)    laws |= RLAW_SYMM;
                if (antisym) laws |= RLAW_ANTISYM;
                if (trans)   laws |= RLAW_TRANS;
                if (total)   laws |= RLAW_TOTAL;
            }

            bool uses_w = (dl.leaf_a == 4u) || (dl.mode >= 1u && dl.leaf_b == 4u) || (dl.mode >= 2u && dl.leaf_c == 4u) ||
                          (dr.leaf_a == 4u) || (dr.mode >= 1u && dr.leaf_b == 4u) || (dr.mode >= 2u && dr.leaf_c == 4u);
            if (uses_w) {
                bool uniq_ok = true;
                bool any_hit = false;
                if (dep == 3u) {
                    for (uint32_t a = 1u; a <= 12u && uniq_ok; ++a) {
                        for (uint32_t b = 1u; b <= 12u; ++b) {
                            uint32_t hc = count_wit_7a_cap2(cfg, dl, dr, a, b, p.op_tab);
                            if (hc >= 2u) { uniq_ok = false; break; }
                            if (hc == 1u) any_hit = true;
                        }
                    }
                } else if (dep == 1u) {
                    for (uint32_t a = 1u; a <= 16u; ++a) {
                        uint32_t hc = count_wit_7a_cap2(cfg, dl, dr, a, a, p.op_tab);
                        if (hc >= 2u) { uniq_ok = false; break; }
                        if (hc == 1u) any_hit = true;
                    }
                }
                if (uniq_ok && any_hit) laws |= RLAW_UNIQ_WIT;
            }
        }

        E7CandOut r;
        r.sig_lo    = sig_lo;
        r.sig_hi    = sig_hi;
        r.cand_idx  = (uint32_t)gid;
        r.law_mask  = laws;
        r.dep_mask  = dep;
        r.non_const = non_const;
        r.cost      = (uint16_t)(2u + dl.cost + dr.cost + (cfg != 0u ? 1u : 0u));
        r.true_cnt  = ones;
        p.out[tid]  = r;
    }
}

// ---------------------------------------------------------------------------
// Kernel 7b: Universal Quantifier Wave `Guard(x,y) & forall d <= B, TT8(Ra, Rb, Rc)`
// ---------------------------------------------------------------------------
// Uses precomputed exact [n_rels][128][128] uint8 relation table `rel_tab`!
// Candidate space:
//   guard_id in 0..3 (0: True, 1: x > 1, 2: x >= 1, 3: x > 1 && y > 1)
//   mode     in 0..1 (0: unary-x `Ra(d,x), Rb(d,x), Rc(d,d)`; 1: binary `Ra(d,x), Rb(d,y), Rc(d,d)`)
//   tt8      in 0..255 (ALL 256 Stage-A 3-bit MUX gates!)
//   ia, ib, ic in 0..n_rels-1
struct ParamsE7B {
    const uint32_t* qx;
    const uint32_t* qy;
    const uint8_t*  rel_tab;    // [n_rels * 128 * 128]
    const uint16_t* gate3_cost; // [256]
    const uint16_t* rel_cost;   // [n_rels]
    E7CandOut*      out;
    uint32_t        n_rels;
    uint32_t        start_idx;
    uint32_t        count;
    uint32_t        pad;
};

DEV uint32_t eval_rel_mat(const uint8_t* rel_tab, uint32_t r_idx, uint32_t a, uint32_t b) {
    return (uint32_t)rel_tab[(r_idx << 14) | (a << 7) | b];
}

DEV uint32_t eval_cand_7b(
    uint32_t guard_id,
    uint32_t mode,
    uint32_t tt8,
    uint32_t ia,
    uint32_t ib,
    uint32_t ic,
    uint32_t x,
    uint32_t y,
    const uint8_t* rel_tab
) {
    if (guard_id == 1u && x <= 1u) return 0u;
    if (guard_id == 2u && x == 0u) return 0u;
    if (guard_id == 3u && (x <= 1u || y <= 1u)) return 0u;

    uint32_t bnd = (mode == 0u) ? x : ((x > y) ? x : y);
    for (uint32_t d = 0u; d <= bnd; ++d) {
        uint32_t ba = eval_rel_mat(rel_tab, ia, d, x);
        uint32_t bb = (mode == 0u) ? eval_rel_mat(rel_tab, ib, d, x) : eval_rel_mat(rel_tab, ib, d, y);
        uint32_t bc = eval_rel_mat(rel_tab, ic, d, d);
        uint32_t idx = ba | (bb << 1) | (bc << 2);
        if (((tt8 >> idx) & 1u) == 0u) {
            return 0u;
        }
    }
    return 1u;
}

KERNEL void k_e7b_universal(ParamsE7B p) {
#if defined(E7_HOST_MAIN)
    for (uint32_t tid = 0; tid < p.count; ++tid) {
#else
    uint32_t tid = (uint32_t)E7_GID();
    if (tid < p.count) {
#endif
        uint64_t gid = (uint64_t)p.start_idx + (uint64_t)tid;
        uint64_t nr  = (uint64_t)p.n_rels;

        uint32_t ic  = (uint32_t)(gid % nr); uint64_t t = gid / nr;
        uint32_t ib  = (uint32_t)(t % nr);   t /= nr;
        uint32_t ia  = (uint32_t)(t % nr);   t /= nr;
        uint32_t tt8 = (uint32_t)(t & 0xFFULL); t >>= 8;
        uint32_t md  = (uint32_t)(t & 1ULL);    t >>= 1;
        uint32_t grd = (uint32_t)(t & 3ULL);

        uint64_t sig_lo = 0ULL;
        uint64_t sig_hi = 0ULL;
        uint32_t ones   = 0u;

        for (uint32_t i = 0; i < 128u; ++i) {
            uint32_t bit = eval_cand_7b(grd, md, tt8, ia, ib, ic, p.qx[i], p.qy[i], p.rel_tab);
            ones += bit;
            if (bit) {
                if (i < 64u) sig_lo |= (1ULL << i);
                else         sig_hi |= (1ULL << (i - 64u));
            }
        }

        uint8_t non_const = (ones > 0u && ones < 128u) ? 1u : 0u;
        uint8_t dep = (md == 0u) ? 1u : 0u;
        uint32_t laws = 0u;

        if (non_const && md == 1u) {
            for (uint32_t i = 48u; i < 96u; ++i) {
                uint32_t a = p.qx[i], b = p.qy[i], c = p.qx[48u + ((i + 5u) & 31u)];
                if (eval_cand_7b(grd, md, tt8, ia, ib, ic, a, c, p.rel_tab) !=
                    eval_cand_7b(grd, md, tt8, ia, ib, ic, b, c, p.rel_tab)) dep |= 1u;
                if (eval_cand_7b(grd, md, tt8, ia, ib, ic, c, a, p.rel_tab) !=
                    eval_cand_7b(grd, md, tt8, ia, ib, ic, c, b, p.rel_tab)) dep |= 2u;
            }
            if (dep == 3u) {
                bool symm = true, refl = true, irrefl = true;
                for (uint32_t a = 1u; a <= 16u; ++a) {
                    uint32_t aa = eval_cand_7b(grd, md, tt8, ia, ib, ic, a, a, p.rel_tab);
                    if (!aa) refl = false;
                    if (aa)  irrefl = false;
                    for (uint32_t b = a + 1u; b <= 16u; ++b) {
                        if (eval_cand_7b(grd, md, tt8, ia, ib, ic, a, b, p.rel_tab) !=
                            eval_cand_7b(grd, md, tt8, ia, ib, ic, b, a, p.rel_tab)) symm = false;
                    }
                }
                if (symm)   laws |= RLAW_SYMM;
                if (refl)   laws |= RLAW_REFL;
                if (irrefl) laws |= RLAW_IRREFL;
            }
        }

        E7CandOut r;
        r.sig_lo    = sig_lo;
        r.sig_hi    = sig_hi;
        r.cand_idx  = (uint32_t)gid;
        r.law_mask  = laws;
        r.dep_mask  = non_const ? dep : 0u;
        r.non_const = non_const;
        r.cost      = (uint16_t)(2u + p.gate3_cost[tt8] + p.rel_cost[ia] + p.rel_cost[ib] + p.rel_cost[ic] + (grd ? 1u : 0u));
        r.true_cnt  = ones;
        p.out[tid]  = r;
    }
}

// ---------------------------------------------------------------------------
// Kernel 8: Extremal (`ARGMAX`) & Counting (`COUNT`) Arithmetic Functions
// ---------------------------------------------------------------------------
// Candidate space:
//   qkind in 0..3:
//     0: ARGMAX_{0 <= d <= max(x,y)} TT8(Ra(d,x), Rb(d,y), Rc(d,d))   (binary: GCD, GCD_F2x, ...)
//     1: ARGMAX_{0 <= d <= x}        TT8(Ra(d,x), Rb(d,x), Rc(d,d))   (unary: ISQRT, GPF, ...)
//     2: COUNT_{1 <= d <= x}         TT8(Ra(d,x), Rb(d,x), Rc(d,d))   (unary: TAU, PHI, PI, PI_F2x, ...)
//     3: COUNT_{1 <= d <= max(x,y)}  TT8(Ra(d,x), Rb(d,y), Rc(d,d))   (binary: common divisor count!)
struct ParamsE8 {
    const uint32_t* qx;
    const uint32_t* qy;
    const uint8_t*  rel_tab;     // [n_rels * 128 * 128]
    const uint16_t* gate3_cost;  // [256]
    const uint16_t* rel_cost;    // [n_rels]
    const uint32_t* cop_a;       // 24 coprime pairs (a, b) with a*b < 128 (discovered in 7b!)
    const uint32_t* cop_b;
    E7CandOut*      out;
    uint32_t        n_rels;
    uint32_t        n_cop;
    uint32_t        start_idx;
    uint32_t        count;
};

DEV uint32_t eval_cand_8(
    uint32_t qkind,
    uint32_t tt8,
    uint32_t ia,
    uint32_t ib,
    uint32_t ic,
    uint32_t x,
    uint32_t y,
    const uint8_t* rel_tab
) {
    bool is_unary = (qkind == 1u || qkind == 2u);
    bool is_count = (qkind >= 2u);
    uint32_t bnd  = is_unary ? x : ((x > y) ? x : y);
    if (is_count && bnd == 0u) return 0u;

    uint32_t d_start = is_count ? 1u : 0u;
    uint32_t acc = 0u;
    for (uint32_t d = d_start; d <= bnd; ++d) {
        uint32_t ba = eval_rel_mat(rel_tab, ia, d, x);
        uint32_t bb = is_unary ? eval_rel_mat(rel_tab, ib, d, x) : eval_rel_mat(rel_tab, ib, d, y);
        uint32_t bc = eval_rel_mat(rel_tab, ic, d, d);
        uint32_t bit = (tt8 >> (ba | (bb << 1) | (bc << 2))) & 1u;
        if (bit) {
            acc = is_count ? (acc + 1u) : d;
        }
    }
    return acc;
}

KERNEL void k_e8_witness_ops(ParamsE8 p) {
#if defined(E7_HOST_MAIN)
    for (uint32_t tid = 0; tid < p.count; ++tid) {
#else
    uint32_t tid = (uint32_t)E7_GID();
    if (tid < p.count) {
#endif
        uint64_t gid = (uint64_t)p.start_idx + (uint64_t)tid;
        uint64_t nr  = (uint64_t)p.n_rels;

        uint32_t ic    = (uint32_t)(gid % nr); uint64_t t = gid / nr;
        uint32_t ib    = (uint32_t)(t % nr);   t /= nr;
        uint32_t ia    = (uint32_t)(t % nr);   t /= nr;
        uint32_t tt8   = (uint32_t)(t & 0xFFULL); t >>= 8;
        uint32_t qkind = (uint32_t)(t & 3ULL);

        uint64_t h_lo = 0x243f6a8885a308d3ULL;
        uint64_t h_hi = 0x13198a2e03707344ULL;
        uint32_t v0   = eval_cand_8(qkind, tt8, ia, ib, ic, p.qx[0], p.qy[0], p.rel_tab);
        bool     diff_any = false;
        uint32_t vsum = 0u;

        for (uint32_t i = 0; i < 128u; ++i) {
            uint32_t v = eval_cand_8(qkind, tt8, ia, ib, ic, p.qx[i], p.qy[i], p.rel_tab);
            if (v != v0) diff_any = true;
            vsum += v;
            h_lo = mix64_e7(h_lo ^ mix64_e7((uint64_t)v + (uint64_t)i * 0x9e3779b97f4a7c15ULL));
            h_hi = mix64_e7(h_hi + mix64_e7((uint64_t)v ^ ((uint64_t)(i + 1u) * 0x517cc1b727220a95ULL)));
        }

        uint8_t non_const = diff_any ? 1u : 0u;
        uint8_t dep = 0u;
        uint32_t laws = 0u;

        if (non_const) {
            if (qkind == 1u || qkind == 2u) {
                dep = 1u;
                // Check Coprime Multiplicativity: f(1) == 1 and Coprime(a,b) => f(a*b) == f(a)*f(b)!
                if (p.n_cop > 0u && eval_cand_8(qkind, tt8, ia, ib, ic, 1u, 0u, p.rel_tab) == 1u) {
                    bool mult_ok = true;
                    bool nontrivial_mult = false;
                    for (uint32_t k = 0; k < p.n_cop; ++k) {
                        uint32_t a = p.cop_a[k], b = p.cop_b[k];
                        uint32_t fa = eval_cand_8(qkind, tt8, ia, ib, ic, a, 0u, p.rel_tab);
                        uint32_t fb = eval_cand_8(qkind, tt8, ia, ib, ic, b, 0u, p.rel_tab);
                        uint32_t fab = eval_cand_8(qkind, tt8, ia, ib, ic, a * b, 0u, p.rel_tab);
                        if (fab != fa * fb) { mult_ok = false; break; }
                        if (fa > 1u && fb > 1u) nontrivial_mult = true;
                    }
                    if (mult_ok && nontrivial_mult) laws |= ALAW_MULT;
                }
            } else {
                for (uint32_t i = 48u; i < 96u; ++i) {
                    uint32_t a = p.qx[i], b = p.qy[i], c = p.qx[48u + ((i + 5u) & 31u)];
                    if (eval_cand_8(qkind, tt8, ia, ib, ic, a, c, p.rel_tab) !=
                        eval_cand_8(qkind, tt8, ia, ib, ic, b, c, p.rel_tab)) dep |= 1u;
                    if (eval_cand_8(qkind, tt8, ia, ib, ic, c, a, p.rel_tab) !=
                        eval_cand_8(qkind, tt8, ia, ib, ic, c, b, p.rel_tab)) dep |= 2u;
                }
                if (dep == 3u) {
                    bool comm = true, idemp = true, assoc = true;
                    for (uint32_t a = 1u; a <= 15u; ++a) {
                        if (eval_cand_8(qkind, tt8, ia, ib, ic, a, a, p.rel_tab) != a) idemp = false;
                        for (uint32_t b = 1u; b <= 15u; ++b) {
                            uint32_t ab = eval_cand_8(qkind, tt8, ia, ib, ic, a, b, p.rel_tab);
                            uint32_t ba = eval_cand_8(qkind, tt8, ia, ib, ic, b, a, p.rel_tab);
                            if (ab != ba) comm = false;
                        }
                    }
                    for (uint32_t i = 0; i < 24u; ++i) {
                        uint32_t x = p.qx[i] & 31u, y = p.qy[i] & 31u, z = p.qx[(i + 3u) & 31u] & 31u;
                        uint32_t xy = eval_cand_8(qkind, tt8, ia, ib, ic, x, y, p.rel_tab);
                        uint32_t yz = eval_cand_8(qkind, tt8, ia, ib, ic, y, z, p.rel_tab);
                        if (xy >= 128u || yz >= 128u) { assoc = false; break; }
                        if (eval_cand_8(qkind, tt8, ia, ib, ic, xy, z, p.rel_tab) !=
                            eval_cand_8(qkind, tt8, ia, ib, ic, x, yz, p.rel_tab)) {
                            assoc = false; break;
                        }
                    }
                    if (comm)  laws |= ALAW_COMM;
                    if (idemp) laws |= ALAW_IDEMP;
                    if (assoc) laws |= ALAW_ASSOC;
                }
            }
        }

        E7CandOut r;
        r.sig_lo    = h_lo;
        r.sig_hi    = h_hi;
        r.cand_idx  = (uint32_t)gid;
        r.law_mask  = laws;
        r.dep_mask  = dep;
        r.non_const = non_const;
        r.cost      = (uint16_t)(3u + p.gate3_cost[tt8] + p.rel_cost[ia] + p.rel_cost[ib] + p.rel_cost[ic]);
        r.true_cnt  = vsum;
        p.out[tid]  = r;
    }
}

#if defined(E7_HOST_MAIN)
static bool read_exact(FILE* f, void* dst, size_t n) {
    return fread(dst, 1, n, f) == n;
}

int main(int argc, char** argv) {
    if (argc != 4) {
        fprintf(stderr, "Usage: %s <7a|7b|8> <in.bin> <out.bin>\n", argv[0]);
        return 2;
    }
    std::string mode = argv[1];
    FILE* fin = fopen(argv[2], "rb");
    if (!fin) return 3;

    if (mode == "7a") {
        uint32_t qx[128], qy[128], hdr[5]; // n_ops, n_lhs, n_rhs, start_idx, count
        if (!read_exact(fin, qx, sizeof(qx)) ||
            !read_exact(fin, qy, sizeof(qy)) ||
            !read_exact(fin, hdr, sizeof(hdr))) { fclose(fin); return 4; }
        std::vector<uint64_t> op_tab((size_t)hdr[0] * 256u * 256u);
        std::vector<E7Dag> lhs(hdr[1]), rhs(hdr[2]);
        if (!read_exact(fin, op_tab.data(), op_tab.size() * sizeof(uint64_t)) ||
            !read_exact(fin, lhs.data(), lhs.size() * sizeof(E7Dag)) ||
            !read_exact(fin, rhs.data(), rhs.size() * sizeof(E7Dag))) { fclose(fin); return 4; }
        fclose(fin);

        std::vector<E7CandOut> out(hdr[4]);
        ParamsE7A p = {qx, qy, op_tab.data(), lhs.data(), rhs.data(), out.data(), hdr[1], hdr[2], hdr[3], hdr[4]};
        k_e7a_existential(p);

        FILE* fout = fopen(argv[3], "wb");
        if (!fout) return 5;
        fwrite(out.data(), sizeof(E7CandOut), out.size(), fout);
        fclose(fout);
        return 0;
    } else if (mode == "7b") {
        uint32_t qx[128], qy[128], hdr[3]; // n_rels, start_idx, count
        uint16_t gcost[256];
        if (!read_exact(fin, qx, sizeof(qx)) ||
            !read_exact(fin, qy, sizeof(qy)) ||
            !read_exact(fin, gcost, sizeof(gcost)) ||
            !read_exact(fin, hdr, sizeof(hdr))) { fclose(fin); return 4; }
        std::vector<uint8_t> rtab((size_t)hdr[0] * 128u * 128u);
        std::vector<uint16_t> rcost(hdr[0]);
        if (!read_exact(fin, rtab.data(), rtab.size()) ||
            !read_exact(fin, rcost.data(), rcost.size() * sizeof(uint16_t))) { fclose(fin); return 4; }
        fclose(fin);

        std::vector<E7CandOut> out(hdr[2]);
        ParamsE7B p = {qx, qy, rtab.data(), gcost, rcost.data(), out.data(), hdr[0], hdr[1], hdr[2], 0u};
        k_e7b_universal(p);

        FILE* fout = fopen(argv[3], "wb");
        if (!fout) return 5;
        fwrite(out.data(), sizeof(E7CandOut), out.size(), fout);
        fclose(fout);
        return 0;
    } else if (mode == "8") {
        uint32_t qx[128], qy[128], hdr[4]; // n_rels, n_cop, start_idx, count
        uint16_t gcost[256];
        if (!read_exact(fin, qx, sizeof(qx)) ||
            !read_exact(fin, qy, sizeof(qy)) ||
            !read_exact(fin, gcost, sizeof(gcost)) ||
            !read_exact(fin, hdr, sizeof(hdr))) { fclose(fin); return 4; }
        std::vector<uint8_t> rtab((size_t)hdr[0] * 128u * 128u);
        std::vector<uint16_t> rcost(hdr[0]);
        std::vector<uint32_t> ca(std::max(1u, hdr[1])), cb(std::max(1u, hdr[1]));
        if (!read_exact(fin, rtab.data(), rtab.size()) ||
            !read_exact(fin, rcost.data(), rcost.size() * sizeof(uint16_t)) ||
            (hdr[1] > 0 && (!read_exact(fin, ca.data(), hdr[1] * 4u) || !read_exact(fin, cb.data(), hdr[1] * 4u)))) {
            fclose(fin); return 4;
        }
        fclose(fin);

        std::vector<E7CandOut> out(hdr[3]);
        ParamsE8 p = {qx, qy, rtab.data(), gcost, rcost.data(), ca.data(), cb.data(), out.data(), hdr[0], hdr[1], hdr[2], hdr[3]};
        k_e8_witness_ops(p);

        FILE* fout = fopen(argv[3], "wb");
        if (!fout) return 5;
        fwrite(out.data(), sizeof(E7CandOut), out.size(), fout);
        fclose(fout);
        return 0;
    }
    fclose(fin);
    return 6;
}
#endif
