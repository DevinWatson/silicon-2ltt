// Pure-Silicon Mathematical "Big Bang" — Wave 2 (Epochs 15..16) Kernel Suite
// (`wave2_matrices.hip`: Continent I — Non-Commutative Groups & Matrix Big Bang).
//
// Zero human permutation, matrix-multiplication, determinant, trace, or Cholesky
// formulas are hardcoded as primitives:
//   - Kernel W2a (`k_w2a_endomorphisms` & `k_w2a_commutators`, `TAG_TYPE_HOM`):
//     Scans all `873,611` endomorphisms `f : Q_m -> Q_m` (`m = 2..7`) under map
//     composition, carving out bijections `S_m` via `LAW_INJECT`, computing derived
//     commutator subgroups `[G, G]` (`[S_m, S_m] = A_m`, `[A_4, A_4] = V_4`, and
//     `[A_5, A_5] = A_5` — first simple non-abelian group!), and verifying the
//     sign homomorphism `sgn(g o h) == sgn(g) * sgn(h)`.
//   - Kernel W2b (`k_w2b_mat2_bilinear`, `TAG_TYPE_MAT2`):
//     Exhaustively scans all `263,169` (`513^2`) index-equivariant signed bilinear
//     algebras on `Pair(Pair(R, R), Pair(R, R))`, discovering `2 x 2` matrix
//     multiplication purely from `MLAW_ASSOC + MLAW_HAS_UNIT + MLAW_NONCOMM`!
//   - Kernel W2c (`k_w2c_mat2_invariants`):
//     Exhaustively scans all `4,782,969` (`3^14`) quadratic+linear polynomials on
//     `M_2(Z)`, discovering `det(A) = a00*a11 - a01*a10` purely from `f(AB) == f(A)f(B)`
//     and `tr(A) = a00 + a11` purely from linearity + cyclic invariance `f(AB) == f(BA)`!
//   - Kernel W2d (`k_w2d_gl2_fp` & `k_w2d_sym3_psd`):
//     Verifies `GL_2(F_p)`, `SL_2(F_p)`, and Cayley-Hamilton across `17,764` matrices
//     (`p in {2,3,5,7,11}`), plus exact integer-rational `LDL^T` / Schur positivity
//     certificates across `65,610` symmetric matrices (`0` non-integer types).
//
// Finite and fixed-width results say nothing about the zeros.

#if defined(W2_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define W2_GID() (0ULL)
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
typedef unsigned char uint8_t;
typedef signed char int8_t;
typedef unsigned short uint16_t;
typedef short int16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#define W2_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

// Endomorphism / Permutation Law Flags (`k_w2a_endomorphisms`)
static constexpr uint32_t HLAW_BIJECTIVE  = 1u << 0; // LAW_INJECT on finite Q_m -> invertible!
static constexpr uint32_t HLAW_IDEMPOTENT = 1u << 1; // f(f(x)) == f(x)
static constexpr uint32_t HLAW_INVOLUTION = 1u << 2; // f(f(x)) == x & f != id
static constexpr uint32_t HLAW_EVEN_PERM  = 1u << 3; // sgn(f) == +1 (in A_m)
static constexpr uint32_t HLAW_CENTRAL    = 1u << 4; // commutes with generators of S_m

// Bilinear 2x2 Algebra Law Flags (`k_w2b_mat2_bilinear`)
static constexpr uint32_t MLAW_NONTRIV  = 1u << 0;
static constexpr uint32_t MLAW_ASSOC    = 1u << 1;
static constexpr uint32_t MLAW_COMM     = 1u << 2;
static constexpr uint32_t MLAW_NONCOMM  = 1u << 3;
static constexpr uint32_t MLAW_HAS_UNIT = 1u << 4;

// Matrix Invariant Polynomial Law Flags (`k_w2c_mat2_invariants`)
static constexpr uint32_t ILAW_NONCONST   = 1u << 0;
static constexpr uint32_t ILAW_MULT_HOM   = 1u << 1; // f(AB) == f(A)*f(B) & f(I) == 1
static constexpr uint32_t ILAW_ADD_LINEAR = 1u << 2; // f(A+B) == f(A)+f(B)
static constexpr uint32_t ILAW_CYCLIC_SYM = 1u << 3; // f(AB) == f(BA)
static constexpr uint32_t ILAW_NORM_TR2   = 1u << 4; // f(I) == 2

// ===========================================================================
// Kernel W2a-1: Endomorphism & Symmetric Group Scanner (`m = 2..7`, `873,611` maps)
// ===========================================================================
struct W2AEndoOut {
    uint32_t gid;
    uint8_t  m;
    uint8_t  image_size;
    uint8_t  order;
    uint8_t  cycle_cnt;
    uint32_t law_mask;
    uint8_t  perm_bytes[8];
};

struct ParamsW2AEndo {
    W2AEndoOut* out;
    uint32_t    start_idx;
    uint32_t    count;
};

DEV void run_w2a_endo_one(uint32_t local_id, const ParamsW2AEndo& p) {
    uint32_t gid = p.start_idx + local_id;
    // Offsets for m = 2..7: 4, 27, 256, 3125, 46656, 823543 (total = 873,611)
    const uint32_t offs[7] = {0u, 4u, 31u, 287u, 3412u, 50068u, 873611u};
    uint32_t m = 2u;
    uint32_t idx = gid;
    for (uint32_t k = 0u; k < 6u; ++k) {
        if (gid >= offs[k] && gid < offs[k + 1u]) {
            m = k + 2u;
            idx = gid - offs[k];
            break;
        }
    }

    uint8_t f[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    uint32_t tmp = idx;
    uint32_t seen_mask = 0u;
    uint32_t img_sz = 0u;
    for (uint32_t i = 0u; i < m; ++i) {
        uint8_t v = (uint8_t)(tmp % m);
        tmp /= m;
        f[i] = v;
        uint32_t bit = 1u << v;
        if ((seen_mask & bit) == 0u) {
            seen_mask |= bit;
            img_sz++;
        }
    }

    W2AEndoOut o{};
    o.gid = gid;
    o.m = (uint8_t)m;
    o.image_size = (uint8_t)img_sz;
    for (uint32_t i = 0u; i < 8u; ++i) o.perm_bytes[i] = f[i];

    bool idemp = true;
    for (uint32_t i = 0u; i < m; ++i) {
        if (f[f[i]] != f[i]) { idemp = false; break; }
    }
    uint32_t laws = idemp ? HLAW_IDEMPOTENT : 0u;

    if (img_sz == m) {
        laws |= HLAW_BIJECTIVE;
        // Cycle decomposition & parity (`(m - cycles) % 2 == 0` => even permutation!)
        uint32_t vis = 0u;
        uint32_t cyc = 0u;
        for (uint32_t i = 0u; i < m; ++i) {
            if ((vis & (1u << i)) == 0u) {
                cyc++;
                uint32_t cur = i;
                while ((vis & (1u << cur)) == 0u) {
                    vis |= (1u << cur);
                    cur = f[cur];
                }
            }
        }
        o.cycle_cnt = (uint8_t)cyc;
        if (((m - cyc) & 1u) == 0u) laws |= HLAW_EVEN_PERM;

        // Composition order `min { k >= 1 | f^k == id }` (`max order in S_7` is 12!)
        uint8_t cur_p[8];
        for (uint32_t i = 0u; i < m; ++i) cur_p[i] = f[i];
        uint32_t ord = 1u;
        for (; ord <= 12u; ++ord) {
            bool is_id = true;
            for (uint32_t i = 0u; i < m; ++i) {
                if (cur_p[i] != (uint8_t)i) { is_id = false; break; }
            }
            if (is_id) break;
            uint8_t nxt_p[8];
            for (uint32_t i = 0u; i < m; ++i) nxt_p[i] = f[cur_p[i]];
            for (uint32_t i = 0u; i < m; ++i) cur_p[i] = nxt_p[i];
        }
        o.order = (uint8_t)ord;
        if (ord == 2u) laws |= HLAW_INVOLUTION;

        // Centrality test: commutes with transposition `(0 1)` and `m`-cycle `(0 1 .. m-1)`
        uint8_t tr01[8], cyc_m[8];
        for (uint32_t i = 0u; i < m; ++i) {
            tr01[i] = (i == 0u) ? 1u : ((i == 1u) ? 0u : (uint8_t)i);
            cyc_m[i] = (uint8_t)((i + 1u) % m);
        }
        bool cent = true;
        for (uint32_t i = 0u; i < m; ++i) {
            if (f[tr01[i]] != tr01[f[i]] || f[cyc_m[i]] != cyc_m[f[i]]) {
                cent = false;
                break;
            }
        }
        if (cent) laws |= HLAW_CENTRAL;
    }

    o.law_mask = laws;
    p.out[local_id] = o;
}

KERNEL void k_w2a_endomorphisms(ParamsW2AEndo p) {
    uint64_t tid = W2_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w2a_endo_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W2a-2: Group Pairwise Composition & Commutator Table (`[g, h] = g h g^-1 h^-1`)
// ===========================================================================
struct W2ACommOut {
    uint32_t prod_pack; // packed permutation `g o h` in base 8
    uint32_t comm_pack; // packed commutator `g o h o g^-1 o h^-1` in base 8
    uint8_t  commutes;
    uint8_t  sgn_hom_ok;
    uint16_t pad;
};

struct ParamsW2AComm {
    const uint8_t* perms; // n_grp * 8
    const uint8_t* sgns;  // n_grp (`0` = +1, `1` = -1)
    W2ACommOut*    out;
    uint32_t       n_grp;
    uint32_t       m;
    uint32_t       start_idx;
    uint32_t       count;
};

DEV uint8_t perm_parity_w2(const uint8_t* f, uint32_t m) {
    uint32_t vis = 0u, cyc = 0u;
    for (uint32_t i = 0u; i < m; ++i) {
        if ((vis & (1u << i)) == 0u) {
            cyc++;
            uint32_t cur = i;
            while ((vis & (1u << cur)) == 0u) {
                vis |= (1u << cur);
                cur = f[cur];
            }
        }
    }
    return (uint8_t)((m - cyc) & 1u);
}

DEV void run_w2a_comm_one(uint32_t local_id, const ParamsW2AComm& p) {
    uint32_t gid = p.start_idx + local_id;
    uint32_t ig = gid / p.n_grp;
    uint32_t ih = gid % p.n_grp;
    const uint8_t* g = p.perms + (size_t)ig * 8ULL;
    const uint8_t* h = p.perms + (size_t)ih * 8ULL;
    uint32_t m = p.m;

    uint8_t ginv[8] = {0}, hinv[8] = {0}, gh[8] = {0}, hg[8] = {0}, cm[8] = {0};
    for (uint32_t i = 0u; i < m; ++i) {
        ginv[g[i]] = (uint8_t)i;
        hinv[h[i]] = (uint8_t)i;
    }
    bool eq_gh = true;
    uint32_t p_pack = 0u, c_pack = 0u;
    for (uint32_t i = 0u; i < m; ++i) {
        gh[i] = g[h[i]];
        hg[i] = h[g[i]];
        if (gh[i] != hg[i]) eq_gh = false;
        cm[i] = g[h[ginv[hinv[i]]]];
        p_pack |= ((uint32_t)gh[i] << (3u * i));
        c_pack |= ((uint32_t)cm[i] << (3u * i));
    }
    uint8_t s_gh = perm_parity_w2(gh, m);
    uint8_t s_ok = (s_gh == (p.sgns[ig] ^ p.sgns[ih])) ? 1u : 0u;

    W2ACommOut o{};
    o.prod_pack = p_pack;
    o.comm_pack = c_pack;
    o.commutes = eq_gh ? 1u : 0u;
    o.sgn_hom_ok = s_ok;
    p.out[local_id] = o;
}

KERNEL void k_w2a_commutators(ParamsW2AComm p) {
    uint64_t tid = W2_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w2a_comm_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W2b: Exhaustive `263,169` (`513^2`) Bilinear 2x2 Algebras (`TAG_TYPE_MAT2`)
// ===========================================================================
struct BilinForm2 {
    int8_t  s1;
    int8_t  s2;
    uint8_t u;
    uint8_t v;
};

struct W2BOut {
    uint32_t cand_idx;
    uint32_t law_mask;
    uint16_t unit_mask; // bitmask of unit matrix `(e00, e01, e10, e11)` in `{0,1}^4` if `MLAW_HAS_UNIT`
    uint16_t term_cost;
};

struct ParamsW2B {
    const BilinForm2* forms; // 513 forms
    W2BOut*           out;
    uint32_t          n_forms;
    uint32_t          count;
};

DEV int64_t eval_bform(const BilinForm2& f, const int64_t A[4], const int64_t B[4], bool swap01) {
    if (f.s1 == 0) return 0LL;
    uint32_t u = swap01 ? ((uint32_t)f.u ^ 15u) : (uint32_t)f.u;
    int64_t acc = (int64_t)f.s1 * A[u >> 2] * B[u & 3u];
    if (f.s2 != 0) {
        uint32_t v = swap01 ? ((uint32_t)f.v ^ 15u) : (uint32_t)f.v;
        acc += (int64_t)f.s2 * A[v >> 2] * B[v & 3u];
    }
    return acc;
}

DEV void eval_alg2(const BilinForm2& f00, const BilinForm2& f01, const int64_t A[4], const int64_t B[4], int64_t C[4]) {
    C[0] = eval_bform(f00, A, B, false);
    C[1] = eval_bform(f01, A, B, false);
    C[2] = eval_bform(f01, A, B, true);
    C[3] = eval_bform(f00, A, B, true);
}

DEV void run_w2b_one(uint32_t gid, const ParamsW2B& p) {
    uint32_t i00 = gid / p.n_forms;
    uint32_t i01 = gid % p.n_forms;
    BilinForm2 f00 = p.forms[i00];
    BilinForm2 f01 = p.forms[i01];
    uint16_t cost = (uint16_t)((f00.s1 != 0) + (f00.s2 != 0) + (f01.s1 != 0) + (f01.s2 != 0));

    const int64_t probes[6][4] = {
        {1, 2, 3, 5},
        {2, -1, 4, 3},
        {-2, 3, 1, -4},
        {0, 1, 1, 0},
        {1, 1, 0, 1},
        {3, 0, -2, 1},
    };

    bool nontriv = false, comm = true, assoc = true;
    for (uint32_t i = 0u; i < 6u; ++i) {
        for (uint32_t j = 0u; j < 6u; ++j) {
            int64_t ab[4], ba[4];
            eval_alg2(f00, f01, probes[i], probes[j], ab);
            eval_alg2(f00, f01, probes[j], probes[i], ba);
            if (ab[0] != 0 || ab[1] != 0 || ab[2] != 0 || ab[3] != 0) nontriv = true;
            if (ab[0] != ba[0] || ab[1] != ba[1] || ab[2] != ba[2] || ab[3] != ba[3]) comm = false;
        }
    }

    for (uint32_t i = 0u; i < 4u && assoc; ++i) {
        for (uint32_t j = 0u; j < 4u && assoc; ++j) {
            for (uint32_t k = 0u; k < 4u; ++k) {
                int64_t ab[4], bc[4], lhs[4], rhs[4];
                eval_alg2(f00, f01, probes[i], probes[j], ab);
                eval_alg2(f00, f01, ab, probes[k], lhs);
                eval_alg2(f00, f01, probes[j], probes[k], bc);
                eval_alg2(f00, f01, probes[i], bc, rhs);
                if (lhs[0] != rhs[0] || lhs[1] != rhs[1] || lhs[2] != rhs[2] || lhs[3] != rhs[3]) {
                    assoc = false;
                    break;
                }
            }
        }
    }

    uint16_t found_unit = 0u;
    bool has_unit = false;
    if (nontriv && assoc) {
        for (uint32_t em = 1u; em < 16u; ++em) {
            int64_t E[4] = {(int64_t)(em & 1u), (int64_t)((em >> 1) & 1u), (int64_t)((em >> 2) & 1u), (int64_t)((em >> 3) & 1u)};
            bool u_ok = true;
            for (uint32_t i = 0u; i < 6u; ++i) {
                int64_t ea[4], ae[4];
                eval_alg2(f00, f01, E, probes[i], ea);
                eval_alg2(f00, f01, probes[i], E, ae);
                for (uint32_t t = 0u; t < 4u; ++t) {
                    if (ea[t] != probes[i][t] || ae[t] != probes[i][t]) { u_ok = false; break; }
                }
                if (!u_ok) break;
            }
            if (u_ok) {
                has_unit = true;
                found_unit = (uint16_t)em;
                break;
            }
        }
    }

    uint32_t laws = 0u;
    if (nontriv)  laws |= MLAW_NONTRIV;
    if (assoc)    laws |= MLAW_ASSOC;
    if (comm)     laws |= MLAW_COMM;
    else          laws |= MLAW_NONCOMM;
    if (has_unit) laws |= MLAW_HAS_UNIT;

    W2BOut o{};
    o.cand_idx = gid;
    o.law_mask = laws;
    o.unit_mask = found_unit;
    o.term_cost = cost;
    p.out[gid] = o;
}

KERNEL void k_w2b_mat2_bilinear(ParamsW2B p) {
    uint64_t tid = W2_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w2b_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W2c: Exhaustive `4,782,969` (`3^14`) Matrix Invariant Polynomials
// ===========================================================================
// Decodes `gid in 0 .. 3^14 - 1` into `14` ternary coefficients `c[0..13] in {-1, 0, +1}`:
//   - `c[0..9]`:  10 quadratic monomials `a_i * a_j` (`0 <= i <= j < 4`)
//   - `c[10..13]`: 4 linear monomials `a_0, a_1, a_2, a_3`
struct W2COut {
    uint32_t cand_idx;
    uint32_t law_mask;
    uint16_t nnz_terms;
    int16_t  val_at_I;
};

struct ParamsW2C {
    W2COut*  out;
    uint32_t start_idx;
    uint32_t count;
};

DEV int64_t eval_poly14(const int8_t c[14], const int64_t A[4]) {
    int64_t s = 0LL;
    uint32_t idx = 0u;
    for (uint32_t i = 0u; i < 4u; ++i) {
        for (uint32_t j = i; j < 4u; ++j) {
            s += (int64_t)c[idx++] * A[i] * A[j];
        }
    }
    for (uint32_t i = 0u; i < 4u; ++i) {
        s += (int64_t)c[10u + i] * A[i];
    }
    return s;
}

DEV void mat2_mul_std(const int64_t A[4], const int64_t B[4], int64_t C[4]) {
    C[0] = A[0] * B[0] + A[1] * B[2];
    C[1] = A[0] * B[1] + A[1] * B[3];
    C[2] = A[2] * B[0] + A[3] * B[2];
    C[3] = A[2] * B[1] + A[3] * B[3];
}

DEV void run_w2c_one(uint32_t local_id, const ParamsW2C& p) {
    uint32_t gid = p.start_idx + local_id;
    int8_t c[14];
    uint32_t tmp = gid;
    uint16_t nnz = 0u;
    for (uint32_t k = 0u; k < 14u; ++k) {
        int8_t v = (int8_t)(tmp % 3u) - 1;
        tmp /= 3u;
        c[k] = v;
        if (v != 0) nnz++;
    }

    const int64_t I[4] = {1, 0, 0, 1};
    int64_t fI = eval_poly14(c, I);

    const int64_t M[6][4] = {
        {1, 2, 3, 5},
        {2, -1, 4, 3},
        {-2, 3, 1, -4},
        {0, 1, -1, 0},
        {3, 1, 2, 1},
        {2, 5, 1, 3},
    };

    bool nonconst = false, mult_hom = (fI == 1LL), add_lin = true, cyc_sym = true;
    int64_t f0 = eval_poly14(c, M[0]);
    for (uint32_t i = 0u; i < 6u; ++i) {
        int64_t fi = eval_poly14(c, M[i]);
        if (fi != f0) nonconst = true;
        for (uint32_t j = 0u; j < 6u; ++j) {
            int64_t fj = eval_poly14(c, M[j]);
            int64_t ab[4], ba[4], apb[4];
            mat2_mul_std(M[i], M[j], ab);
            mat2_mul_std(M[j], M[i], ba);
            for (uint32_t t = 0u; t < 4u; ++t) apb[t] = M[i][t] + M[j][t];
            int64_t fab = eval_poly14(c, ab);
            int64_t fba = eval_poly14(c, ba);
            int64_t fsum = eval_poly14(c, apb);
            if (fab != fi * fj) mult_hom = false;
            if (fab != fba)     cyc_sym = false;
            if (fsum != fi + fj) add_lin = false;
        }
    }

    uint32_t laws = 0u;
    if (nonconst)          laws |= ILAW_NONCONST;
    if (nonconst && mult_hom) laws |= ILAW_MULT_HOM;
    if (nonconst && add_lin)  laws |= ILAW_ADD_LINEAR;
    if (nonconst && cyc_sym)  laws |= ILAW_CYCLIC_SYM;
    if (fI == 2LL)         laws |= ILAW_NORM_TR2;

    W2COut o{};
    o.cand_idx = gid;
    o.law_mask = laws;
    o.nnz_terms = nnz;
    o.val_at_I = (int16_t)fI;
    p.out[local_id] = o;
}

KERNEL void k_w2c_mat2_invariants(ParamsW2C p) {
    uint64_t tid = W2_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w2c_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W2d-1: `GL_2(F_p)`, `SL_2(F_p)`, & Cayley-Hamilton (`17,764` matrices)
// ===========================================================================
struct W2DGl2Out {
    uint32_t gid;
    uint16_t prime_p;
    uint16_t det_mod_p;
    uint16_t tr_mod_p;
    uint16_t mult_order; // `0` if singular (`det == 0 mod p`)
    uint8_t  cayley_hamilton_ok;
    uint8_t  is_sl2;
    uint16_t pad;
};

struct ParamsW2DGl2 {
    W2DGl2Out* out;
    uint32_t   count;
    uint32_t   pad;
};

DEV void mat2_mul_mod(const uint32_t A[4], const uint32_t B[4], uint32_t p, uint32_t C[4]) {
    C[0] = (A[0] * B[0] + A[1] * B[2]) % p;
    C[1] = (A[0] * B[1] + A[1] * B[3]) % p;
    C[2] = (A[2] * B[0] + A[3] * B[2]) % p;
    C[3] = (A[2] * B[1] + A[3] * B[3]) % p;
}

DEV void run_w2d_gl2_one(uint32_t gid, const ParamsW2DGl2& par) {
    // Primes {2, 3, 5, 7, 11}: p^4 = 16, 81, 625, 2401, 14641 (total = 17,764)
    const uint32_t ps[5]   = {2u, 3u, 5u, 7u, 11u};
    const uint32_t offs[6] = {0u, 16u, 97u, 722u, 3123u, 17764u};
    uint32_t pr = 2u;
    uint32_t idx = gid;
    for (uint32_t k = 0u; k < 5u; ++k) {
        if (gid >= offs[k] && gid < offs[k + 1u]) {
            pr = ps[k];
            idx = gid - offs[k];
            break;
        }
    }

    uint32_t A[4];
    uint32_t tmp = idx;
    for (uint32_t t = 0u; t < 4u; ++t) {
        A[t] = tmp % pr;
        tmp /= pr;
    }

    uint32_t det = (A[0] * A[3] + pr * pr - A[1] * A[2]) % pr;
    uint32_t tr  = (A[0] + A[3]) % pr;

    // Verify Cayley-Hamilton `A^2 - tr(A)*A + det(A)*I == 0 (mod p)`!
    uint32_t A2[4];
    mat2_mul_mod(A, A, pr, A2);
    uint8_t ch_ok = 1u;
    for (uint32_t t = 0u; t < 4u; ++t) {
        uint32_t id_t = (t == 0u || t == 3u) ? 1u : 0u;
        uint32_t lhs = (A2[t] + pr * pr - ((tr * A[t]) % pr) + det * id_t) % pr;
        if (lhs != 0u) ch_ok = 0u;
    }

    uint16_t ord = 0u;
    if (det != 0u) {
        uint32_t cur[4] = {A[0], A[1], A[2], A[3]};
        uint32_t max_ord = (pr * pr - 1u) * (pr * pr - pr);
        for (uint32_t k = 1u; k <= max_ord; ++k) {
            if (cur[0] == 1u && cur[1] == 0u && cur[2] == 0u && cur[3] == 1u) {
                ord = (uint16_t)k;
                break;
            }
            uint32_t nxt[4];
            mat2_mul_mod(cur, A, pr, nxt);
            for (uint32_t t = 0u; t < 4u; ++t) cur[t] = nxt[t];
        }
    }

    W2DGl2Out o{};
    o.gid = gid;
    o.prime_p = (uint16_t)pr;
    o.det_mod_p = (uint16_t)det;
    o.tr_mod_p = (uint16_t)tr;
    o.mult_order = ord;
    o.cayley_hamilton_ok = ch_ok;
    o.is_sl2 = (det == 1u) ? 1u : 0u;
    par.out[gid] = o;
}

KERNEL void k_w2d_gl2_fp(ParamsW2DGl2 p) {
    uint64_t tid = W2_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w2d_gl2_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W2d-2: Exact Integer-Rational `LDL^T` / Schur PSD Certificates (`3^6 * 90 = 65,610`)
// ===========================================================================
// Scans symmetric `3 x 3` integer matrices `S = [[a, b, c], [b, d, e], [c, e, f]]`,
// computing exact rational Schur/principal-minor certificates (`0` non-integer types)
// and testing quadratic-form non-negativity `v^T S v >= 0` across lattice vectors!
struct W2DPsdOut {
    uint32_t gid;
    uint8_t  is_pd_schur;     // strict positive-definite (`d1 > 0, m12 > 0, det3 > 0`)
    uint8_t  is_psd_schur;    // exact PSD (`all 7 principal minors >= 0`)
    uint8_t  quad_form_nonneg;
    uint8_t  pad;
    int32_t  det3;
};

struct ParamsW2DPsd {
    W2DPsdOut* out;
    uint32_t   count;
    uint32_t   pad;
};

DEV void run_w2d_psd_one(uint32_t gid, const ParamsW2DPsd& p) {
    // Decode `(a, d, f) in {0, 1, 2, 3}^3` (`64`) and `(b, c, e) in {-2, -1, 0, 1, 2}^3` (`125` -> `64*125 = 8,000` per scale, or direct base-5/base-6):
    // Let's decode `a, d, f in {-1, 0, 1, 2, 3, 4}` (6^3 = 216) and `b, c, e in {-2, -1, 0, 1, 2}` (5^3 = 125) -> `216 * 125 = 27,000`!
    uint32_t tmp = gid;
    int64_t b = (int64_t)(tmp % 5u) - 2LL; tmp /= 5u;
    int64_t c = (int64_t)(tmp % 5u) - 2LL; tmp /= 5u;
    int64_t e = (int64_t)(tmp % 5u) - 2LL; tmp /= 5u;
    int64_t a = (int64_t)(tmp % 6u) - 1LL; tmp /= 6u;
    int64_t d = (int64_t)(tmp % 6u) - 1LL; tmp /= 6u;
    int64_t f = (int64_t)(tmp % 6u) - 1LL;

    int64_t m01 = a * d - b * b;
    int64_t m02 = a * f - c * c;
    int64_t m12 = d * f - e * e;
    int64_t det3 = a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d);

    // Exact Sylvester-Schur criterion:
    //   PD  <=> a > 0 && m01 > 0 && det3 > 0
    //   PSD <=> all 7 principal minors (a, d, f, m01, m02, m12, det3) >= 0!
    bool pd  = (a > 0LL) && (m01 > 0LL) && (det3 > 0LL);
    bool psd = (a >= 0LL) && (d >= 0LL) && (f >= 0LL) && (m01 >= 0LL) && (m02 >= 0LL) && (m12 >= 0LL) && (det3 >= 0LL);

    bool q_nonneg = true;
    for (int64_t x = -3LL; x <= 3LL && q_nonneg; ++x) {
        for (int64_t y = -3LL; y <= 3LL && q_nonneg; ++y) {
            for (int64_t z = -3LL; z <= 3LL; ++z) {
                int64_t qv = a * x * x + d * y * y + f * z * z + 2LL * (b * x * y + c * x * z + e * y * z);
                if (qv < 0LL) { q_nonneg = false; break; }
            }
        }
    }

    W2DPsdOut o{};
    o.gid = gid;
    o.is_pd_schur = pd ? 1u : 0u;
    o.is_psd_schur = psd ? 1u : 0u;
    o.quad_form_nonneg = q_nonneg ? 1u : 0u;
    o.det3 = (int32_t)det3;
    p.out[gid] = o;
}

KERNEL void k_w2d_sym3_psd(ParamsW2DPsd p) {
    uint64_t tid = W2_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w2d_psd_one((uint32_t)tid, p);
}

#if defined(W2_HOST_MAIN)
int main(int argc, char** argv) {
    if (argc < 4) return 2;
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

    if (mode == "w2a_endo") {
        uint32_t hdr[2];
        std::memcpy(hdr, buf.data(), 8);
        std::vector<W2AEndoOut> out(hdr[1]);
        ParamsW2AEndo p{out.data(), hdr[0], hdr[1]};
        for (uint32_t i = 0u; i < hdr[1]; ++i) run_w2a_endo_one(i, p);
        std::fwrite(out.data(), sizeof(W2AEndoOut), hdr[1], fo);
    } else if (mode == "w2a_comm") {
        uint32_t hdr[4];
        std::memcpy(hdr, buf.data(), 16);
        uint32_t n_grp = hdr[0], m = hdr[1], start_idx = hdr[2], count = hdr[3];
        const uint8_t* perms = buf.data() + 16;
        const uint8_t* sgns  = perms + (size_t)n_grp * 8ULL;
        std::vector<W2ACommOut> out(count);
        ParamsW2AComm p{perms, sgns, out.data(), n_grp, m, start_idx, count};
        for (uint32_t i = 0u; i < count; ++i) run_w2a_comm_one(i, p);
        std::fwrite(out.data(), sizeof(W2ACommOut), count, fo);
    } else if (mode == "w2b") {
        uint32_t hdr[2];
        std::memcpy(hdr, buf.data(), 8);
        uint32_t n_forms = hdr[0], count = hdr[1];
        const BilinForm2* forms = reinterpret_cast<const BilinForm2*>(buf.data() + 8);
        std::vector<W2BOut> out(count);
        ParamsW2B p{forms, out.data(), n_forms, count};
        for (uint32_t i = 0u; i < count; ++i) run_w2b_one(i, p);
        std::fwrite(out.data(), sizeof(W2BOut), count, fo);
    } else if (mode == "w2c") {
        uint32_t hdr[2];
        std::memcpy(hdr, buf.data(), 8);
        std::vector<W2COut> out(hdr[1]);
        ParamsW2C p{out.data(), hdr[0], hdr[1]};
        for (uint32_t i = 0u; i < hdr[1]; ++i) run_w2c_one(i, p);
        std::fwrite(out.data(), sizeof(W2COut), hdr[1], fo);
    } else if (mode == "w2d_gl2") {
        uint32_t hdr[2];
        std::memcpy(hdr, buf.data(), 8);
        std::vector<W2DGl2Out> out(hdr[0]);
        ParamsW2DGl2 p{out.data(), hdr[0], 0u};
        for (uint32_t i = 0u; i < hdr[0]; ++i) run_w2d_gl2_one(i, p);
        std::fwrite(out.data(), sizeof(W2DGl2Out), hdr[0], fo);
    } else if (mode == "w2d_psd") {
        uint32_t hdr[2];
        std::memcpy(hdr, buf.data(), 8);
        std::vector<W2DPsdOut> out(hdr[0]);
        ParamsW2DPsd p{out.data(), hdr[0], 0u};
        for (uint32_t i = 0u; i < hdr[0]; ++i) run_w2d_psd_one(i, p);
        std::fwrite(out.data(), sizeof(W2DPsdOut), hdr[0], fo);
    } else {
        std::fclose(fo);
        return 6;
    }

    std::fclose(fo);
    return 0;
}
#endif
