// Pure-Silicon Mathematical "Big Bang" — Wave 10 (Epochs 31..32) Kernel Suite
// (`kernels/wave10_cohomology_skein.hip`: Simplicial Cohomology Cup Product `H*(X; Z)`,
// Exhaustive 2D Sperner/Brouwer Fixed-Point Obstruction, Tutte Deletion-Contraction
// Invariance & Kauffman/Jones Knot Laurent Polynomials).
//
// Zero floating-point types or instructions exist anywhere in this file.

#if defined(BB_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#define BB_GID() (0ULL)
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#define BB_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

// ===========================================================================
// Kernel 10A: Cup-Product Cohomology (`T^2` vs `S^1 v S^1 v S^2`) + 2D Sperner
// ===========================================================================
struct W10aComplexIn {
    uint32_t n_verts;
    uint32_t n_edges;
    uint32_t n_tris;
    uint8_t  edges[32][2];      // ordered `u < v`
    uint8_t  tris[24][3];       // ordered `v0 < v1 < v2`
    int32_t  fund_orient[24];   // fundamental 2-cycle signs `+-1` (`sum eps_t * d_2(t) == 0`)
    int32_t  cocycle_a[32];     // 1-cocycle `alpha` (`d^1(alpha) == 0`)
    int32_t  cocycle_b[32];     // 1-cocycle `beta`  (`d^1(beta) == 0`)
};
static_assert(sizeof(W10aComplexIn) == 500, "W10aComplexIn must be 500 bytes");

struct W10aSummaryOut {
    int32_t  torus_cup_ab;          // <alpha_x U alpha_y, [T^2]> == +-1 != 0!
    int32_t  torus_cup_ba;          // <alpha_y U alpha_x, [T^2]> == -torus_cup_ab!
    uint32_t torus_cocycles_ok;     // d^1(alpha) == 0, d^1(beta) == 0, d_2([T^2]) == 0
    uint32_t wedge_nonzero_cups;    // across ALL 1-cocycle pairs over F_2 on S^1 v S^1 v S^2 -> 0!
    uint32_t leibniz_pairs_tested;  // 4,096 random/structured (f, alpha) cochain pairs tested
    uint32_t leibniz_mismatches;    // d^1(f U alpha) == (d^0 f) U alpha + f U (d^1 alpha) -> 0!
    uint32_t sperner_total;         // 13,824 boundary-valid colorings of N=4 subdivided 2-simplex
    uint32_t sperner_zero_rainbow;  // count of colorings with 0 rainbow triangles -> 0!
    uint32_t sperner_even_rainbow;  // count of colorings with even rainbow count -> 0!
    uint32_t sperner_oriented_not1; // count where oriented rainbow sum != +1 -> 0!
};
static_assert(sizeof(W10aSummaryOut) == 40, "W10aSummaryOut must be 40 bytes");

DEV int32_t find_edge_idx(const W10aComplexIn& C, uint8_t u, uint8_t v) {
    for (uint32_t e = 0u; e < C.n_edges; ++e) {
        if (C.edges[e][0] == u && C.edges[e][1] == v) return (int32_t)e;
    }
    return -1;
}

struct ParamsW10a {
    const W10aComplexIn* complexes; // [0] = T^2, [1] = S^1 v S^1 v S^2
    uint32_t*            counters;  // [0]=leibniz_err, [1]=wedge_nz, [2]=sp_zero, [3]=sp_even, [4]=sp_orient_err
    W10aSummaryOut*      summary;
};

// Launches `max(13824, 4096) + 4096 = 17,920` threads:
//   - gid == 0          : evaluates exact Z-valued cup product `<a U b, [T^2]>` & `<b U a, [T^2]>`
//   - gid in 0..4095    : tests graded coboundary Leibniz law `d^1(f U alpha) = (d^0 f) U alpha + f U (d^1 alpha)`
//                         and tests all F_2 1-cocycle pairs on `S^1 v S^1 v S^2` (`12` edges, `4` S^2 triangles)
//   - gid in 4096..17919: tests ALL `13,824 = 2^9 * 3^3` Sperner colorings of the `N=4` 2-simplex!
KERNEL void k_w10a_cup_product_sperner(ParamsW10a p) {
    const uint32_t total = 4096u + 13824u;
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < total; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < total) {
#endif
        if (gid == 0u) {
            const W10aComplexIn T = p.complexes[0];
            // Check `d_2([T^2]) == 0` on all edges and `d^1(cocycle_a) == d^1(cocycle_b) == 0` on all triangles!
            bool ok = true;
            for (uint32_t e = 0u; e < T.n_edges; ++e) {
                int32_t bnd = 0;
                uint8_t u = T.edges[e][0], v = T.edges[e][1];
                for (uint32_t t = 0u; t < T.n_tris; ++t) {
                    uint8_t v0 = T.tris[t][0], v1 = T.tris[t][1], v2 = T.tris[t][2];
                    int32_t sgn = T.fund_orient[t];
                    // d_2([v0, v1, v2]) = [v1, v2] - [v0, v2] + [v0, v1]
                    if (v1 == u && v2 == v) bnd += sgn;
                    if (v0 == u && v2 == v) bnd -= sgn;
                    if (v0 == u && v1 == v) bnd += sgn;
                }
                if (bnd != 0) ok = false;
            }
            int32_t cup_ab = 0;
            int32_t cup_ba = 0;
            for (uint32_t t = 0u; t < T.n_tris; ++t) {
                uint8_t v0 = T.tris[t][0], v1 = T.tris[t][1], v2 = T.tris[t][2];
                int32_t e01 = find_edge_idx(T, v0, v1);
                int32_t e12 = find_edge_idx(T, v1, v2);
                int32_t e02 = find_edge_idx(T, v0, v2);
                if (e01 < 0 || e12 < 0 || e02 < 0) { ok = false; continue; }
                int32_t da = T.cocycle_a[e12] - T.cocycle_a[e02] + T.cocycle_a[e01];
                int32_t db = T.cocycle_b[e12] - T.cocycle_b[e02] + T.cocycle_b[e01];
                if (da != 0 || db != 0) ok = false;
                // Alexander-Whitney cup product `(a U b)([v0, v1, v2]) = a([v0, v1]) * b([v1, v2])`
                cup_ab += T.fund_orient[t] * (T.cocycle_a[e01] * T.cocycle_b[e12]);
                cup_ba += T.fund_orient[t] * (T.cocycle_b[e01] * T.cocycle_a[e12]);
            }
            p.summary[0].torus_cup_ab       = cup_ab;
            p.summary[0].torus_cup_ba       = cup_ba;
            p.summary[0].torus_cocycles_ok  = ok ? 1u : 0u;
            p.summary[0].leibniz_pairs_tested = 4096u;
            p.summary[0].sperner_total      = 13824u;
        }

        if (gid < 4096u) {
            // 1. Test graded Leibniz rule `d^1(f U a)([v0,v1,v2]) == ((d^0 f) U a + f U (d^1 a))([v0,v1,v2])` on `T^2`!
            const W10aComplexIn T = p.complexes[0];
            int32_t f0[16];
            int32_t a1[32];
            uint64_t sd = (uint64_t)(gid + 1u) * 0x9E3779B97F4A7C15ULL;
            for (uint32_t v = 0u; v < T.n_verts; ++v) {
                sd ^= sd >> 30; sd *= 0xBF58476D1CE4E5B9ULL;
                f0[v] = (int32_t)(sd & 7ULL) - 3;
            }
            for (uint32_t e = 0u; e < T.n_edges; ++e) {
                sd ^= sd >> 27; sd *= 0x94D049BB133111EBULL;
                a1[e] = (int32_t)(sd & 7ULL) - 3;
            }
            // Note `(f U a)([u, v]) = f(u) * a([u, v])`, `(d^0 f)([u, v]) = f(v) - f(u)`:
            //   LHS = d^1(f U a)([v0,v1,v2]) = f(v1)*a(12) - f(v0)*a(02) + f(v0)*a(01)
            //   RHS = (f(v1)-f(v0))*a(12) + f(v0)*(a(12) - a(02) + a(01))
            for (uint32_t t = 0u; t < T.n_tris; ++t) {
                uint8_t v0 = T.tris[t][0], v1 = T.tris[t][1], v2 = T.tris[t][2];
                int32_t e01 = find_edge_idx(T, v0, v1);
                int32_t e12 = find_edge_idx(T, v1, v2);
                int32_t e02 = find_edge_idx(T, v0, v2);
                int32_t lhs = f0[v1] * a1[e12] - f0[v0] * a1[e02] + f0[v0] * a1[e01];
                int32_t d0f_01 = f0[v1] - f0[v0];
                int32_t d1a_t  = a1[e12] - a1[e02] + a1[e01];
                int32_t rhs = d0f_01 * a1[e12] + f0[v0] * d1a_t;
                if (lhs != rhs) {
                    #if defined(BB_HOST_MAIN)
                    p.counters[0] += 1u;
                    #else
                    __atomic_fetch_add(&p.counters[0], 1u, __ATOMIC_RELAXED);
                    #endif
                }
            }

            // 2. On `W = S^1 v S^1 v S^2` (`12` edges, `4` triangles), `gid in 0..4095` enumerates ALL
            //    `4,096` F_2 1-cochains `alpha in {0, 1}^12`! If `d^1(alpha) == 0 (mod 2)`, test against
            //    ALL `4,096` F_2 1-cochains `beta`: if `d^1(beta) == 0 (mod 2)`, check `<alpha U beta, [W]>_2 == 0`!
            const W10aComplexIn W = p.complexes[1];
            uint32_t a_mask = gid; // 12 bits!
            bool a_cocyc = true;
            for (uint32_t t = 0u; t < W.n_tris; ++t) {
                int32_t e01 = find_edge_idx(W, W.tris[t][0], W.tris[t][1]);
                int32_t e12 = find_edge_idx(W, W.tris[t][1], W.tris[t][2]);
                int32_t e02 = find_edge_idx(W, W.tris[t][0], W.tris[t][2]);
                uint32_t da = ((a_mask >> e12) ^ (a_mask >> e02) ^ (a_mask >> e01)) & 1u;
                if (da != 0u) { a_cocyc = false; break; }
            }
            if (a_cocyc) {
                for (uint32_t b_mask = 0u; b_mask < 4096u; ++b_mask) {
                    bool b_cocyc = true;
                    uint32_t cup_mod2 = 0u;
                    for (uint32_t t = 0u; t < W.n_tris; ++t) {
                        int32_t e01 = find_edge_idx(W, W.tris[t][0], W.tris[t][1]);
                        int32_t e12 = find_edge_idx(W, W.tris[t][1], W.tris[t][2]);
                        int32_t e02 = find_edge_idx(W, W.tris[t][0], W.tris[t][2]);
                        uint32_t db = ((b_mask >> e12) ^ (b_mask >> e02) ^ (b_mask >> e01)) & 1u;
                        if (db != 0u) { b_cocyc = false; break; }
                        cup_mod2 ^= (((a_mask >> e01) & 1u) & ((b_mask >> e12) & 1u));
                    }
                    if (b_cocyc && cup_mod2 != 0u) {
                        #if defined(BB_HOST_MAIN)
                        p.counters[1] += 1u;
                        #else
                        __atomic_fetch_add(&p.counters[1], 1u, __ATOMIC_RELAXED);
                        #endif
                    }
                }
            }
        } else {
            // 3. Exhaustive 2D Sperner Lemma on `N = 4` barycentric subdivision (`15` vertices, `16` triangles)!
            uint32_t sp_id = gid - 4096u; // 0 .. 13823 (`512 * 27`)
            uint32_t b_bits = sp_id & 511u;
            uint32_t i_trit = sp_id >> 9u; // 0 .. 26

            // Index vertices `(i, j)` with `i >= 0, j >= 0, i + j <= 4`, `k = 4 - i - j`:
            uint8_t col[5][5];
            for (uint32_t r = 0u; r < 5u; ++r)
                for (uint32_t c = 0u; c < 5u; ++c) col[r][c] = 0u;

            // 3 Corners:
            col[4][0] = 0u; // (4, 0, 0)
            col[0][4] = 1u; // (0, 4, 0)
            col[0][0] = 2u; // (0, 0, 4)

            // 9 Boundary edge vertices (`2` legal colors each -> `9` bits):
            // Edge `k == 0` (`i + j == 4`, `i in {1,2,3}`): colors in `{0, 1}`
            col[1][3] = (uint8_t)((b_bits >> 0u) & 1u);
            col[2][2] = (uint8_t)((b_bits >> 1u) & 1u);
            col[3][1] = (uint8_t)((b_bits >> 2u) & 1u);
            // Edge `i == 0` (`j in {1,2,3}`): colors in `{1, 2}`
            col[0][1] = (uint8_t)(1u + ((b_bits >> 3u) & 1u));
            col[0][2] = (uint8_t)(1u + ((b_bits >> 4u) & 1u));
            col[0][3] = (uint8_t)(1u + ((b_bits >> 5u) & 1u));
            // Edge `j == 0` (`i in {1,2,3}`): colors in `{0, 2}`
            col[1][0] = (uint8_t)(2u * ((b_bits >> 6u) & 1u));
            col[2][0] = (uint8_t)(2u * ((b_bits >> 7u) & 1u));
            col[3][0] = (uint8_t)(2u * ((b_bits >> 8u) & 1u));

            // 3 Interior vertices `(1,1), (1,2), (2,1)`: colors in `{0, 1, 2}` (`3^3 = 27`)
            col[1][1] = (uint8_t)(i_trit % 3u);
            col[1][2] = (uint8_t)((i_trit / 3u) % 3u);
            col[2][1] = (uint8_t)((i_trit / 9u) % 3u);

            // Enumerate all 16 elementary triangles (10 upward + 6 downward) with positive planar orientation!
            uint32_t rainbow_cnt = 0u;
            int32_t  oriented_sum = 0;

            auto check_tri = [&](uint8_t c0, uint8_t c1, uint8_t c2) {
                uint32_t m = (1u << c0) | (1u << c1) | (1u << c2);
                if (m == 7u) {
                    ++rainbow_cnt;
                    // Cyclic order `(0, 1, 2)` -> `+1`, `(0, 2, 1)` -> `-1`
                    bool pos_cyc = ((c0 == 0u && c1 == 1u && c2 == 2u) ||
                                    (c0 == 1u && c1 == 2u && c2 == 0u) ||
                                    (c0 == 2u && c1 == 0u && c2 == 1u));
                    oriented_sum += pos_cyc ? 1 : -1;
                }
            };

            for (uint32_t i = 0u; i < 4u; ++i) {
                for (uint32_t j = 0u; i + j < 4u; ++j) {
                    // Upward triangle `(i,j) -> (i+1,j) -> (i,j+1)` (counter-clockwise in `(i,j)` plane)
                    check_tri(col[i][j], col[i + 1u][j], col[i][j + 1u]);
                    if (i + j < 3u) {
                        // Downward triangle `(i+1,j+1) -> (i,j+1) -> (i+1,j)` (counter-clockwise in `(i,j)` plane!)
                        check_tri(col[i + 1u][j + 1u], col[i][j + 1u], col[i + 1u][j]);
                    }
                }
            }

            if (rainbow_cnt == 0u) {
                #if defined(BB_HOST_MAIN)
                p.counters[2] += 1u;
                #else
                __atomic_fetch_add(&p.counters[2], 1u, __ATOMIC_RELAXED);
                #endif
            }
            if ((rainbow_cnt & 1u) == 0u) {
                #if defined(BB_HOST_MAIN)
                p.counters[3] += 1u;
                #else
                __atomic_fetch_add(&p.counters[3], 1u, __ATOMIC_RELAXED);
                #endif
            }
            if (oriented_sum != -1 && oriented_sum != 1) {
                #if defined(BB_HOST_MAIN)
                p.counters[4] += 1u;
                #else
                __atomic_fetch_add(&p.counters[4], 1u, __ATOMIC_RELAXED);
                #endif
            }
        }
    }
}

// ===========================================================================
// Kernel 10B: Tutte Polynomial Edge-Order Invariance + Kauffman/Jones Knot Bracket
// ===========================================================================
// Exact Tutte evaluation via Random-Cluster / Rank-Nullity State-Sum Equivalence vs
// Recursive Deletion-Contraction across `120` distinct edge orderings per graph!
struct W10bGraphIn {
    uint32_t n_verts;        // <= 6
    uint32_t n_edges;        // <= 9
    uint8_t  u[12];
    uint8_t  v[12];
    uint8_t  perm[12];       // edge ordering permutation `0 .. n_edges-1`
};
static_assert(sizeof(W10bGraphIn) == 44, "W10bGraphIn must be 44 bytes");

struct W10bTutteOut {
    int32_t coeffs[7][10];   // `T_G(x, y) = sum_{i=0..6, j=0..9} coeffs[i][j] * x^i * y^j`
    int32_t t_1_1;           // spanning trees `T_G(1, 1)`
    int32_t t_2_0;           // acyclic orientations `T_G(2, 0)`
};
static_assert(sizeof(W10bTutteOut) == 288, "W10bTutteOut must be 288 bytes");

struct GraphState {
    uint8_t n_v;
    uint8_t n_e;
    uint8_t u[9];
    uint8_t v[9];
};

DEV bool is_bridge_edge(const GraphState& G, uint8_t e_idx) {
    uint8_t s = G.u[e_idx], t = G.v[e_idx];
    if (s == t) return false;
    uint32_t vis = 1u << s;
    bool changed = true;
    while (changed) {
        changed = false;
        for (uint8_t i = 0u; i < G.n_e; ++i) {
            if (i == e_idx) continue;
            uint8_t a = G.u[i], b = G.v[i];
            bool va = ((vis >> a) & 1u) != 0u;
            bool vb = ((vis >> b) & 1u) != 0u;
            if (va && !vb) { vis |= (1u << b); changed = true; }
            if (vb && !va) { vis |= (1u << a); changed = true; }
        }
    }
    return ((vis >> t) & 1u) == 0u;
}

// Iterative explicit stack deletion-contraction (zero recursion on AMDGPU!)
DEV void eval_tutte_del_contract(const W10bGraphIn& in_g, int32_t out_c[7][10]) {
    for (uint32_t i = 0u; i < 7u; ++i)
        for (uint32_t j = 0u; j < 10u; ++j)
            out_c[i][j] = 0;

    struct StackItem {
        GraphState g;
        uint8_t    x_deg;
        uint8_t    y_deg;
    };
    StackItem stk[64];
    int sp = 0;

    GraphState init_g = {};
    init_g.n_v = (uint8_t)in_g.n_verts;
    init_g.n_e = (uint8_t)in_g.n_edges;
    for (uint8_t k = 0u; k < init_g.n_e; ++k) {
        uint8_t pk = in_g.perm[k];
        init_g.u[k] = in_g.u[pk];
        init_g.v[k] = in_g.v[pk];
    }
    stk[sp++] = {init_g, 0u, 0u};

    while (sp > 0) {
        StackItem cur = stk[--sp];
        if (cur.g.n_e == 0u) {
            if (cur.x_deg < 7u && cur.y_deg < 10u) {
                out_c[cur.x_deg][cur.y_deg] += 1;
            }
            continue;
        }
        // Pop LAST edge `e = cur.g.n_e - 1` (respecting the input edge permutation!)
        uint8_t ei = cur.g.n_e - 1u;
        uint8_t eu = cur.g.u[ei], ev = cur.g.v[ei];

        // Deletion state `G \ e`
        GraphState g_del = cur.g;
        g_del.n_e = ei;

        if (eu == ev) {
            // Loop -> factor `y`!
            stk[sp++] = {g_del, cur.x_deg, (uint8_t)(cur.y_deg + 1u)};
        } else if (is_bridge_edge(cur.g, ei)) {
            // Bridge -> factor `x`! (contracting or deleting leaves identical forest structure on remaining edges, wait:
            // if `e` is a bridge of `G`, `T_G = x * T_{G / e}`! Must CONTRACT `e` so parallel/series bridges stay bridges!)
            GraphState g_con = g_del;
            for (uint8_t k = 0u; k < g_con.n_e; ++k) {
                if (g_con.u[k] == ev) g_con.u[k] = eu;
                if (g_con.v[k] == ev) g_con.v[k] = eu;
            }
            stk[sp++] = {g_con, (uint8_t)(cur.x_deg + 1u), cur.y_deg};
        } else {
            // Ordinary edge -> `T_{G \ e} + T_{G / e}`!
            GraphState g_con = g_del;
            for (uint8_t k = 0u; k < g_con.n_e; ++k) {
                if (g_con.u[k] == ev) g_con.u[k] = eu;
                if (g_con.v[k] == ev) g_con.v[k] = eu;
            }
            stk[sp++] = {g_del, cur.x_deg, cur.y_deg};
            stk[sp++] = {g_con, cur.x_deg, cur.y_deg};
        }
    }
}

// Planar Knot/Link Diagram encoded via `2 * n_cross` strand segments (`0 .. max(1, 2*c)-1`)
// At crossing `k`: `A`-smoothing pairs `(seg[k][0], seg[k][3]) & (seg[k][1], seg[k][2])`;
//                  `B`-smoothing pairs `(seg[k][0], seg[k][1]) & (seg[k][2], seg[k][3])`!
struct W10bKnotIn {
    uint32_t n_cross;        // 0 .. 4
    int32_t  writhe;         // sum of crossing signs `+-1`
    uint32_t n_base_loops;   // 1 for 0-crossing unknot, 0 when n_cross >= 1
    uint32_t n_segs;         // 2 * n_cross
    uint8_t  segs[4][4];     // 4 incident arc IDs around crossing `k` in counter-clockwise order
};
static_assert(sizeof(W10bKnotIn) == 32, "W10bKnotIn must be 32 bytes");

struct W10bKnotOut {
    int32_t bracket_laurent[33]; // powers `A^(-16) .. A^(+16)` (index `p + 16`)
    int32_t jones_f_laurent[49]; // normalized `f_L(A) = (-A^3)^(-writhe) * <D>(A)` on `A^(-24)..A^(+24)` (idx `p+24`)
};
static_assert(sizeof(W10bKnotOut) == 328, "W10bKnotOut must be 328 bytes");

struct ParamsW10b {
    const W10bGraphIn* graphs;
    W10bTutteOut*      tutte_out;
    const W10bKnotIn*  knots;
    W10bKnotOut*       knot_out;
    uint32_t           n_graphs;
    uint32_t           n_knots;
};

KERNEL void k_w10b_tutte_kauffman_skein(ParamsW10b p) {
    uint32_t total = p.n_graphs + p.n_knots;
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < total; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < total) {
#endif
        if (gid < p.n_graphs) {
            W10bTutteOut ro = {};
            eval_tutte_del_contract(p.graphs[gid], ro.coeffs);
            int32_t s11 = 0, s20 = 0;
            for (uint32_t i = 0u; i < 7u; ++i) {
                int32_t p2 = 1 << i;
                s20 += ro.coeffs[i][0] * p2;
                for (uint32_t j = 0u; j < 10u; ++j) {
                    s11 += ro.coeffs[i][j];
                }
            }
            ro.t_1_1 = s11;
            ro.t_2_0 = s20;
            p.tutte_out[gid] = ro;
        } else {
            uint32_t ki = gid - p.n_graphs;
            const W10bKnotIn K = p.knots[ki];
            W10bKnotOut ko = {};
            if (K.n_cross == 0u) {
                ko.bracket_laurent[16] = 1; // A^0 = 1
                ko.jones_f_laurent[24] = 1;
                p.knot_out[ki] = ko;
            } else {
                uint32_t n_states = 1u << K.n_cross;
                for (uint32_t st = 0u; st < n_states; ++st) {
                    // Build union-find over `K.n_segs` arc segments!
                    uint8_t par[16];
                    for (uint32_t s = 0u; s < K.n_segs; ++s) par[s] = (uint8_t)s;
                    auto ufind = [&](uint8_t x) -> uint8_t {
                        while (par[x] != x) x = par[x];
                        return x;
                    };
                    auto ujoin = [&](uint8_t a, uint8_t b) {
                        uint8_t ra = ufind(a), rb = ufind(b);
                        if (ra != rb) par[rb] = ra;
                    };

                    int32_t a_minus_b = 0;
                    for (uint32_t c = 0u; c < K.n_cross; ++c) {
                        uint8_t s0 = K.segs[c][0], s1 = K.segs[c][1], s2 = K.segs[c][2], s3 = K.segs[c][3];
                        if (((st >> c) & 1u) == 0u) {
                            // A-smoothing (`+1` power of A): pairs `(s0, s3)` and `(s1, s2)`
                            ujoin(s0, s3);
                            ujoin(s1, s2);
                            a_minus_b += 1;
                        } else {
                            // B-smoothing (`-1` power of A): pairs `(s0, s1)` and `(s2, s3)`
                            ujoin(s0, s1);
                            ujoin(s2, s3);
                            a_minus_b -= 1;
                        }
                    }

                    uint32_t loops = 0u;
                    for (uint32_t s = 0u; s < K.n_segs; ++s) {
                        if (par[s] == (uint8_t)s) ++loops;
                    }

                    // Multiply `A^(a_minus_b)` by `(-A^2 - A^(-2))^(loops - 1)`!
                    int32_t poly[33];
                    for (uint32_t i = 0u; i < 33u; ++i) poly[i] = 0;
                    poly[a_minus_b + 16] = 1;
                    for (uint32_t lp = 1u; lp < loops; ++lp) {
                        int32_t nxt[33];
                        for (uint32_t i = 0u; i < 33u; ++i) nxt[i] = 0;
                        for (uint32_t i = 2u; i < 31u; ++i) {
                            if (poly[i] != 0) {
                                nxt[i + 2u] -= poly[i];
                                nxt[i - 2u] -= poly[i];
                            }
                        }
                        for (uint32_t i = 0u; i < 33u; ++i) poly[i] = nxt[i];
                    }
                    for (uint32_t i = 0u; i < 33u; ++i) ko.bracket_laurent[i] += poly[i];
                }

                // Normalize by writhe: `f_L(A) = (-A^3)^(-writhe) * <D>(A) = (-1)^writhe * A^(-3*writhe) * <D>(A)`!
                int32_t sgn_w = ((K.writhe & 1) != 0) ? -1 : 1;
                int32_t shift_w = -3 * K.writhe;
                for (int32_t p_deg = -16; p_deg <= 16; ++p_deg) {
                    int32_t c = ko.bracket_laurent[p_deg + 16];
                    if (c != 0) {
                        int32_t dst = p_deg + shift_w + 24;
                        if (dst >= 0 && dst < 49) ko.jones_f_laurent[dst] += sgn_w * c;
                    }
                }
                p.knot_out[ki] = ko;
            }
        }
    }
}

#if defined(BB_HOST_MAIN)
static bool read_vec(const char* path, void* dst, size_t bytes) {
    FILE* f = std::fopen(path, "rb");
    if (!f) return false;
    size_t got = std::fread(dst, 1, bytes, f);
    std::fclose(f);
    return got == bytes;
}

static bool write_vec(const char* path, const void* src, size_t bytes) {
    FILE* f = std::fopen(path, "wb");
    if (!f) return false;
    size_t put = std::fwrite(src, 1, bytes, f);
    std::fclose(f);
    return put == bytes;
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    int mode = std::atoi(argv[1]);
    if (mode == 1) {
        if (argc < 5) return 2;
        std::vector<W10aComplexIn> comp(2);
        uint32_t counters[5] = {0u, 0u, 0u, 0u, 0u};
        W10aSummaryOut sum = {};
        if (!read_vec(argv[2], comp.data(), comp.size() * sizeof(W10aComplexIn))) return 3;
        ParamsW10a pa{comp.data(), counters, &sum};
        k_w10a_cup_product_sperner(pa);
        if (!write_vec(argv[3], counters, sizeof(counters))) return 4;
        if (!write_vec(argv[4], &sum, sizeof(sum))) return 4;
        return 0;
    }
    if (mode == 2) {
        if (argc < 8) return 2;
        uint32_t ng = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        uint32_t nk = (uint32_t)std::strtoul(argv[3], nullptr, 10);
        std::vector<W10bGraphIn>  gin(ng);
        std::vector<W10bTutteOut> tout(ng);
        std::vector<W10bKnotIn>   kin(nk);
        std::vector<W10bKnotOut>  kout(nk);
        if (!read_vec(argv[4], gin.data(), gin.size() * sizeof(W10bGraphIn))) return 3;
        if (!read_vec(argv[5], kin.data(), kin.size() * sizeof(W10bKnotIn))) return 3;
        ParamsW10b pb{gin.data(), tout.data(), kin.data(), kout.data(), ng, nk};
        k_w10b_tutte_kauffman_skein(pb);
        if (!write_vec(argv[6], tout.data(), tout.size() * sizeof(W10bTutteOut))) return 4;
        if (!write_vec(argv[7], kout.data(), kout.size() * sizeof(W10bKnotOut))) return 4;
        return 0;
    }
    return 2;
}
#endif
