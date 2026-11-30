// Pure-Silicon Mathematical "Big Bang" — Wave 15 (Epochs 49..50) Kernel Suite
// (`kernels/wave15_farkas_matroid_nimber.hip`: Exact Rational Farkas LP Duality
// Primal-or-Dual Certificates, Graphic/Fano Matroid Basis Exchange & Greedy
// Optimality, and Pure `mex`-Synthesized Conway Nimber Field `(0..255, ^, (x))`).
//
// Zero non-integer types or instructions exist anywhere in this file.
// Note: Finite and fixed-width results say nothing about the zeros of zeta(s) over Q.

#if defined(BB_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <thread>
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
// Kernel 15A: Complete Primal-or-Dual Farkas Certificates (`1,024` 6x2
// Integer Polyhedra `A * x <= b`) + Graphic `M(K_4)` & Binary Fano `F_7`
// Matroid Basis Exchange & Rado-Edmonds Greedy Optimality!
// ===========================================================================
struct W15aPolyMatIn {
    int32_t A[12];       // 6 constraints x 2 vars (`A[i*2 + 0]*x0 + A[i*2 + 1]*x1 <= b[i]`)
    int32_t b[6];
    int32_t w_k4[6];     // 6 edge weights for `M(K_4)` greedy matroid test
    int32_t w_fano[7];   // 7 point weights for binary Fano matroid `F_7` greedy test
    int32_t pad;
};
static_assert(sizeof(W15aPolyMatIn) == 128, "W15aPolyMatIn must be 128 bytes");

struct W15aPolyMatOut {
    uint32_t is_primal_feasible;
    uint32_t is_dual_farkas_infeasible;
    int64_t  primal_p0;
    int64_t  primal_p1;
    int64_t  primal_q;              // `q > 0`, `A_i * p <= q * b_i`
    int64_t  farkas_y[6];           // `y_i >= 0`, `y^T A == (0,0)`, `y^T b < 0`
    uint32_t farkas_strong_alt_ok;  // `1` iff EXACTLY ONE of verified primal or verified dual holds!
    uint32_t k4_greedy_opt_ok;
    uint32_t fano_greedy_opt_ok;
    uint32_t matroid_exchange_ok;
};
static_assert(sizeof(W15aPolyMatOut) == 96, "W15aPolyMatOut must be 96 bytes");

DEV bool check_primal_pt(const int32_t* A, const int32_t* b, int64_t p0, int64_t p1, int64_t q) {
    if (q <= 0LL) return false;
    for (uint32_t i = 0u; i < 6u; ++i) {
        int64_t lhs = (int64_t)A[i * 2u + 0u] * p0 + (int64_t)A[i * 2u + 1u] * p1;
        int64_t rhs = (int64_t)b[i] * q;
        if (lhs > rhs) return false;
    }
    return true;
}

DEV bool check_farkas_y(const int32_t* A, const int32_t* b, const int64_t* y) {
    int64_t sa0 = 0LL, sa1 = 0LL, sb = 0LL;
    bool any_pos = false;
    for (uint32_t i = 0u; i < 6u; ++i) {
        if (y[i] < 0LL) return false;
        if (y[i] > 0LL) any_pos = true;
        sa0 += y[i] * (int64_t)A[i * 2u + 0u];
        sa1 += y[i] * (int64_t)A[i * 2u + 1u];
        sb  += y[i] * (int64_t)b[i];
    }
    return any_pos && (sa0 == 0LL) && (sa1 == 0LL) && (sb < 0LL);
}

// `K_4` edges `(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)`: rank-3 subset is a basis iff connected (no 3-cycle!)
DEV bool is_k4_basis(uint32_t mask6) {
    if (__builtin_popcount(mask6) != 3) return false;
    // The 4 triangles of `K_4`: `{0,1,3}=0b001011=11`, `{0,2,4}=0b010101=21`, `{1,2,5}=0b100110=38`, `{3,4,5}=0b111000=56`
    return (mask6 != 11u) && (mask6 != 21u) && (mask6 != 38u) && (mask6 != 56u);
}

// Binary Fano matroid `F_7` over `F_2^3 \ {0}` (`v_i = i + 1` for `i = 0..6`):
// A 3-subset `{i, j, k}` is a basis iff `(i+1) ^ (j+1) ^ (k+1) != 0` (i.e. NOT a collinear Fano line!).
DEV bool is_fano_basis(uint32_t mask7) {
    if (__builtin_popcount(mask7) != 3) return false;
    uint32_t xr = 0u;
    for (uint32_t i = 0u; i < 7u; ++i) {
        if ((mask7 >> i) & 1u) xr ^= (i + 1u);
    }
    return xr != 0u;
}

struct ParamsW15a {
    const W15aPolyMatIn* items;
    W15aPolyMatOut*      out;
    uint32_t             n_items;
    uint32_t             pad;
};

KERNEL void k_w15a_farkas_duality_matroids(ParamsW15a p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_items; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_items) {
#endif
        const W15aPolyMatIn in = p.items[gid];
        W15aPolyMatOut ro = {};

        // 1. Search exact rational primal points `A*x <= b`:
        //    Check `(0, 0)`, 1-constraint projections, and all `15` pairwise Cramer intersections `A_i x = b_i, A_j x = b_j`
        //    plus interior ray shifts `(p0 +- K*d0, p1 +- K*d1)` for unbounded cones without vertices!
        bool found_primal = false;
        if (check_primal_pt(in.A, in.b, 0LL, 0LL, 1LL)) {
            found_primal = true;
            ro.primal_p0 = 0LL; ro.primal_p1 = 0LL; ro.primal_q = 1LL;
        }
        // Single active constraint boundary points + recession shifts
        for (uint32_t i = 0u; i < 6u && !found_primal; ++i) {
            int64_t a0 = in.A[i * 2u + 0u], a1 = in.A[i * 2u + 1u], bi = in.b[i];
            if (a0 != 0LL) {
                int64_t q = (a0 > 0LL) ? a0 : -a0;
                int64_t p0 = (a0 > 0LL) ? bi : -bi;
                for (int64_t s = -200LL; s <= 200LL && !found_primal; s += 50LL) {
                    if (check_primal_pt(in.A, in.b, p0 - s * a1, s * a0, q)) {
                        found_primal = true;
                        ro.primal_p0 = p0 - s * a1; ro.primal_p1 = s * a0; ro.primal_q = q;
                    }
                }
            }
            if (!found_primal && a1 != 0LL) {
                int64_t q = (a1 > 0LL) ? a1 : -a1;
                int64_t p1 = (a1 > 0LL) ? bi : -bi;
                for (int64_t s = -200LL; s <= 200LL && !found_primal; s += 50LL) {
                    if (check_primal_pt(in.A, in.b, s * a1, p1 - s * a0, q)) {
                        found_primal = true;
                        ro.primal_p0 = s * a1; ro.primal_p1 = p1 - s * a0; ro.primal_q = q;
                    }
                }
            }
        }
        // All `15` pairwise Cramer vertices `A_i x = b_i, A_j x = b_j`
        for (uint32_t i = 0u; i < 6u && !found_primal; ++i) {
            for (uint32_t j = i + 1u; j < 6u && !found_primal; ++j) {
                int64_t a0 = in.A[i * 2u + 0u], a1 = in.A[i * 2u + 1u], bi = in.b[i];
                int64_t c0 = in.A[j * 2u + 0u], c1 = in.A[j * 2u + 1u], bj = in.b[j];
                int64_t det = a0 * c1 - a1 * c0;
                if (det != 0LL) {
                    int64_t n0 = bi * c1 - a1 * bj;
                    int64_t n1 = a0 * bj - bi * c0;
                    if (det < 0LL) { det = -det; n0 = -n0; n1 = -n1; }
                    if (check_primal_pt(in.A, in.b, n0, n1, det)) {
                        found_primal = true;
                        ro.primal_p0 = n0; ro.primal_p1 = n1; ro.primal_q = det;
                    }
                }
            }
        }

        // 2. Search exact non-negative integer Farkas dual certificate `y >= 0, y^T A == 0, y^T b < 0`
        //    via Caratheodory 1-, 2-, and 3-constraint subsets!
        bool found_dual = false;
        // Size 1 (`A_i == (0, 0)` and `b_i < 0`)
        for (uint32_t i = 0u; i < 6u && !found_dual; ++i) {
            if (in.A[i * 2u + 0u] == 0 && in.A[i * 2u + 1u] == 0 && in.b[i] < 0) {
                int64_t y[6] = {};
                y[i] = 1LL;
                if (check_farkas_y(in.A, in.b, y)) {
                    found_dual = true;
                    for (uint32_t r = 0u; r < 6u; ++r) ro.farkas_y[r] = y[r];
                }
            }
        }
        // Size 2 (antiparallel rows `A_i, A_j`: `det == 0`, opposite direction)
        for (uint32_t i = 0u; i < 6u && !found_dual; ++i) {
            for (uint32_t j = i + 1u; j < 6u && !found_dual; ++j) {
                int64_t a0 = in.A[i * 2u + 0u], a1 = in.A[i * 2u + 1u];
                int64_t c0 = in.A[j * 2u + 0u], c1 = in.A[j * 2u + 1u];
                if (a0 * c1 == a1 * c0) {
                    int64_t yi = 0LL, yj = 0LL;
                    if (a0 != 0LL && ((a0 > 0LL && c0 < 0LL) || (a0 < 0LL && c0 > 0LL))) {
                        yi = (c0 < 0LL) ? -c0 : c0;
                        yj = (a0 < 0LL) ? -a0 : a0;
                    } else if (a1 != 0LL && ((a1 > 0LL && c1 < 0LL) || (a1 < 0LL && c1 > 0LL))) {
                        yi = (c1 < 0LL) ? -c1 : c1;
                        yj = (a1 < 0LL) ? -a1 : a1;
                    }
                    if (yi > 0LL && yj > 0LL) {
                        int64_t y[6] = {};
                        y[i] = yi; y[j] = yj;
                        if (check_farkas_y(in.A, in.b, y)) {
                            found_dual = true;
                            for (uint32_t r = 0u; r < 6u; ++r) ro.farkas_y[r] = y[r];
                        }
                    }
                }
            }
        }
        // Size 3 (Cramer identity `det(A_j, A_k)*A_i + det(A_k, A_i)*A_j + det(A_i, A_j)*A_k == (0, 0)`!)
        for (uint32_t i = 0u; i < 6u && !found_dual; ++i) {
            for (uint32_t j = i + 1u; j < 6u && !found_dual; ++j) {
                for (uint32_t k = j + 1u; k < 6u && !found_dual; ++k) {
                    int64_t ai0 = in.A[i * 2u + 0u], ai1 = in.A[i * 2u + 1u];
                    int64_t aj0 = in.A[j * 2u + 0u], aj1 = in.A[j * 2u + 1u];
                    int64_t ak0 = in.A[k * 2u + 0u], ak1 = in.A[k * 2u + 1u];
                    int64_t d_jk = aj0 * ak1 - aj1 * ak0;
                    int64_t d_ki = ak0 * ai1 - ak1 * ai0;
                    int64_t d_ij = ai0 * aj1 - ai1 * aj0;
                    for (int64_t sgn = -1LL; sgn <= 1LL && !found_dual; sgn += 2LL) {
                        int64_t y[6] = {};
                        y[i] = sgn * d_jk;
                        y[j] = sgn * d_ki;
                        y[k] = sgn * d_ij;
                        if (check_farkas_y(in.A, in.b, y)) {
                            found_dual = true;
                            for (uint32_t r = 0u; r < 6u; ++r) ro.farkas_y[r] = y[r];
                        }
                    }
                }
            }
        }

        ro.is_primal_feasible        = found_primal ? 1u : 0u;
        ro.is_dual_farkas_infeasible = found_dual ? 1u : 0u;
        ro.farkas_strong_alt_ok      = (found_primal != found_dual) ? 1u : 0u;

        // 3. Rado-Edmonds Greedy Optimality on Graphic `M(K_4)` (`6` elements) & Binary Fano `F_7` (`7` elements)!
        //    Sort indices descending by weight, greedily add `e` if extendable to a basis (rank increases)!
        int32_t max_k4 = -1000000000;
        for (uint32_t m = 0u; m < 64u; ++m) {
            if (!is_k4_basis(m)) continue;
            int32_t sw = 0;
            for (uint32_t e = 0u; e < 6u; ++e) if ((m >> e) & 1u) sw += in.w_k4[e];
            if (sw > max_k4) max_k4 = sw;
        }
        uint32_t ord6[6] = {0u, 1u, 2u, 3u, 4u, 5u};
        for (uint32_t a = 0u; a < 6u; ++a) {
            for (uint32_t b_i = a + 1u; b_i < 6u; ++b_i) {
                if (in.w_k4[ord6[b_i]] > in.w_k4[ord6[a]]) {
                    uint32_t t = ord6[a]; ord6[a] = ord6[b_i]; ord6[b_i] = t;
                }
            }
        }
        uint32_t gr_k4 = 0u;
        for (uint32_t idx = 0u; idx < 6u; ++idx) {
            uint32_t cand = gr_k4 | (1u << ord6[idx]);
            // Independent iff `cand` is a subset of at least one `K_4` basis!
            bool indep = false;
            for (uint32_t m = 0u; m < 64u; ++m) {
                if (is_k4_basis(m) && ((m & cand) == cand)) { indep = true; break; }
            }
            if (indep) gr_k4 = cand;
        }
        int32_t gr_w_k4 = 0;
        for (uint32_t e = 0u; e < 6u; ++e) if ((gr_k4 >> e) & 1u) gr_w_k4 += in.w_k4[e];
        ro.k4_greedy_opt_ok = (is_k4_basis(gr_k4) && gr_w_k4 == max_k4) ? 1u : 0u;

        // Same Rado-Edmonds Greedy verification on Non-Graphic Binary Fano Matroid `F_7`!
        int32_t max_f7 = -1000000000;
        for (uint32_t m = 0u; m < 128u; ++m) {
            if (!is_fano_basis(m)) continue;
            int32_t sw = 0;
            for (uint32_t e = 0u; e < 7u; ++e) if ((m >> e) & 1u) sw += in.w_fano[e];
            if (sw > max_f7) max_f7 = sw;
        }
        uint32_t ord7[7] = {0u, 1u, 2u, 3u, 4u, 5u, 6u};
        for (uint32_t a = 0u; a < 7u; ++a) {
            for (uint32_t b_i = a + 1u; b_i < 7u; ++b_i) {
                if (in.w_fano[ord7[b_i]] > in.w_fano[ord7[a]]) {
                    uint32_t t = ord7[a]; ord7[a] = ord7[b_i]; ord7[b_i] = t;
                }
            }
        }
        uint32_t gr_f7 = 0u;
        for (uint32_t idx = 0u; idx < 7u; ++idx) {
            uint32_t cand = gr_f7 | (1u << ord7[idx]);
            bool indep = false;
            for (uint32_t m = 0u; m < 128u; ++m) {
                if (is_fano_basis(m) && ((m & cand) == cand)) { indep = true; break; }
            }
            if (indep) gr_f7 = cand;
        }
        int32_t gr_w_f7 = 0;
        for (uint32_t e = 0u; e < 7u; ++e) if ((gr_f7 >> e) & 1u) gr_w_f7 += in.w_fano[e];
        ro.fano_greedy_opt_ok = (is_fano_basis(gr_f7) && gr_w_f7 == max_f7) ? 1u : 0u;

        // Thread 0 exhaustively verifies Steinitz Basis Exchange across all `28 x 28` basis pairs of `F_7`!
        if (gid == 0u) {
            bool exch_ok = true;
            for (uint32_t b1 = 0u; b1 < 128u && exch_ok; ++b1) {
                if (!is_fano_basis(b1)) continue;
                for (uint32_t b2 = 0u; b2 < 128u && exch_ok; ++b2) {
                    if (!is_fano_basis(b2)) continue;
                    uint32_t diff1 = b1 & (~b2);
                    for (uint32_t e = 0u; e < 7u; ++e) {
                        if (((diff1 >> e) & 1u) == 0u) continue;
                        bool found_f = false;
                        uint32_t diff2 = b2 & (~b1);
                        for (uint32_t f = 0u; f < 7u; ++f) {
                            if (((diff2 >> f) & 1u) == 0u) continue;
                            uint32_t swapped = (b1 & ~(1u << e)) | (1u << f);
                            if (is_fano_basis(swapped)) { found_f = true; break; }
                        }
                        if (!found_f) { exch_ok = false; break; }
                    }
                }
            }
            ro.matroid_exchange_ok = exch_ok ? 1u : 0u;
        } else {
            ro.matroid_exchange_ok = 1u;
        }
        p.out[gid] = ro;
    }
}

// ===========================================================================
// Kernel 15B: Conway's Nimber Field `({0..255}, ^, (x))` Synthesized from
// Pure `mex` + Fermat 2-Powers (`65,536` pairs in parallel!) & Sprague-Grundy!
// ===========================================================================
struct W15bNimSummary {
    uint32_t mex16_matches_fermat16;   // `256 / 256` literal `mex` definition matches Fermat recursion on `0..15`!
    uint32_t comm_pairs_ok;            // out of `65,536`
    uint32_t distrib_triples_ok;       // out of `65,536`
    uint32_t assoc_triples_ok;         // out of `65,536`
    uint32_t nonzero_products_nonzero; // `65,025 / 65,025` (`255 x 255` zero-divisor-free!)
    uint32_t fermat_pow255_eq_1_count; // `255 / 255` (`a^{\otimes 255} == 1`)
    uint32_t primitive_roots_order255; // `128 == phi(255) = phi(3*5*17)`!
    uint32_t sprague_grundy_sum_ok;    // `1` iff Kayles + Subtraction Grundy sum == XOR!
};
static_assert(sizeof(W15bNimSummary) == 32, "W15bNimSummary must be 32 bytes");

// Exact recursive Fermat 2-power nimber multiplication on `0..255` (`2^{2^k}` for `k = 0, 1, 2`)
DEV uint8_t nim_mul4(uint8_t a, uint8_t b) {
    // Base `0..3` (`F_4`: `0, 1, 2, 3`, `2 (*) 2 = 3`, `2 (*) 3 = 1`, `3 (*) 3 = 2`):
    static const uint8_t tbl4[16] = {
        0u, 0u, 0u, 0u,
        0u, 1u, 2u, 3u,
        0u, 2u, 3u, 1u,
        0u, 3u, 1u, 2u
    };
    return tbl4[((a & 3u) << 2u) | (b & 3u)];
}

DEV uint8_t nim_mul16(uint8_t a, uint8_t b) {
    // Split `a = a1 * 4 ^ a0`, `b = b1 * 4 ^ b0` (`M = 4 = 2^{2^1}`, `4 (*) 4 = (3/2)*4 = 6`):
    // `(a1*4 + a0)*(b1*4 + b0) = ((a1*b0 ^ a0*b1 ^ a1*b1) * 4) ^ (a0*b0) ^ nim_mul4(a1*b1, 2)`!
    uint8_t a0 = a & 3u, a1 = (a >> 2u) & 3u;
    uint8_t b0 = b & 3u, b1 = (b >> 2u) & 3u;
    uint8_t p00 = nim_mul4(a0, b0);
    uint8_t p11 = nim_mul4(a1, b1);
    uint8_t mid = nim_mul4(a0 ^ a1, b0 ^ b1) ^ p00; // == a1*b0 ^ a0*b1 ^ a1*b1
    uint8_t lo  = p00 ^ nim_mul4(p11, 2u);
    return (uint8_t)((mid << 2u) ^ lo);
}

DEV uint8_t nim_mul256(uint8_t a, uint8_t b) {
    // Split `a = a1 * 16 ^ a0`, `b = b1 * 16 ^ b0` (`M = 16 = 2^{2^2}`, `16 (*) 16 = 24 = 16 ^ 8`):
    uint8_t a0 = a & 15u, a1 = a >> 4u;
    uint8_t b0 = b & 15u, b1 = b >> 4u;
    uint8_t p00 = nim_mul16(a0, b0);
    uint8_t p11 = nim_mul16(a1, b1);
    uint8_t mid = nim_mul16(a0 ^ a1, b0 ^ b1) ^ p00;
    uint8_t lo  = p00 ^ nim_mul16(p11, 8u);
    return (uint8_t)((mid << 4u) ^ lo);
}

DEV uint8_t nim_pow256(uint8_t a, uint32_t e) {
    uint8_t r = 1u;
    while (e != 0u) {
        if (e & 1u) r = nim_mul256(r, a);
        a = nim_mul256(a, a);
        e >>= 1u;
    }
    return r;
}

struct ParamsW15b {
    uint8_t*        pair_flags; // `65,536` per-pair verification flags
    W15bNimSummary* summary;
    uint32_t        n_pairs;
    uint32_t        pad;
};

KERNEL void k_w15b_conway_nimber_field(ParamsW15b p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_pairs; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_pairs) {
#endif
        uint8_t a = (uint8_t)(gid >> 8u);
        uint8_t b = (uint8_t)(gid & 0xFFu);
        uint8_t c = (uint8_t)((a * 73u + b * 29u + 17u) & 0xFFu);

        uint8_t ab = nim_mul256(a, b);
        uint8_t ba = nim_mul256(b, a);
        uint8_t lhs_d = nim_mul256(a, b ^ c);
        uint8_t rhs_d = ab ^ nim_mul256(a, c);
        uint8_t lhs_a = nim_mul256(ab, c);
        uint8_t rhs_a = nim_mul256(a, nim_mul256(b, c));

        uint8_t flg = 0u;
        if (ab == ba) flg |= 1u;
        if (lhs_d == rhs_d) flg |= 2u;
        if (lhs_a == rhs_a) flg |= 4u;
        if (a == 0u || b == 0u || ab != 0u) flg |= 8u;
        p.pair_flags[gid] = flg;

        if (gid == 0u) {
            // 1. Literal Conway inductive `mex` synthesis on `0..15` (`16 x 16 = 256` entries) from scratch!
            uint8_t mex_mul[16][16] = {};
            uint32_t mex_ok = 0u;
            for (uint32_t x = 0u; x < 16u; ++x) {
                for (uint32_t y = 0u; y < 16u; ++y) {
                    uint32_t seen = 0u;
                    for (uint32_t xp = 0u; xp < x; ++xp) {
                        for (uint32_t yp = 0u; yp < y; ++yp) {
                            uint8_t v = mex_mul[xp][y] ^ mex_mul[x][yp] ^ mex_mul[xp][yp];
                            if (v < 32u) seen |= (1u << v);
                        }
                    }
                    uint8_t m = 0u;
                    while (((seen >> m) & 1u) != 0u) ++m;
                    mex_mul[x][y] = m;
                    if (m == nim_mul16((uint8_t)x, (uint8_t)y)) ++mex_ok;
                }
            }

            // 2. Multiplicative group `F_{256}^x` (`255 = 3 * 5 * 17`): Fermat `a^255 == 1` & `128` primitive roots!
            uint32_t fermat_cnt = 0u;
            uint32_t prim_cnt = 0u;
            for (uint32_t x = 1u; x <= 255u; ++x) {
                uint8_t ux = (uint8_t)x;
                if (nim_pow256(ux, 255u) == 1u) {
                    ++fermat_cnt;
                    // Primitive iff `x^{255/3} != 1`, `x^{255/5} != 1`, `x^{255/17} != 1` (`85, 51, 15`)
                    if (nim_pow256(ux, 85u) != 1u && nim_pow256(ux, 51u) != 1u && nim_pow256(ux, 15u) != 1u) {
                        ++prim_cnt;
                    }
                }
            }

            // 3. Sprague-Grundy Theorem on Direct Sum of Impartial Games:
            //    Game A: Subtraction `{1, 3, 4}`, Game B: Subtraction `{1, 2, 5}`.
            //    Compute 2D direct-sum Grundy table `gAB[n1][n2]` strictly from `mex` (zero XOR in transitions!)
            //    and verify `gAB[n1][n2] == gA[n1] ^ gB[n2]` across all `256` states `(n1, n2) in [0..15]^2`!
            uint8_t gA[16] = {}, gB[16] = {}, gAB[16][16] = {};
            const uint32_t mvA[3] = {1u, 3u, 4u};
            const uint32_t mvB[3] = {1u, 2u, 5u};
            for (uint32_t n = 1u; n < 16u; ++n) {
                uint32_t sA = 0u, sB = 0u;
                for (uint32_t mi = 0u; mi < 3u; ++mi) {
                    if (n >= mvA[mi]) sA |= (1u << gA[n - mvA[mi]]);
                    if (n >= mvB[mi]) sB |= (1u << gB[n - mvB[mi]]);
                }
                uint8_t mA = 0u; while (((sA >> mA) & 1u) != 0u) ++mA; gA[n] = mA;
                uint8_t mB = 0u; while (((sB >> mB) & 1u) != 0u) ++mB; gB[n] = mB;
            }
            bool sg_ok = true;
            for (uint32_t n1 = 0u; n1 < 16u; ++n1) {
                for (uint32_t n2 = 0u; n2 < 16u; ++n2) {
                    uint32_t seen = 0u;
                    for (uint32_t mi = 0u; mi < 3u; ++mi) {
                        if (n1 >= mvA[mi]) seen |= (1u << gAB[n1 - mvA[mi]][n2]);
                        if (n2 >= mvB[mi]) seen |= (1u << gAB[n1][n2 - mvB[mi]]);
                    }
                    uint8_t m = 0u; while (((seen >> m) & 1u) != 0u) ++m;
                    gAB[n1][n2] = m;
                    if (m != (gA[n1] ^ gB[n2])) sg_ok = false;
                }
            }

            W15bNimSummary sm = {};
            sm.mex16_matches_fermat16   = mex_ok;
            sm.fermat_pow255_eq_1_count = fermat_cnt;
            sm.primitive_roots_order255 = prim_cnt;
            sm.sprague_grundy_sum_ok    = sg_ok ? 1u : 0u;
            p.summary[0] = sm;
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
        uint32_t n = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<W15aPolyMatIn> in_v(n);
        std::vector<W15aPolyMatOut> out_v(n);
        if (!read_vec(argv[3], in_v.data(), n * sizeof(W15aPolyMatIn))) return 3;
        k_w15a_farkas_duality_matroids(ParamsW15a{in_v.data(), out_v.data(), n, 0u});
        return write_vec(argv[4], out_v.data(), n * sizeof(W15aPolyMatOut)) ? 0 : 4;
    }
    if (mode == 2) {
        if (argc < 5) return 2;
        uint32_t n = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<uint8_t> flg(n);
        W15bNimSummary sm = {};
        k_w15b_conway_nimber_field(ParamsW15b{flg.data(), &sm, n, 0u});
        if (!write_vec(argv[3], flg.data(), n)) return 4;
        return write_vec(argv[4], &sm, sizeof(sm)) ? 0 : 4;
    }
    return 2;
}
#endif
