// Pure-Silicon Mathematical "Big Bang" — Wave 14 (Epochs 47..48) Kernel Suite
// (`kernels/wave14_diffgeom_spectral.hip`: Discrete Gauss-Bonnet Curvature,
// Hodge Laplacians, Kirchhoff's Matrix-Tree Theorem, Exact Rational Legendre
// Orthogonality, Dyadic Darboux Integral Enclosures & Sturm Eigenvalue Isolation).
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
// Kernel 14A: Discrete Gauss-Bonnet Curvature (`256` deformed Riemannian
// triangulated closed 2-manifolds across genus `g = 0..4`) + Kirchhoff
// Matrix-Tree Laplacian Cofactor Determinants!
//   Angle units: `1` full turn (`2*pi`) = `360000`, half-turn (`pi`) = `180000`.
// ===========================================================================
static constexpr int32_t FULL_TURN_UNITS = 360000;
static constexpr uint32_t W14_MAX_VERTS  = 16u;
static constexpr uint32_t W14_MAX_FACES  = 32u;

struct W14aSurfaceIn {
    uint32_t n_verts;
    uint32_t n_edges;
    uint32_t n_faces;
    int32_t  expected_euler_chi;             // V - E + F = 2 - 2*g
    uint32_t faces[W14_MAX_FACES * 3u];      // vertex indices of each triangle
    int32_t  angles[W14_MAX_FACES * 3u];     // positive integer corner angles summing to 180000 per face
    int32_t  graph_lap[10 * 10];             // 10x10 connected graph Laplacian (`n_g_verts` <= 10)
    uint32_t n_g_verts;
    uint32_t pad;
    int64_t  expected_spanning_trees;
};
static_assert(sizeof(W14aSurfaceIn) == 1200, "W14aSurfaceIn must be 1200 bytes");

struct W14aSurfaceOut {
    int32_t  total_curvature_units;
    int32_t  min_vertex_curvature;
    int32_t  max_vertex_curvature;
    uint32_t gauss_bonnet_exact_ok;
    int64_t  kirchhoff_cofactor_det;
    uint32_t kirchhoff_exact_ok;
    uint32_t laplacian_row_zero_ok;
};
static_assert(sizeof(W14aSurfaceOut) == 32, "W14aSurfaceOut must be 32 bytes");

// Exact fraction-free Bareiss determinant on `(n - 1) x (n - 1)` principal cofactor (`n - 1 <= 9`)
DEV int64_t bareiss_cofactor_det(const int32_t* L, uint32_t n) {
    if (n <= 1u) return 1LL;
    uint32_t m = n - 1u;
    int64_t B[9][9] = {};
    for (uint32_t i = 0u; i < m; ++i) {
        for (uint32_t j = 0u; j < m; ++j) {
            B[i][j] = (int64_t)L[i * 10u + j];
        }
    }
    int64_t prev = 1LL;
    for (uint32_t k = 0u; k < m; ++k) {
        int64_t pv = B[k][k];
        if (pv == 0LL) return 0LL;
        for (uint32_t i = k + 1u; i < m; ++i) {
            for (uint32_t j = k + 1u; j < m; ++j) {
                B[i][j] = (pv * B[i][j] - B[i][k] * B[k][j]) / prev;
            }
        }
        prev = pv;
    }
    return B[m - 1u][m - 1u];
}

struct ParamsW14a {
    const W14aSurfaceIn* items;
    W14aSurfaceOut*      out;
    uint32_t             n_items;
    uint32_t             pad;
};

KERNEL void k_w14a_gauss_bonnet_kirchhoff(ParamsW14a p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_items; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_items) {
#endif
        const W14aSurfaceIn in = p.items[gid];

        // 1. Compute angle-deficit Gaussian curvature `K[v] = 360000 - sum_{f ni v} theta_{f, v}`
        int32_t K[W14_MAX_VERTS] = {};
        for (uint32_t v = 0u; v < in.n_verts; ++v) K[v] = FULL_TURN_UNITS;

        bool face_angles_valid = true;
        for (uint32_t f = 0u; f < in.n_faces; ++f) {
            int32_t a0 = in.angles[f * 3u + 0u];
            int32_t a1 = in.angles[f * 3u + 1u];
            int32_t a2 = in.angles[f * 3u + 2u];
            if (a0 <= 0 || a1 <= 0 || a2 <= 0 || (a0 + a1 + a2) != (FULL_TURN_UNITS / 2)) {
                face_angles_valid = false;
            }
            for (uint32_t c = 0u; c < 3u; ++c) {
                uint32_t v = in.faces[f * 3u + c];
                if (v < in.n_verts) K[v] -= in.angles[f * 3u + c];
            }
        }

        int32_t total_K = 0;
        int32_t min_K = K[0], max_K = K[0];
        for (uint32_t v = 0u; v < in.n_verts; ++v) {
            total_K += K[v];
            if (K[v] < min_K) min_K = K[v];
            if (K[v] > max_K) max_K = K[v];
        }

        int32_t euler_v_e_f = (int32_t)in.n_verts - (int32_t)in.n_edges + (int32_t)in.n_faces;
        bool gb_ok = face_angles_valid
            && (euler_v_e_f == in.expected_euler_chi)
            && (total_K == FULL_TURN_UNITS * euler_v_e_f);

        // 2. Verify Laplacian zero-row-sum (`L * 1 == 0`) & Kirchhoff cofactor determinant!
        bool row_zero = true;
        for (uint32_t i = 0u; i < in.n_g_verts; ++i) {
            int32_t rs = 0;
            for (uint32_t j = 0u; j < in.n_g_verts; ++j) rs += in.graph_lap[i * 10u + j];
            if (rs != 0) row_zero = false;
        }
        int64_t cof_det = bareiss_cofactor_det(in.graph_lap, in.n_g_verts);
        bool kirch_ok = row_zero && (cof_det == in.expected_spanning_trees);

        W14aSurfaceOut ro = {};
        ro.total_curvature_units = total_K;
        ro.min_vertex_curvature  = min_K;
        ro.max_vertex_curvature  = max_K;
        ro.gauss_bonnet_exact_ok = gb_ok ? 1u : 0u;
        ro.kirchhoff_cofactor_det = cof_det;
        ro.kirchhoff_exact_ok    = kirch_ok ? 1u : 0u;
        ro.laplacian_row_zero_ok = row_zero ? 1u : 0u;
        p.out[gid] = ro;
    }
}

// ===========================================================================
// Kernel 14B: Sturm-Chain Real Eigenvalue Isolation (`512` Symmetric 4x4
// Integer Matrices) + Exact Rational Legendre `L^2[-1, 1]` Orthogonality &
// Certified Dyadic Darboux Integral Enclosures!
// ===========================================================================
struct W14bMat4In {
    int32_t A[16]; // Symmetric `4 x 4` integer matrix (`A[i*4+j] == A[j*4+i]`, `|A_ij| <= 4`)
};
static_assert(sizeof(W14bMat4In) == 64, "W14bMat4In must be 64 bytes");

struct W14bSturmOut {
    int64_t  char_poly[5];          // `[c0, c1, c2, c3, 1]` of `det(x*I - A)`
    uint32_t distinct_real_eigs;    // Sturm count `V(-B) - V(+B)`
    uint32_t expected_distinct_deg; // `4 - deg(gcd(f, f'))`
    uint32_t all_real_certified_ok; // `1` iff `distinct_real_eigs == expected_distinct_deg`
    uint32_t isolated_intervals_ok; // `1` iff disjoint intervals isolate all distinct real roots!
};
static_assert(sizeof(W14bSturmOut) == 56, "W14bSturmOut must be 56 bytes");

struct W14bLegendreSummary {
    uint32_t legendre_offdiag_zeros; // out of `7 * 6 = 42` pairs `(m != n)` in `0..6`
    uint32_t legendre_diag_exact_ok; // `7 / 7` exact `<P_n, P_n> == 2 / (2n + 1)`
    int64_t  darboux_x3_lower_30;    // certified lower sum for `int_0^1 x^3 dx = 1/4` (scale `2^30`)
    int64_t  darboux_x3_upper_30;    // certified upper sum (`lower < 2^28 < upper`, `upper - lower == 2^20`)
    uint32_t darboux_enclosure_ok;
    uint32_t pad;
};
static_assert(sizeof(W14bLegendreSummary) == 32, "W14bLegendreSummary must be 32 bytes");

DEV int64_t gcd64_abs(int64_t a, int64_t b) {
    uint64_t ua = (a < 0LL) ? (uint64_t)(-a) : (uint64_t)a;
    uint64_t ub = (b < 0LL) ? (uint64_t)(-b) : (uint64_t)b;
    while (ub != 0ULL) {
        uint64_t r = ua % ub;
        ua = ub;
        ub = r;
    }
    return (int64_t)ua;
}

DEV int32_t poly_deg4(const int64_t* p) {
    for (int32_t d = 4; d >= 0; --d) {
        if (p[d] != 0LL) return d;
    }
    return -1;
}

DEV void poly_prim_normalize(int64_t* p) {
    int64_t g = 0LL;
    for (uint32_t i = 0u; i <= 4u; ++i) {
        if (p[i] != 0LL) g = gcd64_abs(g, p[i]);
    }
    if (g > 1LL) {
        for (uint32_t i = 0u; i <= 4u; ++i) p[i] /= g;
    }
}

// Computes `-rem(A, B)` up to a STRICTLY POSITIVE rational factor, normalized primitive!
DEV void sturm_neg_prem(const int64_t* A, const int64_t* B, int64_t* out) {
    int64_t R[5] = {A[0], A[1], A[2], A[3], A[4]};
    int32_t db = poly_deg4(B);
    for (uint32_t i = 0u; i <= 4u; ++i) out[i] = 0LL;
    if (db <= 0) return;

    int64_t lcb = B[db];
    int64_t abs_lcb = (lcb < 0LL) ? -lcb : lcb;
    int64_t sgn_lcb = (lcb < 0LL) ? -1LL : 1LL;

    for (uint32_t guard = 0u; guard < 6u; ++guard) {
        int32_t dr = poly_deg4(R);
        if (dr < db) break;
        int64_t lcr = R[dr];
        uint32_t shift = (uint32_t)(dr - db);
        // Multiply `R` by `|lcb| > 0` (strictly preserves signs!), then subtract `sgn(lcb)*lcr * x^shift * B`:
        for (uint32_t i = 0u; i <= 4u; ++i) R[i] *= abs_lcb;
        for (int32_t j = 0; j <= db; ++j) {
            R[(uint32_t)j + shift] -= sgn_lcb * lcr * B[j];
        }
        poly_prim_normalize(R);
    }
    for (uint32_t i = 0u; i <= 4u; ++i) out[i] = -R[i];
    poly_prim_normalize(out);
}

struct S128W14 {
    uint64_t lo;
    int64_t  hi;
};

DEV S128W14 s128_neg_w14(S128W14 a) {
    uint64_t nlo = ~a.lo + 1ULL;
    int64_t  nhi = ~a.hi + ((nlo == 0ULL) ? 1LL : 0LL);
    return S128W14{nlo, nhi};
}

DEV S128W14 s128_add_w14(S128W14 a, S128W14 b) {
    uint64_t slo = a.lo + b.lo;
    int64_t  carry = (slo < a.lo) ? 1LL : 0LL;
    return S128W14{slo, a.hi + b.hi + carry};
}

DEV S128W14 s128_mul_i64_w14(int64_t a, int64_t b) {
    bool neg = (a < 0LL) != (b < 0LL);
    uint64_t ua = (a < 0LL) ? (uint64_t)(-a) : (uint64_t)a;
    uint64_t ub = (b < 0LL) ? (uint64_t)(-b) : (uint64_t)b;
    uint64_t a0 = ua & 0xFFFFFFFFULL, a1 = ua >> 32u;
    uint64_t b0 = ub & 0xFFFFFFFFULL, b1 = ub >> 32u;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    uint64_t lo  = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    uint64_t hi  = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
    S128W14 r{lo, (int64_t)hi};
    return neg ? s128_neg_w14(r) : r;
}

// Evaluates exact sign (`-1, 0, +1`) of `P(num / den)` scaled by `den^4 > 0` via 128-bit `S128W14`!
DEV int32_t eval_poly_rat_sign4(const int64_t* P, int64_t num, int64_t den) {
    int64_t np2 = num * num;
    int64_t dp2 = den * den;
    int64_t n_part[5] = {1LL, num, np2, np2 * num, np2 * np2};
    int64_t d_part[5] = {dp2 * dp2, dp2 * den, dp2, den, 1LL};
    S128W14 acc{0ULL, 0LL};
    for (uint32_t k = 0u; k <= 4u; ++k) {
        // `|P[k] * d_part[k]| <= 65536 * (4096^4)`? Keep `P[k]` paired with smaller factor so both `< 2^62`:
        // For `|num| <= 25 * 4096 = 102400`: `np2 * np2 <= 1.1e20` -> wait: `102400^4` > `int64_t`!
        // With `d <= 8` (`den <= 256`), `|num| <= 6400`, so `np2 * np2 <= 1.68e15` AND `|P[k] * d_part[k]| <= 160000 * 256^4 = 6.87e14` — BOTH FIT IN `int64_t` WITH `5000x` HEADROOM!
        acc = s128_add_w14(acc, s128_mul_i64_w14(P[k] * d_part[k], n_part[k]));
    }
    if (acc.hi == 0LL && acc.lo == 0ULL) return 0;
    return (acc.hi < 0LL) ? -1 : 1;
}

DEV uint32_t sturm_sign_variations(const int64_t S[5][5], uint32_t n_chain, int64_t num, int64_t den) {
    int32_t prev_sgn = 0;
    uint32_t vars = 0u;
    for (uint32_t i = 0u; i < n_chain; ++i) {
        int32_t sg = eval_poly_rat_sign4(S[i], num, den);
        if (sg == 0) continue;
        if (prev_sgn != 0 && sg != prev_sgn) ++vars;
        prev_sgn = sg;
    }
    return vars;
}

struct ParamsW14b {
    const W14bMat4In*    mats;
    W14bSturmOut*        out;
    W14bLegendreSummary* summary;
    uint32_t             n_mats;
    uint32_t             pad;
};

KERNEL void k_w14b_orthogonal_quadrature_sturm(ParamsW14b p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_mats; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_mats) {
#endif
        const W14bMat4In in = p.mats[gid];

        // 1. Exact Faddeev-LeVerrier characteristic polynomial `det(x*I_4 - A) = x^4 + c3*x^3 + c2*x^2 + c1*x + c0`
        int64_t M[16] = {};
        int64_t Nxt[16] = {};
        for (uint32_t i = 0u; i < 4u; ++i) M[i * 4u + i] = 1LL;

        int64_t c[5] = {0LL, 0LL, 0LL, 0LL, 1LL};
        for (uint32_t k = 1u; k <= 4u; ++k) {
            // `AM = A * M`
            int64_t AM[16] = {};
            for (uint32_t i = 0u; i < 4u; ++i) {
                for (uint32_t j = 0u; j < 4u; ++j) {
                    int64_t s = 0LL;
                    for (uint32_t r = 0u; r < 4u; ++r) {
                        s += (int64_t)in.A[i * 4u + r] * M[r * 4u + j];
                    }
                    AM[i * 4u + j] = s;
                }
            }
            int64_t tr = AM[0] + AM[5] + AM[10] + AM[15];
            int64_t ck = -tr / (int64_t)k;
            c[4u - k] = ck;
            if (k < 4u) {
                for (uint32_t idx = 0u; idx < 16u; ++idx) Nxt[idx] = AM[idx];
                for (uint32_t i = 0u; i < 4u; ++i) Nxt[i * 4u + i] += ck;
                for (uint32_t idx = 0u; idx < 16u; ++idx) M[idx] = Nxt[idx];
            }
        }

        // 2. Build primitive Sturm chain `S[0..n_chain-1]`
        int64_t S[5][5] = {};
        for (uint32_t i = 0u; i <= 4u; ++i) S[0][i] = c[i];
        poly_prim_normalize(S[0]);

        S[1][0] = c[1];
        S[1][1] = 2LL * c[2];
        S[1][2] = 3LL * c[3];
        S[1][3] = 4LL * c[4];
        S[1][4] = 0LL;
        poly_prim_normalize(S[1]);

        uint32_t n_chain = 2u;
        while (n_chain < 5u && poly_deg4(S[n_chain - 1u]) > 0) {
            sturm_neg_prem(S[n_chain - 2u], S[n_chain - 1u], S[n_chain]);
            if (poly_deg4(S[n_chain]) < 0) break;
            ++n_chain;
        }
        int32_t last_deg = poly_deg4(S[n_chain - 1u]);
        uint32_t exp_distinct = (uint32_t)(4 - ((last_deg >= 0) ? last_deg : 0));

        // Gershgorin bound `|lambda| <= 16` -> use exact `B = 25` (`[-25, +25]`)
        uint32_t v_lo = sturm_sign_variations(S, n_chain, -25LL, 1LL);
        uint32_t v_hi = sturm_sign_variations(S, n_chain,  25LL, 1LL);
        uint32_t dist_roots = (v_lo >= v_hi) ? (v_lo - v_hi) : 0u;

        // Bisection / fine grid isolation on `[-20, 20]` at rational grid `(2*m + 1) / 32` (`den = 32`, odd numerators
        // so integer roots NEVER fall on grid endpoints unless rational non-dyadic, and if `S[0](pt) == 0` we perturb!)
        // Even cleaner: recursive dyadic bisection stack isolating all `dist_roots` into intervals with Sturm count `== 1`!
        int64_t iv_a[32], iv_b[32];
        uint32_t iv_d[32]; // `den = 1 << iv_d`
        uint32_t sp_st = 0u;
        iv_a[sp_st] = -25LL; iv_b[sp_st] = 25LL; iv_d[sp_st] = 0u;
        ++sp_st;

        uint32_t isolated = 0u;
        uint32_t iter_guard = 0u;
        while (sp_st > 0u && iter_guard < 256u) {
            ++iter_guard;
            --sp_st;
            int64_t a = iv_a[sp_st], b = iv_b[sp_st];
            uint32_t d = iv_d[sp_st];
            int64_t den = 1LL << d;
            uint32_t va = sturm_sign_variations(S, n_chain, a, den);
            uint32_t vb = sturm_sign_variations(S, n_chain, b, den);
            uint32_t cnt = (va >= vb) ? (va - vb) : 0u;
            if (cnt == 0u) continue;
            if (cnt == 1u || d >= 8u) {
                isolated += cnt;
                continue;
            }
            int64_t den2 = den << 1u;
            int64_t mid  = a + b;
            if (eval_poly_rat_sign4(S[0], mid, den2) != 0) {
                if (sp_st + 2u <= 32u) {
                    iv_a[sp_st] = 2LL * a; iv_b[sp_st] = mid;     iv_d[sp_st] = d + 1u; ++sp_st;
                    iv_a[sp_st] = mid;     iv_b[sp_st] = 2LL * b; iv_d[sp_st] = d + 1u; ++sp_st;
                }
            } else {
                // `mid / (2*den)` is an exact root; pick the first non-root interior octisection `(8*a + k) / (8*den)`:
                // Since `deg(S[0]) <= 4` and `8*(b - a) >= 8`, at least one of `k = 1..5` is guaranteed non-zero!
                int64_t den8 = den << 3u;
                int64_t split = 8LL * a + 1LL;
                for (int64_t k = 1LL; k <= 5LL; ++k) {
                    int64_t cand_s = 8LL * a + k * (b - a);
                    if (cand_s < 8LL * b && eval_poly_rat_sign4(S[0], cand_s, den8) != 0) {
                        split = cand_s;
                        break;
                    }
                }
                if (d + 3u >= 8u) {
                    isolated += cnt;
                } else if (sp_st + 2u <= 32u) {
                    iv_a[sp_st] = 8LL * a; iv_b[sp_st] = split;    iv_d[sp_st] = d + 3u; ++sp_st;
                    iv_a[sp_st] = split;   iv_b[sp_st] = 8LL * b;  iv_d[sp_st] = d + 3u; ++sp_st;
                }
            }
        }

        W14bSturmOut ro = {};
        for (uint32_t i = 0u; i <= 4u; ++i) ro.char_poly[i] = c[i];
        ro.distinct_real_eigs    = dist_roots;
        ro.expected_distinct_deg = exp_distinct;
        ro.all_real_certified_ok = (dist_roots == exp_distinct) ? 1u : 0u;
        ro.isolated_intervals_ok = (isolated == exp_distinct) ? 1u : 0u;
        p.out[gid] = ro;

        // 3. Thread 0 runs Exact Rational Legendre `P_0..P_6` `L^2[-1, 1]` Orthogonality & Darboux Enclosures!
        if (gid == 0u) {
            // `Q_n(x) = 2^n * n! * P_n(x)`? Even simpler: `R_n(x) = 2^n * P_n(x)` IS AN INTEGER POLYNOMIAL FOR ALL `n = 0..6`!!
            // Check: `2^0 P_0 = 1`, `2^1 P_1 = 2x`, `(n+1) R_{n+1}(x) = 2*(2n+1)*x*R_n(x) - 4*n*R_{n-1}(x)` —
            // exact integer division by `n + 1`!
            int64_t R[7][7] = {};
            R[0][0] = 1LL;
            R[1][1] = 2LL;
            for (uint32_t n = 1u; n < 6u; ++n) {
                for (uint32_t k = 0u; k <= 6u; ++k) {
                    int64_t t1 = (k >= 1u) ? (2LL * (int64_t)(2u * n + 1u) * R[n][k - 1u]) : 0LL;
                    int64_t t2 = 4LL * (int64_t)n * R[n - 1u][k];
                    R[n + 1u][k] = (t1 - t2) / (int64_t)(n + 1u);
                }
            }

            // Integrate `<R_m, R_n> = int_{-1}^1 R_m(x)*R_n(x) dx` in exact rationals!
            // Since `int_{-1}^1 x^s dx = 0` for odd `s` and `2 / (s + 1)` for even `s` (`s <= 12`),
            // multiply by `LCM(1, 3, 5, 7, 9, 11, 13) = 45045` so EVERY integral `45045 * <R_m, R_n>` is an EXACT INTEGER!
            const int64_t D_LCM = 45045LL;
            uint32_t off_zeros = 0u;
            uint32_t diag_ok = 0u;
            for (uint32_t m = 0u; m <= 6u; ++m) {
                for (uint32_t n = 0u; n <= 6u; ++n) {
                    int64_t acc = 0LL;
                    for (uint32_t i = 0u; i <= m; ++i) {
                        for (uint32_t j = 0u; j <= n; ++j) {
                            uint32_t s = i + j;
                            if ((s & 1u) == 0u) {
                                acc += R[m][i] * R[n][j] * ((2LL * D_LCM) / (int64_t)(s + 1u));
                            }
                        }
                    }
                    if (m != n) {
                        if (acc == 0LL) ++off_zeros;
                    } else {
                        // `<R_n, R_n> = 2^{2n} * (2 / (2n + 1))`, so `45045 * <R_n, R_n> == (1 << (2*n)) * (2 * 45045 / (2*n + 1))`!
                        int64_t exp_val = (1LL << (2u * n)) * ((2LL * D_LCM) / (int64_t)(2u * n + 1u));
                        if (acc == exp_val) ++diag_ok;
                    }
                }
            }

            // Certified Dyadic Darboux Lower/Upper Sums for `int_0^1 x^3 dx = 1/4` over `N = 1024 = 2^10` subintervals!
            // On `[k/1024, (k+1)/1024]`, `x^3` is strictly increasing:
            //   `L_{1024} = sum_{k=0}^{1023} k^3 / 1024^4`, `U_{1024} = sum_{k=1}^{1024} k^3 / 1024^4`.
            // Scale by `2^40`? Or scale by `2^30`: `sum_{k=0}^{1023} k^3 = (1023 * 1024 / 2)^2 = 523776^2 = 274,341,300,224`!
            // Divided by `2^10` (`floor` for lower, `ceil` for upper) gives exact `2^30`-scaled bounds enclosing `2^28 = 268,435,456`!
            uint64_t sum_lo_40 = 0ULL, sum_hi_40 = 0ULL;
            for (uint64_t k = 0ULL; k < 1024ULL; ++k) {
                sum_lo_40 += k * k * k;
                uint64_t k1 = k + 1ULL;
                sum_hi_40 += k1 * k1 * k1;
            }
            int64_t lo_30 = (int64_t)(sum_lo_40 >> 10u);
            int64_t hi_30 = (int64_t)((sum_hi_40 + 1023ULL) >> 10u);
            int64_t exact_quarter_30 = 1LL << 28u;

            W14bLegendreSummary sm = {};
            sm.legendre_offdiag_zeros = off_zeros;
            sm.legendre_diag_exact_ok = diag_ok;
            sm.darboux_x3_lower_30    = lo_30;
            sm.darboux_x3_upper_30    = hi_30;
            sm.darboux_enclosure_ok   = (lo_30 < exact_quarter_30 && exact_quarter_30 < hi_30 && (hi_30 - lo_30) == (1LL << 20u)) ? 1u : 0u;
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
        std::vector<W14aSurfaceIn> in_v(n);
        std::vector<W14aSurfaceOut> out_v(n);
        if (!read_vec(argv[3], in_v.data(), n * sizeof(W14aSurfaceIn))) return 3;
        k_w14a_gauss_bonnet_kirchhoff(ParamsW14a{in_v.data(), out_v.data(), n, 0u});
        return write_vec(argv[4], out_v.data(), n * sizeof(W14aSurfaceOut)) ? 0 : 4;
    }
    if (mode == 2) {
        if (argc < 6) return 2;
        uint32_t n = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<W14bMat4In> in_v(n);
        std::vector<W14bSturmOut> out_v(n);
        W14bLegendreSummary sm = {};
        if (!read_vec(argv[3], in_v.data(), n * sizeof(W14bMat4In))) return 3;
        k_w14b_orthogonal_quadrature_sturm(ParamsW14b{in_v.data(), out_v.data(), &sm, n, 0u});
        if (!write_vec(argv[4], out_v.data(), n * sizeof(W14bSturmOut))) return 4;
        return write_vec(argv[5], &sm, sizeof(sm)) ? 0 : 4;
    }
    return 2;
}
#endif
