// Pure-Silicon Mathematical "Big Bang" — Wave 13 (Epochs 45..46) Kernel Suite
// (`kernels/wave13_grobner_tropical.hip`: Multivariate Buchberger Grobner Bases,
// Hilbert Weak Nullstellensatz Infeasibility Certificates, Bezout Staircase
// Invariance, Tropical `(min, +)` Karp Cycle-Mean Duality & Newton Polygons).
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
// Kernel 13A: Exact Multivariate Buchberger Grobner Bases over `F_p[x, y]`
//   Monomials `x^a y^b` with `a + b <= 6` (`28` monomials!), supporting both
//   `LEX` (`x > y`) and `GREVLEX` (`a + b` first, then smaller `b` = larger `a`).
// ===========================================================================
static constexpr uint32_t W13_MAX_DEG = 6u;
static constexpr uint32_t W13_N_MON   = 28u; // (6+1)*(6+2)/2 = 28
static constexpr uint32_t W13_MAX_BASIS = 12u;

struct Poly2D {
    uint32_t c[W13_N_MON];
};

struct W13aIdealIn {
    uint32_t p;
    uint32_t n_gens;
    uint32_t expected_kind; // 0 = inconsistent (`1 in I`), 1 = consistent Bezout `(d1 * d2)`
    uint32_t expected_dim;  // `0` if `1 in I`, else `d1 * d2`
    Poly2D   gens[3];       // up to 3 generators of degree <= 3
};
static_assert(sizeof(W13aIdealIn) == 352, "W13aIdealIn must be 352 bytes");

struct W13aIdealOut {
    uint32_t lex_gb_size;
    uint32_t grevlex_gb_size;
    uint32_t lex_staircase_dim;
    uint32_t grevlex_staircase_dim;
    uint32_t unit_in_ideal_lex;
    uint32_t unit_in_ideal_grevlex;
    uint32_t fp_point_count;
    uint32_t exact_match_ok;
};
static_assert(sizeof(W13aIdealOut) == 32, "W13aIdealOut must be 32 bytes");

DEV void mon_to_ab(uint32_t idx, uint32_t& a, uint32_t& b) {
    // Enumerate by total degree `d = 0..6`, and within `d`, `a = 0..d`, `b = d - a`:
    uint32_t d = 0u;
    uint32_t rem = idx;
    while (rem > d) {
        rem -= (d + 1u);
        ++d;
    }
    a = rem;
    b = d - rem;
}

DEV int32_t ab_to_mon(uint32_t a, uint32_t b) {
    uint32_t d = a + b;
    if (d > W13_MAX_DEG) return -1;
    return (int32_t)((d * (d + 1u)) / 2u + a);
}

DEV bool mon_gt(uint32_t m1, uint32_t m2, uint32_t order_mode) {
    if (m1 == m2) return false;
    uint32_t a1, b1, a2, b2;
    mon_to_ab(m1, a1, b1);
    mon_to_ab(m2, a2, b2);
    if (order_mode == 0u) {
        // LEX (`x > y`)
        if (a1 != a2) return a1 > a2;
        return b1 > b2;
    }
    // GREVLEX (`a+b` larger first; tie-break smaller `b`, i.e. larger `a`)
    uint32_t d1 = a1 + b1, d2 = a2 + b2;
    if (d1 != d2) return d1 > d2;
    return b1 < b2;
}

DEV uint32_t inv_mod_p(uint32_t a, uint32_t p) {
    a %= p;
    uint32_t r = 1u, e = p - 2u;
    while (e != 0u) {
        if (e & 1u) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1u;
    }
    return r;
}

DEV int32_t poly_lead_mon(const Poly2D& f, uint32_t order_mode) {
    int32_t best = -1;
    for (uint32_t m = 0u; m < W13_N_MON; ++m) {
        if (f.c[m] != 0u) {
            if (best < 0 || mon_gt(m, (uint32_t)best, order_mode)) {
                best = (int32_t)m;
            }
        }
    }
    return best;
}

DEV void poly_make_monic(Poly2D& f, uint32_t p, uint32_t order_mode) {
    int32_t lm = poly_lead_mon(f, order_mode);
    if (lm < 0) return;
    uint32_t inv_lc = inv_mod_p(f.c[lm], p);
    for (uint32_t m = 0u; m < W13_N_MON; ++m) {
        f.c[m] = (f.c[m] * inv_lc) % p;
    }
}

// Full multivariate division remainder `rem = reduce(f, basis)`
DEV Poly2D poly_reduce_full(Poly2D f, const Poly2D* basis, uint32_t nb, uint32_t p, uint32_t order_mode) {
    Poly2D rem = {};
    for (uint32_t guard = 0u; guard < 64u; ++guard) {
        int32_t lm_f = poly_lead_mon(f, order_mode);
        if (lm_f < 0) break;
        uint32_t af, bf;
        mon_to_ab((uint32_t)lm_f, af, bf);

        bool divided = false;
        for (uint32_t i = 0u; i < nb; ++i) {
            int32_t lm_g = poly_lead_mon(basis[i], order_mode);
            if (lm_g < 0) continue;
            uint32_t ag, bg;
            mon_to_ab((uint32_t)lm_g, ag, bg);
            if (ag <= af && bg <= bf) {
                uint32_t da = af - ag, db = bf - bg;
                uint32_t scale = (f.c[lm_f] * inv_mod_p(basis[i].c[lm_g], p)) % p;
                for (uint32_t m = 0u; m < W13_N_MON; ++m) {
                    if (basis[i].c[m] == 0u) continue;
                    uint32_t am, bm;
                    mon_to_ab(m, am, bm);
                    int32_t dst = ab_to_mon(am + da, bm + db);
                    if (dst >= 0) {
                        uint32_t sub = (scale * basis[i].c[m]) % p;
                        f.c[dst] = (f.c[dst] + p - sub) % p;
                    }
                }
                divided = true;
                break;
            }
        }
        if (!divided) {
            rem.c[lm_f] = (rem.c[lm_f] + f.c[lm_f]) % p;
            f.c[lm_f] = 0u;
        }
    }
    return rem;
}

// Buchberger + inter-reduction returning Reduced Grobner Basis size & staircase dimension
DEV void run_buchberger_2d(
    const W13aIdealIn& in,
    uint32_t order_mode,
    uint32_t& out_gb_sz,
    uint32_t& out_stair_dim,
    uint32_t& out_unit_in_ideal
) {
    Poly2D B[W13_MAX_BASIS] = {};
    uint32_t nb = 0u;
    for (uint32_t i = 0u; i < in.n_gens && nb < W13_MAX_BASIS; ++i) {
        Poly2D g = poly_reduce_full(in.gens[i], B, nb, in.p, order_mode);
        if (poly_lead_mon(g, order_mode) >= 0) {
            poly_make_monic(g, in.p, order_mode);
            B[nb++] = g;
        }
    }

    bool changed = true;
    uint32_t rounds = 0u;
    while (changed && rounds < 24u && nb < W13_MAX_BASIS) {
        changed = false;
        ++rounds;
        uint32_t cur_nb = nb;
        for (uint32_t i = 0u; i < cur_nb && nb < W13_MAX_BASIS; ++i) {
            int32_t lmi = poly_lead_mon(B[i], order_mode);
            if (lmi == 0) {
                // `1` is already in `B`!
                B[0] = Poly2D{};
                B[0].c[0] = 1u;
                nb = 1u;
                changed = false;
                break;
            }
            if (lmi < 0) continue;
            uint32_t ai, bi;
            mon_to_ab((uint32_t)lmi, ai, bi);

            for (uint32_t j = i + 1u; j < cur_nb && nb < W13_MAX_BASIS; ++j) {
                int32_t lmj = poly_lead_mon(B[j], order_mode);
                if (lmj < 0) continue;
                uint32_t aj, bj;
                mon_to_ab((uint32_t)lmj, aj, bj);

                uint32_t la = (ai > aj) ? ai : aj;
                uint32_t lb = (bi > bj) ? bi : bj;
                if (la + lb > W13_MAX_DEG) continue;

                // S-polynomial `S(B[i], B[j])` (both monic!)
                Poly2D sp = {};
                uint32_t dai = la - ai, dbi = lb - bi;
                uint32_t daj = la - aj, dbj = lb - bj;
                for (uint32_t m = 0u; m < W13_N_MON; ++m) {
                    uint32_t am, bm;
                    mon_to_ab(m, am, bm);
                    if (B[i].c[m] != 0u) {
                        int32_t dst = ab_to_mon(am + dai, bm + dbi);
                        if (dst >= 0) sp.c[dst] = (sp.c[dst] + B[i].c[m]) % in.p;
                    }
                    if (B[j].c[m] != 0u) {
                        int32_t dst = ab_to_mon(am + daj, bm + dbj);
                        if (dst >= 0) sp.c[dst] = (sp.c[dst] + in.p - B[j].c[m]) % in.p;
                    }
                }

                Poly2D rem = poly_reduce_full(sp, B, nb, in.p, order_mode);
                int32_t lmr = poly_lead_mon(rem, order_mode);
                if (lmr >= 0) {
                    poly_make_monic(rem, in.p, order_mode);
                    if (lmr == 0) {
                        B[0] = Poly2D{};
                        B[0].c[0] = 1u;
                        nb = 1u;
                        changed = false;
                        break;
                    }
                    B[nb++] = rem;
                    changed = true;
                }
            }
        }
    }

    // Minimal + Reduced Grobner Basis cleanup
    Poly2D R[W13_MAX_BASIS] = {};
    uint32_t nr = 0u;
    for (uint32_t i = 0u; i < nb; ++i) {
        int32_t lmi = poly_lead_mon(B[i], order_mode);
        if (lmi < 0) continue;
        uint32_t ai, bi;
        mon_to_ab((uint32_t)lmi, ai, bi);
        bool redundant = false;
        for (uint32_t j = 0u; j < nb; ++j) {
            if (i == j) continue;
            int32_t lmj = poly_lead_mon(B[j], order_mode);
            if (lmj < 0) continue;
            uint32_t aj, bj;
            mon_to_ab((uint32_t)lmj, aj, bj);
            if (aj <= ai && bj <= bi && (aj < ai || bj < bi || j < i)) {
                redundant = true;
                break;
            }
        }
        if (!redundant) R[nr++] = B[i];
    }

    for (uint32_t i = 0u; i < nr; ++i) {
        Poly2D others[W13_MAX_BASIS] = {};
        uint32_t no = 0u;
        for (uint32_t j = 0u; j < nr; ++j) {
            if (j != i) others[no++] = R[j];
        }
        R[i] = poly_reduce_full(R[i], others, no, in.p, order_mode);
        poly_make_monic(R[i], in.p, order_mode);
    }

    out_gb_sz = nr;
    out_unit_in_ideal = (nr == 1u && poly_lead_mon(R[0], order_mode) == 0) ? 1u : 0u;

    // Staircase dimension: count monomials `(a, b)` in `[0..6]^2` not divisible by any `LM(R[i])`
    uint32_t stair = 0u;
    for (uint32_t a = 0u; a <= 6u; ++a) {
        for (uint32_t b = 0u; b <= 6u; ++b) {
            bool div_any = false;
            for (uint32_t i = 0u; i < nr; ++i) {
                int32_t lmi = poly_lead_mon(R[i], order_mode);
                if (lmi < 0) continue;
                uint32_t ai, bi;
                mon_to_ab((uint32_t)lmi, ai, bi);
                if (ai <= a && bi <= b) { div_any = true; break; }
            }
            if (!div_any) ++stair;
        }
    }
    out_stair_dim = stair;
}

struct ParamsW13a {
    const W13aIdealIn* ideals;
    W13aIdealOut*      out;
    uint32_t           n_ideals;
    uint32_t           pad;
};

KERNEL void k_w13a_buchberger_nullstellensatz(ParamsW13a p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_ideals; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_ideals) {
#endif
        const W13aIdealIn in = p.ideals[gid];
        uint32_t lex_sz = 0u, lex_dim = 0u, lex_u = 0u;
        uint32_t grv_sz = 0u, grv_dim = 0u, grv_u = 0u;
        run_buchberger_2d(in, 0u, lex_sz, lex_dim, lex_u);
        run_buchberger_2d(in, 1u, grv_sz, grv_dim, grv_u);

        // Count `F_p x F_p` affine roots directly
        uint32_t fp_pts = 0u;
        for (uint32_t x = 0u; x < in.p; ++x) {
            for (uint32_t y = 0u; y < in.p; ++y) {
                bool all_zero = true;
                for (uint32_t g = 0u; g < in.n_gens; ++g) {
                    uint32_t val = 0u;
                    for (uint32_t m = 0u; m < W13_N_MON; ++m) {
                        uint32_t cf = in.gens[g].c[m];
                        if (cf == 0u) continue;
                        uint32_t a, b;
                        mon_to_ab(m, a, b);
                        uint32_t px = 1u, py = 1u;
                        for (uint32_t k = 0u; k < a; ++k) px = (px * x) % in.p;
                        for (uint32_t k = 0u; k < b; ++k) py = (py * y) % in.p;
                        val = (val + cf * ((px * py) % in.p)) % in.p;
                    }
                    if (val != 0u) { all_zero = false; break; }
                }
                if (all_zero) ++fp_pts;
            }
        }

        bool ok = (lex_dim == grv_dim) && (lex_u == grv_u);
        if (in.expected_kind == 0u) {
            ok = ok && (lex_u == 1u) && (lex_dim == 0u) && (fp_pts == 0u);
        } else {
            ok = ok && (lex_u == 0u) && (lex_dim == in.expected_dim);
        }

        W13aIdealOut ro;
        ro.lex_gb_size           = lex_sz;
        ro.grevlex_gb_size       = grv_sz;
        ro.lex_staircase_dim     = lex_dim;
        ro.grevlex_staircase_dim = grv_dim;
        ro.unit_in_ideal_lex     = lex_u;
        ro.unit_in_ideal_grevlex = grv_u;
        ro.fp_point_count        = fp_pts;
        ro.exact_match_ok        = ok ? 1u : 0u;
        p.out[gid] = ro;
    }
}

// ===========================================================================
// Kernel 13B: Tropical `(min, +)` Karp Cycle-Mean Duality (`1,024` graphs) &
// Kapranov Tropical Root == Newton Polygon Slope Bijection (`1,024` polys)!
// ===========================================================================
static constexpr int32_t TROP_INF = 1000000000;
static constexpr uint32_t W13_N_V = 6u;

struct W13bTropIn {
    int32_t adj[W13_N_V * W13_N_V]; // 6x6 directed edge weights (`TROP_INF` = absent)
    int32_t poly_c[7];              // degree-6 tropical polynomial `min_{0<=i<=6}(c_i + i*t)`
    int32_t pad;
};
static_assert(sizeof(W13bTropIn) == 176, "W13bTropIn must be 176 bytes");

struct W13bTropOut {
    int32_t  karp_num;             // reduced exact numerator of min cycle mean
    int32_t  karp_den;             // reduced exact denominator (`1..6`)
    uint32_t semiring_laws_ok;     // tropical assoc + distrib verified
    uint32_t karp_duality_ok;      // Karp formula == exhaustive elementary cycle minimum!
    uint32_t newton_hull_edges;    // number of lower-convex-hull segments
    uint32_t trop_multiplicity_sum;// sum of tropical root multiplicities (`== 6`)
    uint32_t kapranov_bijection_ok;// tropical corner locus == negated Newton polygon slopes!
    uint32_t pad;
};
static_assert(sizeof(W13bTropOut) == 32, "W13bTropOut must be 32 bytes");

DEV int32_t gcd_i32_pos(int32_t a, int32_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) { int32_t r = a % b; a = b; b = r; }
    return (a == 0) ? 1 : a;
}

DEV void trop_matmul(const int32_t* A, const int32_t* B, int32_t* C) {
    for (uint32_t i = 0u; i < W13_N_V; ++i) {
        for (uint32_t j = 0u; j < W13_N_V; ++j) {
            int32_t best = TROP_INF;
            for (uint32_t k = 0u; k < W13_N_V; ++k) {
                int32_t a = A[i * W13_N_V + k];
                int32_t b = B[k * W13_N_V + j];
                if (a < TROP_INF && b < TROP_INF) {
                    int32_t s = a + b;
                    if (s < best) best = s;
                }
            }
            C[i * W13_N_V + j] = best;
        }
    }
}

struct ParamsW13b {
    const W13bTropIn* items;
    W13bTropOut*      out;
    uint32_t          n_items;
    uint32_t          pad;
};

KERNEL void k_w13b_tropical_minplus_newton(ParamsW13b p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_items; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_items) {
#endif
        const W13bTropIn in = p.items[gid];

        // 1. Tropical matrix powers `P[0] = I_trop`, `P[k] = A^{\odot k}` (`k = 1..6`)
        int32_t P[7][36];
        for (uint32_t i = 0u; i < W13_N_V; ++i) {
            for (uint32_t j = 0u; j < W13_N_V; ++j) {
                P[0][i * W13_N_V + j] = (i == j) ? 0 : TROP_INF;
                P[1][i * W13_N_V + j] = in.adj[i * W13_N_V + j];
            }
        }
        for (uint32_t k = 2u; k <= W13_N_V; ++k) {
            trop_matmul(P[k - 1u], P[1], P[k]);
        }

        // Verify `(A * A) * A == A * (A * A)` and `A * (I (+) A) == A (+) A^2`
        int32_t A2_A[36], A_A2[36], IpA[36], L_dist[36];
        trop_matmul(P[2], P[1], A2_A);
        trop_matmul(P[1], P[2], A_A2);
        for (uint32_t idx = 0u; idx < 36u; ++idx) {
            IpA[idx] = (P[0][idx] < P[1][idx]) ? P[0][idx] : P[1][idx];
        }
        trop_matmul(P[1], IpA, L_dist);

        bool semi_ok = true;
        for (uint32_t idx = 0u; idx < 36u; ++idx) {
            int32_t r_dist = (P[1][idx] < P[2][idx]) ? P[1][idx] : P[2][idx];
            if (A2_A[idx] != A_A2[idx] || L_dist[idx] != r_dist) {
                semi_ok = false; break;
            }
        }

        // 2. Karp's Minimum Cycle Mean Formula (`min_v max_{0<=k<6} (P[6][v,v] - P[k][v,v]) / (6 - k)`?
        //    Wait: Karp's theorem is `min_v max_{0<=k<n} (d_n(s, v) - d_k(s, v)) / (n - k)` from a source `s`
        //    that can reach all vertices! Since our `6x6` graphs are strongly connected (`adj[i,j] < TROP_INF`),
        //    `d_m(0, v) = P[m][0, v]` is finite for ALL `(m, v)`!)
        bool has_karp = false;
        int32_t k_num = 0, k_den = 1;
        for (uint32_t v = 0u; v < W13_N_V; ++v) {
            if (P[W13_N_V][0u * W13_N_V + v] >= TROP_INF) continue;
            bool has_mx = false;
            int32_t mx_n = 0, mx_d = 1;
            for (uint32_t k = 0u; k < W13_N_V; ++k) {
                int32_t d_k = P[k][0u * W13_N_V + v];
                if (d_k >= TROP_INF) continue;
                int32_t cn = P[W13_N_V][0u * W13_N_V + v] - d_k;
                int32_t cd = (int32_t)(W13_N_V - k);
                if (!has_mx || (int64_t)cn * (int64_t)mx_d > (int64_t)mx_n * (int64_t)cd) {
                    has_mx = true; mx_n = cn; mx_d = cd;
                }
            }
            if (has_mx) {
                if (!has_karp || (int64_t)mx_n * (int64_t)k_den < (int64_t)k_num * (int64_t)mx_d) {
                    has_karp = true; k_num = mx_n; k_den = mx_d;
                }
            }
        }
        int32_t gk = gcd_i32_pos(k_num, k_den);
        k_num /= gk; k_den /= gk;

        // Independent exact minimum over ALL directed cycles of length `1..6`!
        bool has_cyc = false;
        int32_t c_num = 0, c_den = 1;
        for (uint32_t L = 1u; L <= W13_N_V; ++L) {
            for (uint32_t v = 0u; v < W13_N_V; ++v) {
                int32_t w_loop = P[L][v * W13_N_V + v];
                if (w_loop >= TROP_INF) continue;
                int32_t ld = (int32_t)L;
                if (!has_cyc || (int64_t)w_loop * (int64_t)c_den < (int64_t)c_num * (int64_t)ld) {
                    has_cyc = true; c_num = w_loop; c_den = ld;
                }
            }
        }
        int32_t gc = gcd_i32_pos(c_num, c_den);
        c_num /= gc; c_den /= gc;

        bool karp_ok = has_karp && has_cyc && (k_num == c_num) && (k_den == c_den);

        // 3. Lower Convex Hull (Newton Polygon) of `{(i, poly_c[i]) : i = 0..6}` vs Tropical Corner Roots!
        uint32_t hull[7];
        uint32_t nh = 0u;
        for (uint32_t i = 0u; i <= 6u; ++i) {
            while (nh >= 2u) {
                uint32_t i1 = hull[nh - 2u], i2 = hull[nh - 1u];
                int64_t lhs = (int64_t)(in.poly_c[i2] - in.poly_c[i1]) * (int64_t)(i - i2);
                int64_t rhs = (int64_t)(in.poly_c[i]  - in.poly_c[i2]) * (int64_t)(i2 - i1);
                // Keep strict lower hull vertices (remove collinear interior or above-line vertices!)
                if (lhs >= rhs) --nh;
                else break;
            }
            hull[nh++] = i;
        }

        uint32_t mult_sum = 0u;
        bool kap_ok = (nh >= 2u && hull[0] == 0u && hull[nh - 1u] == 6u);
        for (uint32_t e = 0u; e + 1u < nh && kap_ok; ++e) {
            uint32_t i1 = hull[e], i2 = hull[e + 1u];
            uint32_t mult = i2 - i1;
            mult_sum += mult;
            // Candidate tropical root `t = -(c_{i2} - c_{i1}) / (i2 - i1) = p_num / p_den`:
            int64_t p_num = -(int64_t)(in.poly_c[i2] - in.poly_c[i1]);
            int64_t p_den = (int64_t)mult;
            // Verify `c_k * p_den + k * p_num` achieves its minimum at `i1` and `i2` (tropical bend locus!),
            // and that leftmost argmin is `i1` and rightmost argmin is `i2` (exact multiplicity = `i2 - i1`!)
            int64_t min_val = (int64_t)in.poly_c[i1] * p_den + (int64_t)i1 * p_num;
            uint32_t left_am = 7u, right_am = 0u;
            for (uint32_t k = 0u; k <= 6u; ++k) {
                int64_t vk = (int64_t)in.poly_c[k] * p_den + (int64_t)k * p_num;
                if (vk < min_val) { kap_ok = false; break; }
                if (vk == min_val) {
                    if (k < left_am) left_am = k;
                    if (k > right_am) right_am = k;
                }
            }
            if (left_am != i1 || right_am != i2) kap_ok = false;
        }
        kap_ok = kap_ok && (mult_sum == 6u);

        W13bTropOut ro = {};
        ro.karp_num              = k_num;
        ro.karp_den              = k_den;
        ro.semiring_laws_ok      = semi_ok ? 1u : 0u;
        ro.karp_duality_ok       = karp_ok ? 1u : 0u;
        ro.newton_hull_edges     = (nh >= 1u) ? (nh - 1u) : 0u;
        ro.trop_multiplicity_sum = mult_sum;
        ro.kapranov_bijection_ok = kap_ok ? 1u : 0u;
        p.out[gid] = ro;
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
        std::vector<W13aIdealIn> in_v(n);
        std::vector<W13aIdealOut> out_v(n);
        if (!read_vec(argv[3], in_v.data(), n * sizeof(W13aIdealIn))) return 3;
        k_w13a_buchberger_nullstellensatz(ParamsW13a{in_v.data(), out_v.data(), n, 0u});
        return write_vec(argv[4], out_v.data(), n * sizeof(W13aIdealOut)) ? 0 : 4;
    }
    if (mode == 2) {
        if (argc < 5) return 2;
        uint32_t n = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<W13bTropIn> in_v(n);
        std::vector<W13bTropOut> out_v(n);
        if (!read_vec(argv[3], in_v.data(), n * sizeof(W13bTropIn))) return 3;
        k_w13b_tropical_minplus_newton(ParamsW13b{in_v.data(), out_v.data(), n, 0u});
        return write_vec(argv[4], out_v.data(), n * sizeof(W13bTropOut)) ? 0 : 4;
    }
    return 2;
}
#endif
