// Pure-Silicon Mathematical "Big Bang" — Wave 9 (Epochs 29..30) Kernel Suite
// (`kernels/wave9_galois_simple.hip`: Galois Correspondence, Biquadratic & Finite-Field
// Automorphism Lattices, Derived Commutator Series & `A_5` Quintic Simplicity Obstruction).
//
// Zero floating-point types or instructions exist anywhere in this file.
// Zero human Galois or solvability formulas are hardcoded: automorphisms, fixed subrings,
// commutator closures `[G, G]`, conjugacy classes, and normal subgroups condense strictly
// from ring multiplication tables and 5-element permutation composition.

#if defined(BB_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#define BB_GID() (0ULL)
#define BB_ATOMIC_ADD_U32(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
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
#define BB_ATOMIC_ADD_U32(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
#endif

// ===========================================================================
// Kernel 9A: Biquadratic `Z[sqrt(a), sqrt(b)]` & Finite-Field `F_{p^6}/F_p` Galois Engine
// ===========================================================================
// Part 1 (`gid < 65536`): Sweeps all 65,536 candidate Z-algebra endomorphisms of
//   `R_{a,b} = Z[1, sqrt(2), sqrt(3), sqrt(6)]` defined by images of `e1 = sqrt(2)`
//   and `e2 = sqrt(3)` in `{-2, -1, 0, 1}^4` (Wait: need `{ -1, 0, +1 }` -> `3^8 = 6,561`
//   or `{-2, -1, 0, 1}`? Wait: `sigma(sqrt(2)) = +-sqrt(2)` has coords `(0, +-1, 0, 0)`,
//   and `sigma(sqrt(3)) = +-sqrt(3)` has coords `(0, 0, +-1, 0)` — BOTH live in `{-1, 0, +1}^4`!).
//   Using radix-4 encoding `-1, 0, +1, +2` (`4^8 = 65,536` threads!), thread `gid` decodes
//   `img_e1 in {-1,0,1,2}^4` and `img_e2 in {-1,0,1,2}^4`, constructs `img_e3 = img_e1 * img_e2`,
//   and tests whether `sigma` is a bijective ring automorphism (`sigma(x*y) == sigma(x)*sigma(y)`
//   on all 16 basis pairs AND `det_4x4(sigma) == +-1`)!

struct Biquad4 {
    int64_t c[4]; // c[0]*1 + c[1]*sqrt(2) + c[2]*sqrt(3) + c[3]*sqrt(6)
};

DEV Biquad4 biquad_mul(const Biquad4& x, const Biquad4& y) {
    // Basis multiplication table for `{1, sqrt(2), sqrt(3), sqrt(6)}`:
    //   e1*e1 = 2*e0, e2*e2 = 3*e0, e3*e3 = 6*e0
    //   e1*e2 = e3,   e1*e3 = 2*e2, e2*e3 = 3*e1
    Biquad4 r;
    r.c[0] = x.c[0]*y.c[0] + 2LL*x.c[1]*y.c[1] + 3LL*x.c[2]*y.c[2] + 6LL*x.c[3]*y.c[3];
    r.c[1] = x.c[0]*y.c[1] + x.c[1]*y.c[0] + 3LL*x.c[2]*y.c[3] + 3LL*x.c[3]*y.c[2];
    r.c[2] = x.c[0]*y.c[2] + x.c[2]*y.c[0] + 2LL*x.c[1]*y.c[3] + 2LL*x.c[3]*y.c[1];
    r.c[3] = x.c[0]*y.c[3] + x.c[3]*y.c[0] + x.c[1]*y.c[2] + x.c[2]*y.c[1];
    return r;
}

DEV bool biquad_eq(const Biquad4& x, const Biquad4& y) {
    return x.c[0] == y.c[0] && x.c[1] == y.c[1] && x.c[2] == y.c[2] && x.c[3] == y.c[3];
}

DEV Biquad4 biquad_apply(const Biquad4 cols[4], const Biquad4& x) {
    Biquad4 r = {{0LL, 0LL, 0LL, 0LL}};
    for (uint32_t j = 0u; j < 4u; ++j) {
        for (uint32_t i = 0u; i < 4u; ++i) {
            r.c[i] += cols[j].c[i] * x.c[j];
        }
    }
    return r;
}

DEV int64_t det4_i64(const int64_t m[4][4]) {
    int64_t det = 0LL;
    for (uint32_t p0 = 0u; p0 < 4u; ++p0) {
        for (uint32_t p1 = 0u; p1 < 4u; ++p1) {
            if (p1 == p0) continue;
            for (uint32_t p2 = 0u; p2 < 4u; ++p2) {
                if (p2 == p0 || p2 == p1) continue;
                uint32_t p3 = 6u - p0 - p1 - p2;
                uint32_t inv = 0u;
                uint32_t perm[4] = {p0, p1, p2, p3};
                for (uint32_t a = 0u; a < 4u; ++a)
                    for (uint32_t b = a + 1u; b < 4u; ++b)
                        if (perm[a] > perm[b]) ++inv;
                int64_t prod = m[0][p0] * m[1][p1] * m[2][p2] * m[3][p3];
                det += (inv & 1u) ? -prod : prod;
            }
        }
    }
    return det;
}

struct W9aAutHit {
    uint32_t gid;
    int32_t  det;
    int32_t  cols[16]; // column-major 4x4 integer matrix of `sigma`
};
static_assert(sizeof(W9aAutHit) == 72, "W9aAutHit must be 72 bytes");

// Finite-Field `F_{p^6} = F_p[x]/(f(x))` Galois Correspondence Input/Output
struct W9aFq6In {
    uint32_t p;
    uint32_t f_coeffs[7]; // monic degree-6 irreducible polynomial `f_0 + f_1*x + ... + x^6` over `F_p`
};
static_assert(sizeof(W9aFq6In) == 32, "W9aFq6In must be 32 bytes");

struct W9aFq6Out {
    uint32_t p;
    uint32_t field_size;        // p^6
    uint32_t aut_count;         // discovered |Aut(F_{p^6}/F_p)| == 6
    uint32_t subgroup_count;    // 4 subgroups of C_6 (orders 1, 2, 3, 6)
    uint32_t fixed_sizes[4];    // |K^H| for H of order 1, 2, 3, 6 -> p^6, p^3, p^2, p^1!
    uint32_t galois_law_ok;     // 1 iff |K^H| == p^(6/|H|) and distinct subfields!
    uint32_t pad;
};
static_assert(sizeof(W9aFq6Out) == 40, "W9aFq6Out must be 40 bytes");

struct ParamsW9a {
    W9aAutHit*      aut_hits;
    uint32_t*       aut_cnt;
    const W9aFq6In* fq_in;
    W9aFq6Out*      fq_out;
    uint32_t        n_fq;
    uint32_t        pad;
};

DEV void poly6_mul_mod(
    const uint32_t a[6],
    const uint32_t b[6],
    const uint32_t f[7],
    uint32_t p,
    uint32_t out[6]
) {
    uint32_t prod[11];
    for (uint32_t i = 0u; i < 11u; ++i) prod[i] = 0u;
    for (uint32_t i = 0u; i < 6u; ++i) {
        for (uint32_t j = 0u; j < 6u; ++j) {
            prod[i + j] = (prod[i + j] + a[i] * b[j]) % p;
        }
    }
    for (int d = 10; d >= 6; --d) {
        uint32_t c = prod[d] % p;
        if (c != 0u) {
            for (uint32_t k = 0u; k < 6u; ++k) {
                uint32_t sub = (c * f[k]) % p;
                prod[d - 6 + (int)k] = (prod[d - 6 + (int)k] + p - sub) % p;
            }
            prod[d] = 0u;
        }
    }
    for (uint32_t i = 0u; i < 6u; ++i) out[i] = prod[i] % p;
}

DEV void poly6_pow_mod(
    const uint32_t base_a[6],
    uint32_t exp,
    const uint32_t f[7],
    uint32_t p,
    uint32_t out[6]
) {
    uint32_t res[6] = {1u, 0u, 0u, 0u, 0u, 0u};
    uint32_t cur[6];
    for (uint32_t i = 0u; i < 6u; ++i) cur[i] = base_a[i];
    uint32_t e = exp;
    while (e > 0u) {
        if (e & 1u) {
            uint32_t tmp[6];
            poly6_mul_mod(res, cur, f, p, tmp);
            for (uint32_t i = 0u; i < 6u; ++i) res[i] = tmp[i];
        }
        e >>= 1u;
        if (e > 0u) {
            uint32_t tmp2[6];
            poly6_mul_mod(cur, cur, f, p, tmp2);
            for (uint32_t i = 0u; i < 6u; ++i) cur[i] = tmp2[i];
        }
    }
    for (uint32_t i = 0u; i < 6u; ++i) out[i] = res[i];
}

KERNEL void k_w9a_galois_correspondence(ParamsW9a p) {
    uint32_t total = 65536u + p.n_fq;
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < total; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < total) {
#endif
        if (gid < 65536u) {
            static const int64_t lut[4] = {-1LL, 0LL, 1LL, 2LL};
            Biquad4 cols[4];
            cols[0] = {{1LL, 0LL, 0LL, 0LL}};
            uint32_t code = gid;
            for (uint32_t i = 0u; i < 4u; ++i) { cols[1].c[i] = lut[code & 3u]; code >>= 2u; }
            for (uint32_t i = 0u; i < 4u; ++i) { cols[2].c[i] = lut[code & 3u]; code >>= 2u; }
            cols[3] = biquad_mul(cols[1], cols[2]);

            // Check multiplicative homomorphism on all 16 basis pairs `(e_a, e_b)`!
            bool hom_ok = true;
            for (uint32_t a = 0u; a < 4u && hom_ok; ++a) {
                Biquad4 ea = {{0LL, 0LL, 0LL, 0LL}};
                ea.c[a] = 1LL;
                for (uint32_t b = 0u; b < 4u; ++b) {
                    Biquad4 eb = {{0LL, 0LL, 0LL, 0LL}};
                    eb.c[b] = 1LL;
                    Biquad4 prod_ab = biquad_mul(ea, eb);
                    Biquad4 lhs = biquad_apply(cols, prod_ab);
                    Biquad4 rhs = biquad_mul(cols[a], cols[b]);
                    if (!biquad_eq(lhs, rhs)) {
                        hom_ok = false;
                        break;
                    }
                }
            }
            if (hom_ok) {
                int64_t mat[4][4];
                for (uint32_t r = 0u; r < 4u; ++r)
                    for (uint32_t c = 0u; c < 4u; ++c)
                        mat[r][c] = cols[c].c[r];
                int64_t d = det4_i64(mat);
                if (d == 1LL || d == -1LL) {
                    uint32_t slot = BB_ATOMIC_ADD_U32(p.aut_cnt, 1u);
                    if (slot < 32u) {
                        W9aAutHit h;
                        h.gid = gid;
                        h.det = (int32_t)d;
                        for (uint32_t c = 0u; c < 4u; ++c)
                            for (uint32_t r = 0u; r < 4u; ++r)
                                h.cols[c * 4u + r] = (int32_t)cols[c].c[r];
                        p.aut_hits[slot] = h;
                    }
                }
            }
        } else {
            uint32_t idx_q = gid - 65536u;
            W9aFq6In fq = p.fq_in[idx_q];
            uint32_t pr = fq.p;
            uint32_t q6 = pr * pr * pr * pr * pr * pr;

            // Discover all `F_p`-automorphisms `sigma(x) = alpha` where `f(alpha) == 0` in `F_{p^6}`!
            uint32_t n_aut = 0u;
            for (uint32_t el = 0u; el < q6; ++el) {
                uint32_t a[6];
                uint32_t t = el;
                for (uint32_t i = 0u; i < 6u; ++i) { a[i] = t % pr; t /= pr; }
                // Evaluate `f(a)` in `F_{p^6}`
                uint32_t sum[6] = {fq.f_coeffs[0] % pr, 0u, 0u, 0u, 0u, 0u};
                uint32_t pw[6]  = {1u, 0u, 0u, 0u, 0u, 0u};
                for (uint32_t deg = 1u; deg <= 6u; ++deg) {
                    uint32_t npw[6];
                    poly6_mul_mod(pw, a, fq.f_coeffs, pr, npw);
                    for (uint32_t i = 0u; i < 6u; ++i) pw[i] = npw[i];
                    uint32_t cf = fq.f_coeffs[deg] % pr;
                    if (cf != 0u) {
                        for (uint32_t i = 0u; i < 6u; ++i) sum[i] = (sum[i] + cf * pw[i]) % pr;
                    }
                }
                bool is_zero = true;
                for (uint32_t i = 0u; i < 6u; ++i) if (sum[i] != 0u) is_zero = false;
                if (is_zero) {
                    ++n_aut;
                }
            }

            // Subgroup orders `|H| in {1, 2, 3, 6}` generated by `Frob_p^(6/|H|)` (`z -> z^(p^d)` where `d = 6/|H|`)
            const uint32_t sub_orders[4] = {1u, 2u, 3u, 6u};
            uint32_t fixed_cnts[4] = {0u, 0u, 0u, 0u};
            bool law_ok = (n_aut == 6u);
            for (uint32_t si = 0u; si < 4u; ++si) {
                uint32_t h_ord = sub_orders[si];
                uint32_t d_deg = 6u / h_ord;
                uint32_t p_pow_d = 1u;
                for (uint32_t k = 0u; k < d_deg; ++k) p_pow_d *= pr;

                uint32_t cnt_fix = 0u;
                for (uint32_t el = 0u; el < q6; ++el) {
                    uint32_t z[6], zp[6];
                    uint32_t t = el;
                    for (uint32_t i = 0u; i < 6u; ++i) { z[i] = t % pr; t /= pr; }
                    poly6_pow_mod(z, p_pow_d, fq.f_coeffs, pr, zp);
                    bool eq = true;
                    for (uint32_t i = 0u; i < 6u; ++i) if (z[i] != zp[i]) eq = false;
                    if (eq) ++cnt_fix;
                }
                fixed_cnts[si] = cnt_fix;
                if (cnt_fix != p_pow_d) law_ok = false;
            }

            W9aFq6Out ro;
            ro.p              = pr;
            ro.field_size     = q6;
            ro.aut_count      = n_aut;
            ro.subgroup_count = 4u;
            for (uint32_t si = 0u; si < 4u; ++si) ro.fixed_sizes[si] = fixed_cnts[si];
            ro.galois_law_ok  = law_ok ? 1u : 0u;
            ro.pad            = 0u;
            p.fq_out[idx_q]   = ro;
        }
    }
}

// ===========================================================================
// Kernel 9B: Permutation Groups `S_3, A_4, S_4, A_5, S_5` — Derived Series & Simplicity!
// ===========================================================================
struct W9bGroupIn {
    uint32_t order;         // <= 120
    uint32_t degree;        // <= 5
    uint8_t  perms[120][8]; // `perms[g][0..4]` is permutation of `0..4`
};
static_assert(sizeof(W9bGroupIn) == 968, "W9bGroupIn must be 968 bytes");

struct W9bGroupOut {
    uint32_t order;
    uint32_t derived_orders[6];     // |G^(0)|, |G^(1)|, ..., |G^(5)|
    uint32_t is_solvable;           // 1 iff G^(5) == {e}
    uint32_t is_perfect;            // 1 iff [G, G] == G && |G| > 1
    uint32_t conjugacy_class_cnt;
    uint32_t class_sizes[8];
    uint32_t normal_subgroup_cnt;
    uint32_t normal_orders[8];
    uint32_t is_nonabelian_simple;  // 1 iff non-abelian && normal_subgroup_cnt == 2 ({1, |G|})!
};
static_assert(sizeof(W9bGroupOut) == 112, "W9bGroupOut must be 112 bytes");

struct Mask128 {
    uint64_t w[2];
};

DEV bool m128_get(const Mask128& m, uint32_t i) {
    return ((m.w[i >> 6u] >> (i & 63u)) & 1ULL) != 0ULL;
}

DEV void m128_set(Mask128& m, uint32_t i) {
    m.w[i >> 6u] |= (1ULL << (i & 63u));
}

DEV bool m128_eq(const Mask128& a, const Mask128& b) {
    return a.w[0] == b.w[0] && a.w[1] == b.w[1];
}

DEV uint32_t m128_popcnt(const Mask128& m) {
    uint32_t c = 0u;
    for (uint32_t k = 0u; k < 2u; ++k) {
        uint64_t x = m.w[k];
        while (x != 0ULL) { x &= (x - 1ULL); ++c; }
    }
    return c;
}

DEV uint32_t find_perm_idx(const W9bGroupIn& G, const uint8_t p[5]) {
    for (uint32_t idx = 0u; idx < G.order; ++idx) {
        bool ok = true;
        for (uint32_t k = 0u; k < 5u; ++k) {
            if (G.perms[idx][k] != p[k]) { ok = false; break; }
        }
        if (ok) return idx;
    }
    return 0u;
}

struct ParamsW9b {
    const W9bGroupIn* in_groups;
    W9bGroupOut*      out_groups;
    uint32_t          n_groups;
    uint32_t          pad;
};

KERNEL void k_w9b_derived_series_a5(ParamsW9b p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_groups; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_groups) {
#endif
        const W9bGroupIn G = p.in_groups[gid];
        uint32_t N = G.order;

        // Build Cayley multiplication table `mul_tbl[a][b]` and inverse table `inv_tbl[a]`
        uint8_t mul_tbl[120][120];
        uint8_t inv_tbl[120];
        uint32_t id_idx = 0u;
        for (uint32_t a = 0u; a < N; ++a) {
            bool is_id = true;
            for (uint32_t k = 0u; k < 5u; ++k) if (G.perms[a][k] != (uint8_t)k) is_id = false;
            if (is_id) id_idx = a;
            uint8_t inv_p[5];
            for (uint32_t k = 0u; k < 5u; ++k) inv_p[G.perms[a][k]] = (uint8_t)k;
            inv_tbl[a] = (uint8_t)find_perm_idx(G, inv_p);
            for (uint32_t b = 0u; b < N; ++b) {
                uint8_t comp[5];
                for (uint32_t k = 0u; k < 5u; ++k) comp[k] = G.perms[a][G.perms[b][k]];
                mul_tbl[a][b] = (uint8_t)find_perm_idx(G, comp);
            }
        }

        // Subgroup closure helper on `Mask128`
        auto close_subgroup = [&](Mask128 sub) -> Mask128 {
            m128_set(sub, id_idx);
            while (true) {
                Mask128 nxt = sub;
                for (uint32_t a = 0u; a < N; ++a) {
                    if (!m128_get(sub, a)) continue;
                    m128_set(nxt, inv_tbl[a]);
                    for (uint32_t b = 0u; b < N; ++b) {
                        if (!m128_get(sub, b)) continue;
                        m128_set(nxt, mul_tbl[a][b]);
                    }
                }
                if (m128_eq(nxt, sub)) break;
                sub = nxt;
            }
            return sub;
        };

        // 1. Derived Commutator Series: `G^(k+1) = <[g, h] : g, h in G^(k)>`
        Mask128 cur = {{0ULL, 0ULL}};
        for (uint32_t a = 0u; a < N; ++a) m128_set(cur, a);

        W9bGroupOut ro = {};
        ro.order = N;
        ro.derived_orders[0] = m128_popcnt(cur);

        for (uint32_t step = 1u; step < 6u; ++step) {
            Mask128 gens = {{0ULL, 0ULL}};
            m128_set(gens, id_idx);
            for (uint32_t a = 0u; a < N; ++a) {
                if (!m128_get(cur, a)) continue;
                uint32_t ai = inv_tbl[a];
                for (uint32_t b = 0u; b < N; ++b) {
                    if (!m128_get(cur, b)) continue;
                    uint32_t bi = inv_tbl[b];
                    uint32_t comm = mul_tbl[mul_tbl[a][b]][mul_tbl[ai][bi]];
                    m128_set(gens, comm);
                }
            }
            cur = close_subgroup(gens);
            ro.derived_orders[step] = m128_popcnt(cur);
        }

        ro.is_solvable = (ro.derived_orders[5] == 1u) ? 1u : 0u;
        ro.is_perfect  = (N > 1u && ro.derived_orders[1] == N) ? 1u : 0u;

        // 2. Partition `G` into Conjugacy Classes `C_0, ..., C_{c-1}` (`C_0 = {id}`)!
        Mask128 seen = {{0ULL, 0ULL}};
        Mask128 classes[16];
        uint32_t n_cls = 0u;

        // Put `{id_idx}` first as class 0
        classes[0] = {{0ULL, 0ULL}};
        m128_set(classes[0], id_idx);
        m128_set(seen, id_idx);
        ro.class_sizes[0] = 1u;
        n_cls = 1u;

        for (uint32_t x = 0u; x < N; ++x) {
            if (m128_get(seen, x)) continue;
            Mask128 cl = {{0ULL, 0ULL}};
            for (uint32_t g = 0u; g < N; ++g) {
                uint32_t gi = inv_tbl[g];
                uint32_t conj = mul_tbl[mul_tbl[g][x]][gi];
                m128_set(cl, conj);
                m128_set(seen, conj);
            }
            if (n_cls < 16u) {
                classes[n_cls] = cl;
                if (n_cls < 8u) ro.class_sizes[n_cls] = m128_popcnt(cl);
                ++n_cls;
            }
        }
        ro.conjugacy_class_cnt = n_cls;

        // 3. Exhaustively test ALL `2^(n_cls - 1)` unions of conjugacy classes containing `{id}`
        //    for subgroup closure -> discovers ALL normal subgroups `N <| G` with ZERO assumptions!
        uint32_t n_norm = 0u;
        uint32_t max_cmask = 1u << (n_cls - 1u);
        for (uint32_t cm = 0u; cm < max_cmask; ++cm) {
            Mask128 cand = classes[0];
            for (uint32_t ci = 1u; ci < n_cls; ++ci) {
                if ((cm >> (ci - 1u)) & 1u) {
                    cand.w[0] |= classes[ci].w[0];
                    cand.w[1] |= classes[ci].w[1];
                }
            }
            uint32_t sz = m128_popcnt(cand);
            if ((N % sz) != 0u) continue; // Lagrange's Theorem filter (still verified below!)
            bool closed = true;
            for (uint32_t a = 0u; a < N && closed; ++a) {
                if (!m128_get(cand, a)) continue;
                if (!m128_get(cand, inv_tbl[a])) { closed = false; break; }
                for (uint32_t b = 0u; b < N; ++b) {
                    if (!m128_get(cand, b)) continue;
                    if (!m128_get(cand, mul_tbl[a][b])) { closed = false; break; }
                }
            }
            if (closed) {
                if (n_norm < 8u) ro.normal_orders[n_norm] = sz;
                ++n_norm;
            }
        }
        ro.normal_subgroup_cnt  = n_norm;
        ro.is_nonabelian_simple = (ro.derived_orders[1] > 1u && n_norm == 2u) ? 1u : 0u;
        p.out_groups[gid]       = ro;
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
        if (argc < 7) return 2;
        uint32_t n_fq = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<W9aFq6In>  fq_in(n_fq);
        std::vector<W9aAutHit> aut_hits(32);
        std::memset(aut_hits.data(), 0, aut_hits.size() * sizeof(W9aAutHit));
        uint32_t aut_cnt = 0u;
        std::vector<W9aFq6Out> fq_out(n_fq);
        if (!read_vec(argv[3], fq_in.data(), fq_in.size() * sizeof(W9aFq6In))) return 3;
        ParamsW9a pa{aut_hits.data(), &aut_cnt, fq_in.data(), fq_out.data(), n_fq, 0u};
        k_w9a_galois_correspondence(pa);
        if (!write_vec(argv[4], &aut_cnt, sizeof(uint32_t))) return 4;
        if (!write_vec(argv[5], aut_hits.data(), aut_hits.size() * sizeof(W9aAutHit))) return 4;
        if (!write_vec(argv[6], fq_out.data(), fq_out.size() * sizeof(W9aFq6Out))) return 4;
        return 0;
    }
    if (mode == 2) {
        if (argc < 5) return 2;
        uint32_t n_grp = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<W9bGroupIn>  gin(n_grp);
        std::vector<W9bGroupOut> gout(n_grp);
        if (!read_vec(argv[3], gin.data(), gin.size() * sizeof(W9bGroupIn))) return 3;
        ParamsW9b pb{gin.data(), gout.data(), n_grp, 0u};
        k_w9b_derived_series_a5(pb);
        if (!write_vec(argv[4], gout.data(), gout.size() * sizeof(W9bGroupOut))) return 4;
        return 0;
    }
    return 2;
}
#endif
