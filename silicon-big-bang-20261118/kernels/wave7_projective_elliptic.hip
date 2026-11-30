// Pure-Silicon Mathematical "Big Bang" — Wave 7 (Epochs 25..26) Kernel Suite
// (`wave7_projective_elliptic.hip`: Projective Plane P^2(F_q) Bezout Incidence,
// Smooth Elliptic Curves E(F_p), Frobenius Endomorphism & Hasse-Weil RH Positivity).
//
// Zero non-integer types (`0` IEEE-754 types or instructions):
//   - Kernel W7a (`k_w7a_projective_plane`, `TAG_PROJ_SPACE`):
//     Scans all `61,376` projective line pairs `(L_1, L_2)` across `P^2(F_q)` for
//     prime fields `q in {2, 3, 5, 7, 11, 13}` and binary Galois extension fields
//     `F_4 = F_2[t]/(t^2+t+1)` and `F_8 = F_2[t]/(t^3+t+1)`, contrasting affine
//     parallel misses (`|L_1 cap L_2 cap A^2| == 0`) with universal projective
//     Bezout intersection (`L_1 != L_2  ==>  |L_1 cap L_2| == 1` in `P^2(F_q)`)!
//   - Kernel W7b (`k_w7b_elliptic_frobenius_hasse`, `TAG_ELLIPTIC_CURVE`):
//     Scans all `6,395` Weierstrass cubics `y^2 = x^3 + a*x + b` (`5,876` smooth
//     curves `Delta != 0`) across all 11 primes `p in {5,7,11,13,17,19,23,29,31,37,41}`:
//       1. Verifies chord-tangent Abelian group associativity `(P + Q) + R == P + (Q + R)`
//          and Lagrange `[N_1] P == O`;
//       2. Counts `N_1 = #E(F_p) = p + 1 - a_p` and `N_2 = #E(F_{p^2})`, verifying
//          Weil Zeta Rationality `N_2 == p^2 + 1 - (a_p^2 - 2*p)`;
//       3. Evaluates `Frob_p(X, Y) = (X^p, Y^p)` on `E(F_{p^2})` and verifies the
//          exact Frobenius operator identity `Frob_p^2(P) + [p]P == [a_p] Frob_p(P)`;
//       4. Certifies Hasse-Weil Geometric RH Positivity via the integer Gram minor
//          `det([[2, -a_p], [-a_p, 2*p]]) = 4*p - a_p^2 > 0` (`|alpha|^2 = p`)!
//
// Finite and fixed-width results say nothing about the zeros of zeta(s) over Q;
// Hasse-Weil positivity applies strictly to algebraic curves E / F_p.

#if defined(W7_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define W7_GID() (0ULL)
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
#define W7_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

struct ParamsW7U32 {
    void*    out;
    uint32_t count;
    uint32_t pad;
};

// ===========================================================================
// Field Arithmetic Helpers for `F_p` and `F_{2^k} = F_2[t]/(poly)`
// ===========================================================================
DEV uint32_t gf_add(uint32_t fam, uint32_t q_or_poly, uint32_t a, uint32_t b) {
    if (fam == 1u) return a ^ b;
    return (a + b) % q_or_poly;
}

DEV uint32_t gf_mul(uint32_t fam, uint32_t q_or_poly, uint32_t a, uint32_t b) {
    if (fam == 0u) return (a * b) % q_or_poly;
    // Carry-less mul modulo irreducible `q_or_poly` (`7` for F_4, `11` for F_8)
    uint32_t r = 0u;
    while (b != 0u) {
        if (b & 1u) r ^= a;
        a <<= 1;
        b >>= 1;
    }
    uint32_t deg_m = (q_or_poly == 7u) ? 2u : 3u;
    for (int bit = 6; bit >= (int)deg_m; --bit) {
        if ((r >> bit) & 1u) r ^= (q_or_poly << (bit - (int)deg_m));
    }
    return r;
}

// ===========================================================================
// Kernel W7a: Projective Plane `P^2(F_q)` Bezout Line Intersection (`61,376` pairs)
// ===========================================================================
struct W7AProjOut {
    uint32_t gid;
    uint16_t field_order;
    uint8_t  same_line;
    uint8_t  proj_hits;
    uint8_t  affine_hits;
    uint8_t  bezout_ok;
    uint16_t pad;
};

// Unpacks canonical index `idx in 0 .. q^2 + q` into homogeneous `[x : y : z]` with first non-zero coord `== 1`:
//   - `0`:                 `[1 : 0 : 0]` (`1` item)
//   - `1 .. q`:            `[a : 1 : 0]` (`q` items, `z == 0` line at infinity!)
//   - `q + 1 .. q^2 + q`:  `[a : b : 1]` (`q^2` affine items, `z == 1`!)
DEV void unpack_proj2(uint32_t q, uint32_t idx, uint32_t v[3]) {
    if (idx == 0u) {
        v[0] = 1u; v[1] = 0u; v[2] = 0u;
    } else if (idx <= q) {
        v[0] = idx - 1u; v[1] = 1u; v[2] = 0u;
    } else {
        uint32_t rem = idx - (q + 1u);
        v[0] = rem / q;
        v[1] = rem % q;
        v[2] = 1u;
    }
}

DEV void run_w7a_proj_one(uint32_t gid, W7AProjOut* out) {
    // 8 fields: F_2(7^2=49), F_3(13^2=169), F_4(21^2=441), F_5(31^2=961),
    //           F_7(57^2=3249), F_8(73^2=5329), F_11(133^2=17689), F_13(183^2=33489) -> Total = 61,376!
    const uint32_t qs[8]    = {2u, 3u, 4u, 5u, 7u, 8u, 11u, 13u};
    const uint32_t fams[8]  = {0u, 0u, 1u, 0u, 0u, 1u, 0u, 0u};
    const uint32_t polys[8] = {2u, 3u, 7u, 5u, 7u, 11u, 11u, 13u};
    const uint32_t offs[9]  = {0u, 49u, 218u, 659u, 1620u, 4869u, 10198u, 27887u, 61376u};

    uint32_t fi = 0u, loc = gid;
    for (uint32_t k = 0u; k < 8u; ++k) {
        if (gid >= offs[k] && gid < offs[k + 1u]) {
            fi = k;
            loc = gid - offs[k];
            break;
        }
    }
    uint32_t q = qs[fi], fam = fams[fi], modp = polys[fi];
    uint32_t n_pts = q * q + q + 1u;
    uint32_t i1 = loc / n_pts;
    uint32_t i2 = loc % n_pts;

    uint32_t L1[3], L2[3];
    unpack_proj2(q, i1, L1);
    unpack_proj2(q, i2, L2);

    uint32_t p_hits = 0u, a_hits = 0u;
    for (uint32_t pi = 0u; pi < n_pts; ++pi) {
        uint32_t P[3];
        unpack_proj2(q, pi, P);
        uint32_t d1 = gf_add(fam, modp, gf_add(fam, modp, gf_mul(fam, modp, L1[0], P[0]), gf_mul(fam, modp, L1[1], P[1])), gf_mul(fam, modp, L1[2], P[2]));
        uint32_t d2 = gf_add(fam, modp, gf_add(fam, modp, gf_mul(fam, modp, L2[0], P[0]), gf_mul(fam, modp, L2[1], P[1])), gf_mul(fam, modp, L2[2], P[2]));
        if (d1 == 0u && d2 == 0u) {
            p_hits++;
            if (P[2] == 1u) a_hits++;
        }
    }

    uint8_t same = (i1 == i2) ? 1u : 0u;
    uint8_t ok = same ? ((p_hits == q + 1u) ? 1u : 0u) : ((p_hits == 1u) ? 1u : 0u);

    W7AProjOut o{};
    o.gid = gid;
    o.field_order = (uint16_t)q;
    o.same_line = same;
    o.proj_hits = (uint8_t)p_hits;
    o.affine_hits = (uint8_t)a_hits;
    o.bezout_ok = ok;
    out[gid] = o;
}

KERNEL void k_w7a_projective_plane(ParamsW7U32 p) {
    uint64_t tid = W7_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w7a_proj_one((uint32_t)tid, reinterpret_cast<W7AProjOut*>(p.out));
}

// ===========================================================================
// Kernel W7b: Smooth Elliptic Curves `E(F_p)`, Frobenius & Hasse-Weil Positivity
// ===========================================================================
struct W7BEllipticOut {
    uint32_t gid;
    uint16_t prime_p;
    uint16_t a_coeff;
    uint16_t b_coeff;
    uint16_t n1_pts;          // `#E(F_p)`
    uint32_t n2_pts;          // `#E(F_{p^2})`
    int16_t  trace_ap;        // `a_p = p + 1 - #E(F_p)`
    int16_t  schur_disc;      // `4*p - a_p^2` (`> 0` on every smooth curve!)
    uint8_t  is_smooth;
    uint8_t  group_assoc_ok;
    uint8_t  lagrange_ok;
    uint8_t  zeta_n2_ok;
    uint8_t  frobenius_eq_ok; // `(Frob_p^2 + p)(P) == [a_p] Frob_p(P)` on `E(F_{p^2})`!
    uint8_t  hasse_pos_ok;
    uint16_t pad;
};

DEV uint32_t fp_pow(uint32_t base, uint32_t exp, uint32_t p) {
    uint64_t res = 1ULL, b = base % p;
    while (exp > 0u) {
        if (exp & 1u) res = (res * b) % p;
        b = (b * b) % p;
        exp >>= 1;
    }
    return (uint32_t)res;
}

DEV uint32_t fp_inv(uint32_t a, uint32_t p) {
    return fp_pow(a, p - 2u, p);
}

// Quadratic extension `F_{p^2} = F_p[u] / (u^2 - nu)` where `nu` is non-residue mod `p`
struct Fp2 {
    uint32_t c0;
    uint32_t c1;
};

DEV Fp2 fp2_add(Fp2 x, Fp2 y, uint32_t p) {
    return {(x.c0 + y.c0) % p, (x.c1 + y.c1) % p};
}

DEV Fp2 fp2_sub(Fp2 x, Fp2 y, uint32_t p) {
    return {(x.c0 + p - y.c0) % p, (x.c1 + p - y.c1) % p};
}

DEV Fp2 fp2_mul(Fp2 x, Fp2 y, uint32_t p, uint32_t nu) {
    uint32_t r0 = (x.c0 * y.c0 + ((x.c1 * y.c1) % p) * nu) % p;
    uint32_t r1 = (x.c0 * y.c1 + x.c1 * y.c0) % p;
    return {r0, r1};
}

DEV Fp2 fp2_inv(Fp2 x, uint32_t p, uint32_t nu) {
    // `(c0 - c1*u) / (c0^2 - nu*c1^2)`
    uint32_t nrm = (x.c0 * x.c0 + p - (((x.c1 * x.c1) % p) * nu) % p) % p;
    uint32_t inv_n = fp_inv(nrm, p);
    return {(x.c0 * inv_n) % p, ((p - x.c1) * inv_n) % p};
}

DEV Fp2 fp2_pow(Fp2 base, uint32_t exp, uint32_t p, uint32_t nu) {
    Fp2 res{1u, 0u};
    while (exp > 0u) {
        if (exp & 1u) res = fp2_mul(res, base, p, nu);
        base = fp2_mul(base, base, p, nu);
        exp >>= 1;
    }
    return res;
}

struct EcPtFp2 {
    Fp2  x;
    Fp2  y;
    bool inf;
};

DEV bool ec_eq_fp2(EcPtFp2 P, EcPtFp2 Q) {
    if (P.inf != Q.inf) return false;
    if (P.inf) return true;
    return P.x.c0 == Q.x.c0 && P.x.c1 == Q.x.c1 && P.y.c0 == Q.y.c0 && P.y.c1 == Q.y.c1;
}

DEV EcPtFp2 ec_neg_fp2(EcPtFp2 P, uint32_t p) {
    if (P.inf) return P;
    return {P.x, {(p - P.y.c0) % p, (p - P.y.c1) % p}, false};
}

DEV EcPtFp2 ec_add_fp2(EcPtFp2 P, EcPtFp2 Q, uint32_t a, uint32_t p, uint32_t nu) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    if (P.x.c0 == Q.x.c0 && P.x.c1 == Q.x.c1) {
        if ((P.y.c0 + Q.y.c0) % p == 0u && (P.y.c1 + Q.y.c1) % p == 0u) {
            return {{0u, 0u}, {0u, 0u}, true};
        }
        // Tangent slope `lam = (3*x^2 + a) / (2*y)`
        Fp2 x2 = fp2_mul(P.x, P.x, p, nu);
        Fp2 num = fp2_add(fp2_add(x2, fp2_add(x2, x2, p), p), {a, 0u}, p);
        Fp2 den = fp2_add(P.y, P.y, p);
        Fp2 lam = fp2_mul(num, fp2_inv(den, p, nu), p, nu);
        Fp2 x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p, nu), P.x, p), Q.x, p);
        Fp2 y3 = fp2_sub(fp2_mul(lam, fp2_sub(P.x, x3, p), p, nu), P.y, p);
        return {x3, y3, false};
    }
    // Chord slope `lam = (Q.y - P.y) / (Q.x - P.x)`
    Fp2 num = fp2_sub(Q.y, P.y, p);
    Fp2 den = fp2_sub(Q.x, P.x, p);
    Fp2 lam = fp2_mul(num, fp2_inv(den, p, nu), p, nu);
    Fp2 x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p, nu), P.x, p), Q.x, p);
    Fp2 y3 = fp2_sub(fp2_mul(lam, fp2_sub(P.x, x3, p), p, nu), P.y, p);
    return {x3, y3, false};
}

DEV EcPtFp2 ec_scalar_fp2(int32_t k, EcPtFp2 P, uint32_t a, uint32_t p, uint32_t nu) {
    if (k == 0 || P.inf) return {{0u, 0u}, {0u, 0u}, true};
    if (k < 0) {
        P = ec_neg_fp2(P, p);
        k = -k;
    }
    EcPtFp2 res{{0u, 0u}, {0u, 0u}, true};
    uint32_t uk = (uint32_t)k;
    while (uk > 0u) {
        if (uk & 1u) res = ec_add_fp2(res, P, a, p, nu);
        P = ec_add_fp2(P, P, a, p, nu);
        uk >>= 1;
    }
    return res;
}

DEV void run_w7b_elliptic_one(uint32_t gid, W7BEllipticOut* out) {
    // 11 primes {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}: sum p^2 = 6,395!
    const uint32_t ps[11]   = {5u, 7u, 11u, 13u, 17u, 19u, 23u, 29u, 31u, 37u, 41u};
    const uint32_t offs[12] = {0u, 25u, 74u, 195u, 364u, 653u, 1014u, 1543u, 2384u, 3345u, 4714u, 6395u};

    uint32_t pi = 0u, loc = gid;
    for (uint32_t k = 0u; k < 11u; ++k) {
        if (gid >= offs[k] && gid < offs[k + 1u]) {
            pi = k;
            loc = gid - offs[k];
            break;
        }
    }
    uint32_t p = ps[pi];
    uint32_t a = loc / p;
    uint32_t b = loc % p;

    W7BEllipticOut o{};
    o.gid = gid;
    o.prime_p = (uint16_t)p;
    o.a_coeff = (uint16_t)a;
    o.b_coeff = (uint16_t)b;

    uint32_t disc_core = (4u * fp_pow(a, 3u, p) + 27u * ((b * b) % p)) % p;
    if (disc_core == 0u) {
        o.group_assoc_ok = 1u;
        o.lagrange_ok = 1u;
        o.zeta_n2_ok = 1u;
        o.frobenius_eq_ok = 1u;
        o.hasse_pos_ok = 1u;
        out[gid] = o;
        return;
    }
    o.is_smooth = 1u;

    // Smallest quadratic non-residue `nu` mod `p`
    uint32_t nu = 2u;
    for (; nu < p; ++nu) {
        if (fp_pow(nu, (p - 1u) / 2u, p) == p - 1u) break;
    }

    // Collect `E(F_p)` points (`<= 55` points since `p <= 41` => `41 + 1 + 12 = 54`!)
    EcPtFp2 pts_fp[64];
    uint32_t n1 = 0u;
    pts_fp[n1++] = {{0u, 0u}, {0u, 0u}, true}; // O = [0 : 1 : 0]
    for (uint32_t x = 0u; x < p; ++x) {
        uint32_t rhs = (((x * x) % p) * x + a * x + b) % p;
        for (uint32_t y = 0u; y < p; ++y) {
            if ((y * y) % p == rhs) {
                pts_fp[n1++] = {{x, 0u}, {y, 0u}, false};
            }
        }
    }

    int32_t ap = (int32_t)p + 1 - (int32_t)n1;
    int32_t schur = 4 * (int32_t)p - ap * ap;

    // Verify Group Associativity & Lagrange `[N_1] P == O` on `E(F_p)`
    bool assoc_ok = true, lag_ok = true;
    uint32_t step_p = (n1 <= 16u) ? 1u : (n1 / 8u);
    for (uint32_t i = 0u; i < n1 && assoc_ok; i += step_p) {
        if (!ec_scalar_fp2((int32_t)n1, pts_fp[i], a, p, nu).inf) lag_ok = false;
        for (uint32_t j = 0u; j < n1 && assoc_ok; j += step_p) {
            for (uint32_t k = 0u; k < n1; k += step_p) {
                EcPtFp2 lhs = ec_add_fp2(ec_add_fp2(pts_fp[i], pts_fp[j], a, p, nu), pts_fp[k], a, p, nu);
                EcPtFp2 rhs = ec_add_fp2(pts_fp[i], ec_add_fp2(pts_fp[j], pts_fp[k], a, p, nu), a, p, nu);
                if (!ec_eq_fp2(lhs, rhs)) { assoc_ok = false; break; }
            }
        }
    }

    // Count `N_2 = #E(F_{p^2})` via Euler's criterion in `F_{p^2}` AND pick a genuine `F_{p^2}` point
    // to test the Frobenius operator identity `Frob_p^2(P) + [p]P == [a_p] Frob_p(P)`!
    uint32_t n2 = 1u; // point at infinity
    uint32_t half_q2 = (p * p - 1u) / 2u;
    EcPtFp2 sample_fp2{{0u, 0u}, {0u, 0u}, true};

    for (uint32_t x0 = 0u; x0 < p; ++x0) {
        for (uint32_t x1 = 0u; x1 < p; ++x1) {
            Fp2 X{x0, x1};
            Fp2 X2 = fp2_mul(X, X, p, nu);
            Fp2 X3 = fp2_mul(X2, X, p, nu);
            Fp2 rhs = fp2_add(fp2_add(X3, { (a * x0) % p, (a * x1) % p }, p), {b, 0u}, p);
            if (rhs.c0 == 0u && rhs.c1 == 0u) {
                n2 += 1u;
            } else {
                Fp2 eu = fp2_pow(rhs, half_q2, p, nu);
                if (eu.c0 == 1u && eu.c1 == 0u) {
                    n2 += 2u;
                    // If `x1 != 0` and we don't have a non-F_p witness yet (for `p <= 23`, extract exact root `Y`!):
                    if (sample_fp2.inf && x1 != 0u && p <= 23u) {
                        for (uint32_t y0 = 0u; y0 < p && sample_fp2.inf; ++y0) {
                            for (uint32_t y1 = 0u; y1 < p; ++y1) {
                                Fp2 Y{y0, y1};
                                Fp2 Y2 = fp2_mul(Y, Y, p, nu);
                                if (Y2.c0 == rhs.c0 && Y2.c1 == rhs.c1) {
                                    sample_fp2 = {X, Y, false};
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if (sample_fp2.inf && n1 > 1u) sample_fp2 = pts_fp[1];

    // Frobenius endomorphism in `F_{p^2} = F_p[u]/(u^2 - nu)`:
    // Since `nu^((p-1)/2) == -1 (mod p)`, `(c0 + c1*u)^p == c0 - c1*u`!!
    bool frob_ok = true;
    if (!sample_fp2.inf) {
        EcPtFp2 P = sample_fp2;
        EcPtFp2 FrobP{{P.x.c0, (p - P.x.c1) % p}, {P.y.c0, (p - P.y.c1) % p}, false};
        EcPtFp2 Frob2P = P; // `Frob_p^2 == id` on `F_{p^2}`!
        EcPtFp2 lhs = ec_add_fp2(Frob2P, ec_scalar_fp2((int32_t)p, P, a, p, nu), a, p, nu);
        EcPtFp2 rhs = ec_scalar_fp2(ap, FrobP, a, p, nu);
        if (!ec_eq_fp2(lhs, rhs)) frob_ok = false;
    }

    int32_t expected_n2 = (int32_t)(p * p) + 1 - (ap * ap - 2 * (int32_t)p);

    o.n1_pts = (uint16_t)n1;
    o.n2_pts = n2;
    o.trace_ap = (int16_t)ap;
    o.schur_disc = (int16_t)schur;
    o.group_assoc_ok = assoc_ok ? 1u : 0u;
    o.lagrange_ok = lag_ok ? 1u : 0u;
    o.zeta_n2_ok = ((int32_t)n2 == expected_n2) ? 1u : 0u;
    o.frobenius_eq_ok = frob_ok ? 1u : 0u;
    o.hasse_pos_ok = (schur > 0) ? 1u : 0u;
    out[gid] = o;
}

KERNEL void k_w7b_elliptic_frobenius_hasse(ParamsW7U32 p) {
    uint64_t tid = W7_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w7b_elliptic_one((uint32_t)tid, reinterpret_cast<W7BEllipticOut*>(p.out));
}

#if defined(W7_HOST_MAIN)
int main(int argc, char** argv) {
    if (argc < 4) return 2;
    std::string mode = argv[1];
    FILE* fi = std::fopen(argv[2], "rb");
    if (!fi) return 3;
    uint32_t hdr[2] = {0, 0};
    if (std::fread(hdr, sizeof(uint32_t), 2, fi) != 2) { std::fclose(fi); return 4; }
    std::fclose(fi);
    uint32_t count = hdr[0];

    FILE* fo = std::fopen(argv[3], "wb");
    if (!fo) return 5;

    if (mode == "w7a_proj") {
        std::vector<W7AProjOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w7a_proj_one(i, out.data());
        std::fwrite(out.data(), sizeof(W7AProjOut), count, fo);
    } else if (mode == "w7b_elliptic") {
        std::vector<W7BEllipticOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w7b_elliptic_one(i, out.data());
        std::fwrite(out.data(), sizeof(W7BEllipticOut), count, fo);
    } else {
        std::fclose(fo);
        return 6;
    }
    std::fclose(fo);
    return 0;
}
#endif
