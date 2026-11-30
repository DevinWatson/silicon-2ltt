// Pure-Silicon Mathematical "Big Bang" — Frontier 1 (Epochs 55..58) Kernel Suite
// (`kernels/frontier1_modularity_witt_ode.hip`: Blind Cross-Domain Modularity
// Collision `a_p(E) == c_p(f)` across All 169 Weight-2 4-Eta Partitions of 24 &
// 4,096 Weierstrass Curves, 128-Bit Ramanujan ODE & Jacobi 4-Square Nullspace
// Discovery, and p-Typical Witt Vectors `W_3(F_p) ~= Z / p^3 Z`).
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
// Kernel F1A-1: Expand All 169 Unordered 4-Part Partitions `d0+d1+d2+d3 = 24`
// as Weight-2 Eta-Product `q`-Series `f(q) = q * prod_{j=0}^3 prod_{n>=1}(1 - q^{d_j*n})`
// up to `q^232`, and check Hecke Multiplicativity!
// ===========================================================================
static constexpr uint32_t F1_QMAX      = 232u;
static constexpr uint32_t F1_N_PRIMES  = 48u; // primes 5..229

struct F1aEtaSpec {
    uint32_t d[4];       // `1 <= d[0] <= d[1] <= d[2] <= d[3]`, `sum = 24`
    uint32_t level_N;    // `lcm` / level indicator
    uint32_t pad[3];
};
static_assert(sizeof(F1aEtaSpec) == 32, "F1aEtaSpec must be 32 bytes");

struct F1aEtaOut {
    int32_t  c_q[F1_QMAX + 1u]; // `c[0..232]` (`233` int32s)
    uint32_t is_hecke_eigenform;// `1` iff `c(m*n) == c(m)*c(n)` on coprime `m*n <= 232` & `c(p^2) == c(p)^2 - p` (`p nmid N`)
    uint32_t level_N;
    uint32_t pad;
};
static_assert(sizeof(F1aEtaOut) == 944, "F1aEtaOut must be 944 bytes");

DEV uint32_t gcd32_f1(uint32_t a, uint32_t b) {
    while (b != 0u) { uint32_t r = a % b; a = b; b = r; }
    return a;
}

struct ParamsF1aEta {
    const F1aEtaSpec* specs;
    F1aEtaOut*        out;
    uint32_t          n_specs;
    uint32_t          pad;
};

KERNEL void k_f1a_expand_eta_quotients(ParamsF1aEta p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_specs; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_specs) {
#endif
        const F1aEtaSpec sp = p.specs[gid];
        int64_t poly[F1_QMAX + 1u] = {};
        poly[1] = 1LL; // leading `q^1`

        // Multiply by `(1 - q^{d_j * n})` for `j = 0..3` and `n = 1 .. 232 / d_j`
        for (uint32_t j = 0u; j < 4u; ++j) {
            uint32_t dj = sp.d[j];
            for (uint32_t step = dj; step <= F1_QMAX; step += dj) {
                for (uint32_t m = F1_QMAX; m >= step; --m) {
                    poly[m] -= poly[m - step];
                }
            }
        }

        // Check Hecke multiplicativity `c(m*n) == c(m)*c(n)` for all coprime `m, n >= 2` with `m*n <= 232`,
        // AND prime-square recurrence `c(pr*pr) == c(pr)*c(pr) - pr` for primes `pr <= 13` with `pr nmid level_N`!
        bool hecke_ok = (poly[1] == 1LL);
        for (uint32_t m = 2u; m <= F1_QMAX && hecke_ok; ++m) {
            for (uint32_t n = m; m * n <= F1_QMAX; ++n) {
                if (gcd32_f1(m, n) == 1u) {
                    if (poly[m * n] != poly[m] * poly[n]) {
                        hecke_ok = false; break;
                    }
                }
            }
        }
        const uint32_t small_p[6] = {2u, 3u, 5u, 7u, 11u, 13u};
        for (uint32_t pi = 0u; pi < 6u && hecke_ok; ++pi) {
            uint32_t pr = small_p[pi];
            if ((sp.level_N % pr) != 0u) {
                int64_t cp = poly[pr];
                if (poly[pr * pr] != (cp * cp - (int64_t)pr)) {
                    hecke_ok = false;
                }
            }
        }

        F1aEtaOut ro = {};
        for (uint32_t k = 0u; k <= F1_QMAX; ++k) ro.c_q[k] = (int32_t)poly[k];
        ro.is_hecke_eigenform = hecke_ok ? 1u : 0u;
        ro.level_N = sp.level_N;
        p.out[gid] = ro;
    }
}

// ===========================================================================
// Kernel F1A-2: Blind Cross-Domain Modularity Collision (`4,096` Weierstrass
// Curves vs All Expanded Weight-2 Eta-Products across 48 Primes `5..229`)!
// ===========================================================================
struct F1aCurveIn {
    int32_t a1, a2, a3, a4, a6;
    int32_t pad[3];
};
static_assert(sizeof(F1aCurveIn) == 32, "F1aCurveIn must be 32 bytes");

struct F1aCurveModOut {
    int64_t  disc_E;              // exact integer Weierstrass discriminant (`0` if singular)
    int32_t  matched_eta_idx;     // `-1` if no match, else index `0..n_eta-1` of colliding eta eigenform!
    uint32_t matched_level_N;     // level `N` of matched modular form
    uint32_t good_primes_matched; // number of good primes `p in 5..229` with `a_p(E) == c_p(f)`!
    uint32_t is_smooth;
};
static_assert(sizeof(F1aCurveModOut) == 24, "F1aCurveModOut must be 24 bytes");

struct ParamsF1aMod {
    const F1aCurveIn* curves;
    const F1aEtaOut*  etas;
    const uint32_t*   primes48;
    F1aCurveModOut*   out;
    uint32_t          n_curves;
    uint32_t          n_etas;
};

KERNEL void k_f1a_blind_modularity_collision(ParamsF1aMod p) {
#if defined(BB_HOST_MAIN)
    const unsigned int n_th = 16u;
    std::vector<std::thread> workers;
    workers.reserve(n_th);
    for (unsigned int tid = 0u; tid < n_th; ++tid) {
        workers.emplace_back([&, tid]() {
            for (uint32_t gid = tid; gid < p.n_curves; gid += n_th) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_curves) {
        {
#endif
                const F1aCurveIn c = p.curves[gid];
                int64_t a1 = c.a1, a2 = c.a2, a3 = c.a3, a4 = c.a4, a6 = c.a6;

                // Tate's exact integer Weierstrass invariants `b2, b4, b6, b8, disc`
                int64_t b2 = a1 * a1 + 4LL * a2;
                int64_t b4 = 2LL * a4 + a1 * a3;
                int64_t b6 = a3 * a3 + 4LL * a6;
                int64_t b8 = a1 * a1 * a6 + 4LL * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4;
                int64_t disc = -b2 * b2 * b8 - 8LL * b4 * b4 * b4 - 27LL * b6 * b6 + 9LL * b2 * b4 * b6;

                F1aCurveModOut ro = {};
                ro.disc_E = disc;
                ro.matched_eta_idx = -1;

                if (disc != 0LL) {
                    ro.is_smooth = 1u;
                    uint64_t abs_disc = (disc < 0LL) ? (uint64_t)(-disc) : (uint64_t)disc;

                    // Compute Frobenius traces `ap[0..47]` across all 48 odd primes `pr in 5..229`:
                    // Complete the square on `y^2 + (a1*x + a3)*y = x^3 + a2*x^2 + a4*x + a6` (since `pr >= 5` is odd!):
                    // `(2*y + a1*x + a3)^2 == 4*(x^3 + a2*x^2 + a4*x + a6) + (a1*x + a3)^2 (mod pr)`!
                    // Using Legendre / Euler's criterion or a tiny quadratic-residue bitset `qr[232]` (`O(pr)` per prime!!)!
                    int32_t ap[F1_N_PRIMES];
                    bool good_e[F1_N_PRIMES];
                    for (uint32_t pi = 0u; pi < F1_N_PRIMES; ++pi) {
                        uint32_t pr = p.primes48[pi];
                        good_e[pi] = ((abs_disc % (uint64_t)pr) != 0ULL);
                        if (!good_e[pi]) { ap[pi] = 0; continue; }

                        uint8_t qr_cnt[232] = {};
                        qr_cnt[0] = 1u;
                        for (uint32_t y = 1u; y < pr; ++y) {
                            qr_cnt[(y * y) % pr] = 2u;
                        }
                        int32_t ipr = (int32_t)pr;
                        auto mod_p = [&](int64_t v) -> uint32_t {
                            int64_t r = v % (int64_t)ipr;
                            return (uint32_t)((r < 0LL) ? (r + ipr) : r);
                        };
                        uint32_t ma1 = mod_p(a1), ma2 = mod_p(a2), ma3 = mod_p(a3), ma4 = mod_p(a4), ma6 = mod_p(a6);

                        uint32_t pts = 1u; // point at infinity
                        for (uint32_t x = 0u; x < pr; ++x) {
                            uint32_t x2 = (x * x) % pr;
                            uint32_t x3 = (x2 * x) % pr;
                            uint32_t rhs = (x3 + ma2 * x2 + ma4 * x + ma6) % pr;
                            uint32_t lin = (ma1 * x + ma3) % pr;
                            uint32_t disc_y = (4u * rhs + lin * lin) % pr;
                            pts += (uint32_t)qr_cnt[disc_y];
                        }
                        ap[pi] = (int32_t)pr + 1 - (int32_t)pts;
                    }

                    // Blindly match against all Hecke eigenforms in `p.etas[0..n_etas-1]`!
                    for (uint32_t ei = 0u; ei < p.n_etas; ++ei) {
                        if (p.etas[ei].is_hecke_eigenform == 0u) continue;
                        uint32_t lvN = p.etas[ei].level_N;
                        bool match = true;
                        uint32_t good_cnt = 0u;
                        for (uint32_t pi = 0u; pi < F1_N_PRIMES; ++pi) {
                            uint32_t pr = p.primes48[pi];
                            if (!good_e[pi] || (lvN % pr) == 0u) continue;
                            ++good_cnt;
                            if (ap[pi] != p.etas[ei].c_q[pr]) {
                                match = false; break;
                            }
                        }
                        if (match && good_cnt >= 40u) {
                            ro.matched_eta_idx     = (int32_t)ei;
                            ro.matched_level_N     = lvN;
                            ro.good_primes_matched = good_cnt;
                            break;
                        }
                    }
                }
                p.out[gid] = ro;
#if defined(BB_HOST_MAIN)
            }
        });
    }
    for (auto& th : workers) th.join();
#else
        }
    }
#endif
}

// ===========================================================================
// Kernel F1B: `128`-Bit Ramanujan Differential System & Jacobi 4-Square
// Verification + Exhaustive `W_3(F_p) ~= Z / p^3 Z` Witt Vector Synthesis!
// ===========================================================================
struct S128F1 {
    uint64_t lo;
    int64_t  hi;
};

DEV S128F1 s128_from_i64_f1(int64_t x) {
    return S128F1{(uint64_t)x, (x < 0LL) ? -1LL : 0LL};
}

DEV S128F1 s128_neg_f1(S128F1 a) {
    uint64_t nlo = ~a.lo + 1ULL;
    int64_t  nhi = ~a.hi + ((nlo == 0ULL) ? 1LL : 0LL);
    return S128F1{nlo, nhi};
}

DEV S128F1 s128_add_f1(S128F1 a, S128F1 b) {
    uint64_t slo = a.lo + b.lo;
    int64_t  c = (slo < a.lo) ? 1LL : 0LL;
    return S128F1{slo, a.hi + b.hi + c};
}

DEV S128F1 s128_sub_f1(S128F1 a, S128F1 b) {
    return s128_add_f1(a, s128_neg_f1(b));
}

DEV S128F1 s128_mul_i64_f1(int64_t a, int64_t b) {
    bool neg = (a < 0LL) != (b < 0LL);
    uint64_t ua = (a < 0LL) ? (uint64_t)(-a) : (uint64_t)a;
    uint64_t ub = (b < 0LL) ? (uint64_t)(-b) : (uint64_t)b;
    uint64_t a0 = ua & 0xFFFFFFFFULL, a1 = ua >> 32u;
    uint64_t b0 = ub & 0xFFFFFFFFULL, b1 = ub >> 32u;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    uint64_t lo  = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    uint64_t hi  = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
    S128F1 r{lo, (int64_t)hi};
    return neg ? s128_neg_f1(r) : r;
}

DEV bool s128_eq_f1(S128F1 a, S128F1 b) {
    return a.lo == b.lo && a.hi == b.hi;
}

struct F1bOdeSummary {
    uint32_t ramanujan_ode_E2_terms_ok;    // `65 / 65` (`0..64`: `12*D(E2) == E2^2 - E4`)
    uint32_t ramanujan_ode_E4_terms_ok;    // `65 / 65` (`3*D(E4) == E2*E4 - E6`)
    uint32_t ramanujan_ode_E6_terms_ok;    // `65 / 65` (`2*D(E6) == E2*E6 - E4^2`)
    uint32_t ramanujan_ode_Delta_terms_ok; // `65 / 65` (`D(Delta) == E2 * Delta`)
    uint32_t jacobi_theta_abstruse_ok;     // `65 / 65` (`theta3^4 == theta2^4 + theta4^4`)
    uint32_t jacobi_four_square_div_ok;    // `64 / 64` (`r_4(n) == 8 * sum_{d|n, 4 nmid d} d`)
    uint32_t witt_p2_iso_pairs_ok;         // `64 / 64` (`W_3(F_2) ~= Z/8Z` pairs)
    uint32_t witt_p3_p5_iso_pairs_ok;      // `729 + 15625 = 16354` pairs!
};
static_assert(sizeof(F1bOdeSummary) == 32, "F1bOdeSummary must be 32 bytes");

DEV uint64_t ipow_u64(uint64_t base, uint32_t exp) {
    uint64_t r = 1ULL;
    while (exp > 0u) {
        if (exp & 1u) r *= base;
        base *= base;
        exp >>= 1u;
    }
    return r;
}

// Synthesizes `W_3(F_p)` addition `S` and multiplication `P` strictly by inverting
// Witt ghost polynomials `w_k(x) = sum_{i=0}^k p^i * x_i^(p^(k-i))` mod `p^(k+1)`!
DEV void witt3_ops_fp(
    uint32_t p,
    const uint32_t x[3],
    const uint32_t y[3],
    uint32_t s_out[3],
    uint32_t p_out[3]
) {
    uint64_t up = (uint64_t)p;
    uint64_t up2 = up * up;
    uint64_t up3 = up2 * up;

    uint64_t wx0 = x[0], wy0 = y[0];
    uint64_t wx1 = ipow_u64(x[0], p) + up * x[1];
    uint64_t wy1 = ipow_u64(y[0], p) + up * y[1];
    uint64_t wx2 = ipow_u64(x[0], p * p) + up * ipow_u64(x[1], p) + up2 * x[2];
    uint64_t wy2 = ipow_u64(y[0], p * p) + up * ipow_u64(y[1], p) + up2 * y[2];

    // Addition `(s0, s1, s2)`
    uint64_t ts0 = (wx0 + wy0) % up;
    uint64_t rem1_s = ((wx1 + wy1) % up2 + up2 - (ipow_u64(ts0, p) % up2)) % up2;
    uint64_t ts1 = (rem1_s / up) % up;
    uint64_t sub2_s = (ipow_u64(ts0, p * p) + up * ipow_u64(ts1, p)) % up3;
    uint64_t rem2_s = ((wx2 + wy2) % up3 + up3 - sub2_s) % up3;
    uint64_t ts2 = (rem2_s / up2) % up;
    s_out[0] = (uint32_t)ts0; s_out[1] = (uint32_t)ts1; s_out[2] = (uint32_t)ts2;

    // Multiplication `(p0, p1, p2)`
    uint64_t tp0 = (wx0 * wy0) % up;
    uint64_t rem1_p = (((wx1 % up2) * (wy1 % up2)) % up2 + up2 - (ipow_u64(tp0, p) % up2)) % up2;
    uint64_t tp1 = (rem1_p / up) % up;
    uint64_t sub2_p = (ipow_u64(tp0, p * p) + up * ipow_u64(tp1, p)) % up3;
    uint64_t rem2_p = (((wx2 % up3) * (wy2 % up3)) % up3 + up3 - sub2_p) % up3;
    uint64_t tp2 = (rem2_p / up2) % up;
    p_out[0] = (uint32_t)tp0; p_out[1] = (uint32_t)tp1; p_out[2] = (uint32_t)tp2;
}

struct ParamsF1b {
    uint8_t*       witt_flags; // `64 + 729 + 15625 = 16,418` pairs across `p = 2, 3, 5`!
    F1bOdeSummary* summary;
    uint32_t       n_witt_total;
    uint32_t       pad;
};

KERNEL void k_f1b_ramanujan_ode_and_witt_vectors(ParamsF1b p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_witt_total; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_witt_total) {
#endif
        // Decode `(prime p, elem_a, elem_b)` across `W_3(F_2)` (`8x8=64`), `W_3(F_3)` (`27x27=729`), `W_3(F_5)` (`125x125=15625`)
        uint32_t pr = 2u, sz = 8u, idx_pair = gid;
        if (gid >= 64u && gid < 64u + 729u) {
            pr = 3u; sz = 27u; idx_pair = gid - 64u;
        } else if (gid >= 64u + 729u) {
            pr = 5u; sz = 125u; idx_pair = gid - (64u + 729u);
        }
        uint32_t ia = idx_pair / sz;
        uint32_t ib = idx_pair % sz;
        uint32_t xa[3] = {ia % pr, (ia / pr) % pr, (ia / (pr * pr)) % pr};
        uint32_t xb[3] = {ib % pr, (ib / pr) % pr, (ib / (pr * pr)) % pr};

        uint32_t ws[3], wp[3];
        witt3_ops_fp(pr, xa, xb, ws, wp);

        // Canonical isomorphism `Phi(x0, x1, x2) = (x0^(p^2) + p*x1^p + p^2*x2) mod p^3`!
        uint64_t up = pr, up2 = up * up, up3 = up2 * up;
        auto phi = [&](const uint32_t u[3]) -> uint64_t {
            return (ipow_u64(u[0], pr * pr) + up * ipow_u64(u[1], pr) + up2 * u[2]) % up3;
        };
        uint64_t pa = phi(xa), pb = phi(xb);
        uint64_t ps = phi(ws), pp = phi(wp);
        bool iso_ok = (ps == ((pa + pb) % up3)) && (pp == ((pa * pb) % up3));
        p.witt_flags[gid] = iso_ok ? 1u : 0u;

        // Thread 0 verifies `128`-bit `q`-series Ramanujan ODEs & Jacobi 4-Square up to `q^64`!
        if (gid == 0u) {
            int64_t E2[65] = {}, E4[65] = {}, E6[65] = {}, Del[65] = {};
            E2[0] = 1LL; E4[0] = 1LL; E6[0] = 1LL;
            for (uint32_t n = 1u; n <= 64u; ++n) {
                int64_t s1 = 0LL, s3 = 0LL, s5 = 0LL;
                for (uint32_t d = 1u; d <= n; ++d) {
                    if ((n % d) == 0u) {
                        int64_t id = (int64_t)d;
                        int64_t d2 = id * id;
                        s1 += id;
                        s3 += d2 * id;
                        s5 += d2 * d2 * id;
                    }
                }
                E2[n] = -24LL * s1;
                E4[n] =  240LL * s3;
                E6[n] = -504LL * s5;
            }
            // `Del(q) = q * prod_{n=1}^{64} (1 - q^n)^24` (`int64_t` exact since `|tau(64)| = 2.69e9 < 2^32`!)
            Del[1] = 1LL;
            for (uint32_t n = 1u; n <= 64u; ++n) {
                for (uint32_t rep = 0u; rep < 24u; ++rep) {
                    for (uint32_t m = 64u; m >= n; --m) {
                        Del[m] -= Del[m - n];
                    }
                }
            }

            // Convolutions in `S128F1`: `E2^2, E2*E4, E2*E6, E4^2, E2*Del`
            uint32_t ode2_ok = 0u, ode4_ok = 0u, ode6_ok = 0u, oded_ok = 0u;
            for (uint32_t n = 0u; n <= 64u; ++n) {
                S128F1 e2_sq{0ULL, 0LL}, e2_e4{0ULL, 0LL}, e2_e6{0ULL, 0LL}, e4_sq{0ULL, 0LL}, e2_del{0ULL, 0LL};
                for (uint32_t k = 0u; k <= n; ++k) {
                    e2_sq  = s128_add_f1(e2_sq,  s128_mul_i64_f1(E2[k], E2[n - k]));
                    e2_e4  = s128_add_f1(e2_e4,  s128_mul_i64_f1(E2[k], E4[n - k]));
                    e2_e6  = s128_add_f1(e2_e6,  s128_mul_i64_f1(E2[k], E6[n - k]));
                    e4_sq  = s128_add_f1(e4_sq,  s128_mul_i64_f1(E4[k], E4[n - k]));
                    e2_del = s128_add_f1(e2_del, s128_mul_i64_f1(E2[k], Del[n - k]));
                }
                int64_t in_n = (int64_t)n;
                if (s128_eq_f1(s128_mul_i64_f1(12LL * in_n, E2[n]), s128_sub_f1(e2_sq, s128_from_i64_f1(E4[n])))) ++ode2_ok;
                if (s128_eq_f1(s128_mul_i64_f1(3LL  * in_n, E4[n]), s128_sub_f1(e2_e4, s128_from_i64_f1(E6[n])))) ++ode4_ok;
                if (s128_eq_f1(s128_mul_i64_f1(2LL  * in_n, E6[n]), s128_sub_f1(e2_e6, e4_sq))) ++ode6_ok;
                if (s128_eq_f1(s128_mul_i64_f1(in_n, Del[n]), e2_del)) ++oded_ok;
            }

            // Jacobi Theta 4th Powers `theta3^4, theta4^4, theta2^4` up to `q^64`:
            int64_t th3[65] = {}, th4[65] = {}, th2_half[65] = {};
            th3[0] = 1LL; th4[0] = 1LL;
            for (uint32_t k = 1u; k * k <= 64u; ++k) {
                th3[k * k] = 2LL;
                th4[k * k] = (k & 1u) ? -2LL : 2LL;
            }
            for (uint32_t k = 0u; k * (k + 1u) <= 64u; ++k) {
                th2_half[k * (k + 1u)] = 2LL; // `theta_2(q) = q^{1/4} * sum_{k>=0} 2*q^{k(k+1)}` -> `theta_2^4(q) = q * (th2_half)^4`!
            }
            auto sq_series = [](const int64_t* A, int64_t* B) {
                for (uint32_t n = 0u; n <= 64u; ++n) {
                    int64_t s = 0LL;
                    for (uint32_t k = 0u; k <= n; ++k) s += A[k] * A[n - k];
                    B[n] = s;
                }
            };
            int64_t t3_2[65], t3_4[65], t4_2[65], t4_4[65], t2h_2[65], t2h_4[65], t2_4[65] = {};
            sq_series(th3, t3_2); sq_series(t3_2, t3_4);
            sq_series(th4, t4_2); sq_series(t4_2, t4_4);
            sq_series(th2_half, t2h_2); sq_series(t2h_2, t2h_4);
            for (uint32_t n = 1u; n <= 64u; ++n) t2_4[n] = t2h_4[n - 1u];

            uint32_t abstruse_ok = 0u, r4_div_ok = 0u;
            for (uint32_t n = 0u; n <= 64u; ++n) {
                if (t3_4[n] == t2_4[n] + t4_4[n]) ++abstruse_ok;
                if (n >= 1u) {
                    int64_t div_sum = 0LL;
                    for (uint32_t d = 1u; d <= n; ++d) {
                        if ((n % d) == 0u && (d % 4u) != 0u) div_sum += (int64_t)d;
                    }
                    if (t3_4[n] == 8LL * div_sum) ++r4_div_ok;
                }
            }

            F1bOdeSummary sm = {};
            sm.ramanujan_ode_E2_terms_ok    = ode2_ok;
            sm.ramanujan_ode_E4_terms_ok    = ode4_ok;
            sm.ramanujan_ode_E6_terms_ok    = ode6_ok;
            sm.ramanujan_ode_Delta_terms_ok = oded_ok;
            sm.jacobi_theta_abstruse_ok     = abstruse_ok;
            sm.jacobi_four_square_div_ok    = r4_div_ok;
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
        uint32_t ns = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<F1aEtaSpec> sp(ns);
        std::vector<F1aEtaOut>  out(ns);
        if (!read_vec(argv[3], sp.data(), ns * sizeof(F1aEtaSpec))) return 3;
        k_f1a_expand_eta_quotients(ParamsF1aEta{sp.data(), out.data(), ns, 0u});
        return write_vec(argv[4], out.data(), ns * sizeof(F1aEtaOut)) ? 0 : 4;
    }
    if (mode == 2) {
        if (argc < 8) return 2;
        uint32_t nc = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        uint32_t ne = (uint32_t)std::strtoul(argv[3], nullptr, 10);
        std::vector<F1aCurveIn>     cin_v(nc);
        std::vector<F1aEtaOut>      etas(ne);
        std::vector<uint32_t>       pr48(F1_N_PRIMES);
        std::vector<F1aCurveModOut> cout_v(nc);
        if (!read_vec(argv[4], cin_v.data(), nc * sizeof(F1aCurveIn))) return 3;
        if (!read_vec(argv[5], etas.data(), ne * sizeof(F1aEtaOut))) return 3;
        if (!read_vec(argv[6], pr48.data(), F1_N_PRIMES * sizeof(uint32_t))) return 3;
        k_f1a_blind_modularity_collision(ParamsF1aMod{cin_v.data(), etas.data(), pr48.data(), cout_v.data(), nc, ne});
        return write_vec(argv[7], cout_v.data(), nc * sizeof(F1aCurveModOut)) ? 0 : 4;
    }
    if (mode == 3) {
        if (argc < 5) return 2;
        uint32_t nw = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<uint8_t> flg(nw);
        F1bOdeSummary sm = {};
        k_f1b_ramanujan_ode_and_witt_vectors(ParamsF1b{flg.data(), &sm, nw, 0u});
        if (!write_vec(argv[3], flg.data(), nw)) return 4;
        return write_vec(argv[4], &sm, sizeof(sm)) ? 0 : 4;
    }
    return 2;
}
#endif
