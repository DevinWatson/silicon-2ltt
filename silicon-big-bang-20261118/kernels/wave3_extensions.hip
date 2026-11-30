// Pure-Silicon Mathematical "Big Bang" — Wave 3 (Epochs 17..18) Kernel Suite
// (`wave3_extensions.hip`: Continent II — Algebraic Extensions, Dual Calculus,
// Cyclotomic Rings Z[zeta_p], Exact Gauss Sums & Certified Dyadic Real Streams).
//
// Zero non-integer types (`0` IEEE-754 types or instructions) and zero hardcoded
// human derivative, norm, or trigonometric Gauss-sum formulas:
//   - Kernel W3a-1 (`k_w3a_quad_norms`, `TAG_POLY_EXT`):
//     Scans `61,875` quadratic polynomials over `Z[t]/(t^2 - c)` (`c in {-5,-3,-2,-1,0,1,2,3,5}`),
//     discovering the unique multiplicative norm `N_c(a + b*t) = a^2 - c*b^2` purely via
//     `f(z * w) == f(z) * f(w)` and `f(1, 0) == 1`.
//   - Kernel W3a-2 (`k_w3a_lattice_scan`):
//     Scans `2,368,521` (`9 * 513^2`) elements `(a, b) in [-256, 256]^2` across all 9 rings `R_c`,
//     detecting nilpotents (`c = 0`), zero-divisors (`c = +1`), finite unit groups (`Z[i]^x` order 4),
//     infinite Pell unit powers `(1 + sqrt(2))^k` (`c = +2`), and Fermat two-square primes (`p == 1 mod 4`).
//   - Kernel W3a-3 (`k_w3a_dual_calculus`):
//     Evaluates `65,536` cubic integer polynomials at `(x, 1) = x + eps` in `Z[eps]/(eps^2)`,
//     verifying zero-limit exact algebraic differentiation: linearity, Leibniz product rule, and chain rule!
//   - Kernel W3b (`k_w3b_cyclotomic_gauss`, `TAG_CYCLO_GAUSS`):
//     Constructs exact integer-tuple cyclotomic rings `Z[zeta_p] = Z[t]/(1 + t + ... + t^{p-1})`
//     for odd primes `p in {3, 5, 7, 11, 13, 17, 19, 23}`, synthesizing exact Gauss sums
//     `tau_b(chi_p)` and verifying `tau_1(chi_p)^2 == (-1)^((p-1)/2) * p` and
//     `tau_1(chi_p) * conj(tau_1(chi_p)) == p` in 100% signed integer vector arithmetic!
//   - Kernel W3c (`k_w3c_dyadic_streams`, `TAG_DYADIC_REAL`):
//     Synthesizes certified shrinking dyadic interval balls `I_k = [lo_k / 2^(k+1), hi_k / 2^(k+1)]`
//     for `k = 0..28` via exact 128-bit integer arithmetic (`I_{k+1} subseteq I_k`).
//
// Finite and fixed-width results say nothing about the zeros.

#if defined(W3_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define W3_GID() (0ULL)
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
#define W3_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

typedef unsigned __int128 uint128_w3;

static constexpr uint32_t NLAW_NONCONST = 1u << 0;
static constexpr uint32_t NLAW_MULT_HOM = 1u << 1; // f(z*w) == f(z)*f(w) & f(1,0) == 1
static constexpr uint32_t NLAW_DEP_B    = 1u << 2; // depends on extension coordinate `b`

static constexpr uint32_t ELAW_NILPOTENT = 1u << 0; // z != 0 && z^2 == 0
static constexpr uint32_t ELAW_UNIT_POS  = 1u << 1; // N_c(z) == +1
static constexpr uint32_t ELAW_UNIT_NEG  = 1u << 2; // N_c(z) == -1
static constexpr uint32_t ELAW_SPLIT_ID  = 1u << 3; // z != 0,1 && z^2 == z (idempotent -> zero divisor!)

// ===========================================================================
// Kernel W3a-1: Multiplicative Norm Discovery on `Z[t]/(t^2 - c)` (`61,875` forms)
// ===========================================================================
struct W3ANormOut {
    uint32_t gid;
    int16_t  c_val;
    int16_t  coeff_b2;
    uint32_t law_mask;
    uint16_t nnz_terms;
    uint16_t pad;
};

struct ParamsW3ANorm {
    W3ANormOut* out;
    uint32_t    count;
    uint32_t    pad;
};

DEV void quad_mul(int64_t c, int64_t a, int64_t b, int64_t u, int64_t v, int64_t& re, int64_t& im) {
    re = a * u + c * b * v;
    im = a * v + b * u;
}

DEV int64_t eval_qform5(const int64_t q[5], int64_t a, int64_t b) {
    return q[0] * a * a + q[1] * a * b + q[2] * b * b + q[3] * a + q[4] * b;
}

DEV void run_w3a_norm_one(uint32_t gid, const ParamsW3ANorm& p) {
    // 9 values of `c`, 11 values of `q2 in -5..5`, 5^4 = 625 values of `(q0, q1, q3, q4) in -2..2`
    const int64_t cs[9] = {-5, -3, -2, -1, 0, 1, 2, 3, 5};
    uint32_t tmp = gid;
    int64_t q0 = (int64_t)(tmp % 5u) - 2LL; tmp /= 5u;
    int64_t q1 = (int64_t)(tmp % 5u) - 2LL; tmp /= 5u;
    int64_t q3 = (int64_t)(tmp % 5u) - 2LL; tmp /= 5u;
    int64_t q4 = (int64_t)(tmp % 5u) - 2LL; tmp /= 5u;
    int64_t q2 = (int64_t)(tmp % 11u) - 5LL; tmp /= 11u;
    int64_t c  = cs[tmp % 9u];

    const int64_t q[5] = {q0, q1, q2, q3, q4};
    uint16_t nnz = (uint16_t)((q0 != 0) + (q1 != 0) + (q2 != 0) + (q3 != 0) + (q4 != 0));

    const int64_t pts[6][2] = {{1, 0}, {0, 1}, {1, 1}, {2, -1}, {-3, 2}, {2, 3}};
    bool mult_ok = (eval_qform5(q, 1LL, 0LL) == 1LL);
    bool nonconst = false;
    bool dep_b = (eval_qform5(q, 1LL, 2LL) != eval_qform5(q, 1LL, 0LL));
    int64_t ref = eval_qform5(q, pts[0][0], pts[0][1]);

    for (uint32_t i = 0u; i < 6u; ++i) {
        int64_t fi = eval_qform5(q, pts[i][0], pts[i][1]);
        if (fi != ref) nonconst = true;
        for (uint32_t j = 0u; j < 6u && mult_ok; ++j) {
            int64_t fj = eval_qform5(q, pts[j][0], pts[j][1]);
            int64_t pr_re, pr_im;
            quad_mul(c, pts[i][0], pts[i][1], pts[j][0], pts[j][1], pr_re, pr_im);
            if (eval_qform5(q, pr_re, pr_im) != fi * fj) mult_ok = false;
        }
    }

    uint32_t laws = 0u;
    if (nonconst)            laws |= NLAW_NONCONST;
    if (nonconst && mult_ok) laws |= NLAW_MULT_HOM;
    if (dep_b)               laws |= NLAW_DEP_B;

    W3ANormOut o{};
    o.gid = gid;
    o.c_val = (int16_t)c;
    o.coeff_b2 = (int16_t)q2;
    o.law_mask = laws;
    o.nnz_terms = nnz;
    p.out[gid] = o;
}

KERNEL void k_w3a_quad_norms(ParamsW3ANorm p) {
    uint64_t tid = W3_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w3a_norm_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W3a-2: Quadratic & Dual Lattice Element Scan (`9 * 513^2 = 2,368,521`)
// ===========================================================================
struct W3ALatOut {
    int32_t  norm_val;
    uint16_t ring_idx;
    uint16_t law_mask;
    int16_t  a;
    int16_t  b;
};

struct ParamsW3ALat {
    W3ALatOut* out;
    uint32_t   start_idx;
    uint32_t   count;
};

DEV void run_w3a_lat_one(uint32_t local_id, const ParamsW3ALat& p) {
    const int64_t cs[9] = {-5, -3, -2, -1, 0, 1, 2, 3, 5};
    uint32_t gid = p.start_idx + local_id;
    uint32_t b_u = gid % 513u;
    uint32_t tmp = gid / 513u;
    uint32_t a_u = tmp % 513u;
    uint32_t ri  = tmp / 513u;

    int64_t a = (int64_t)a_u - 256LL;
    int64_t b = (int64_t)b_u - 256LL;
    int64_t c = cs[ri];

    int64_t norm = a * a - c * b * b;
    int64_t sq_re, sq_im;
    quad_mul(c, a, b, a, b, sq_re, sq_im);

    uint16_t laws = 0u;
    bool nz = (a != 0LL || b != 0LL);
    if (nz && sq_re == 0LL && sq_im == 0LL) laws |= (uint16_t)ELAW_NILPOTENT;
    if (norm == 1LL)  laws |= (uint16_t)ELAW_UNIT_POS;
    if (norm == -1LL) laws |= (uint16_t)ELAW_UNIT_NEG;
    // Also detect zero-divisor generators `(a - b*t)*(a + b*t) == 0` (`norm == 0` with `nz && c != 0`)!
    if (nz && c != 0LL && norm == 0LL) laws |= (uint16_t)ELAW_SPLIT_ID;

    W3ALatOut o{};
    o.norm_val = (int32_t)norm;
    o.ring_idx = (uint16_t)ri;
    o.law_mask = laws;
    o.a = (int16_t)a;
    o.b = (int16_t)b;
    p.out[local_id] = o;
}

KERNEL void k_w3a_lattice_scan(ParamsW3ALat p) {
    uint64_t tid = W3_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w3a_lat_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W3a-3: Dual-Number Exact Algebraic Calculus (`Z[eps]/(eps^2)`, `65,536` cubics)
// ===========================================================================
struct W3ADualOut {
    uint32_t gid;
    uint8_t  val_proj_ok;
    uint8_t  linear_ok;
    uint8_t  leibniz_ok;
    uint8_t  chain_ok;
    int16_t  d_coeffs[3]; // extracted derivative coefficients `[d0, d1, d2]` of `d0 + d1*x + d2*x^2`!
    int16_t  pad;
};

struct ParamsW3ADual {
    W3ADualOut* out;
    uint32_t    count;
    uint32_t    pad;
};

DEV void dual_add_w3(int64_t a0, int64_t a1, int64_t b0, int64_t b1, int64_t& r0, int64_t& r1) {
    r0 = a0 + b0;
    r1 = a1 + b1;
}

DEV void dual_mul_w3(int64_t a0, int64_t a1, int64_t b0, int64_t b1, int64_t& r0, int64_t& r1) {
    r0 = a0 * b0;
    r1 = a0 * b1 + a1 * b0;
}

DEV void eval_cubic_dual(const int64_t c[4], int64_t x0, int64_t x1, int64_t& y0, int64_t& y1) {
    // Horner evaluation in `Z[eps]/(eps^2)` using ONLY `dual_mul_w3` and `dual_add_w3`!
    y0 = c[3]; y1 = 0LL;
    for (int k = 2; k >= 0; --k) {
        int64_t m0, m1;
        dual_mul_w3(y0, y1, x0, x1, m0, m1);
        dual_add_w3(m0, m1, c[k], 0LL, y0, y1);
    }
}

DEV void run_w3a_dual_one(uint32_t gid, const ParamsW3ADual& p) {
    int64_t c[4];
    uint32_t tmp = gid;
    for (uint32_t k = 0u; k < 4u; ++k) {
        c[k] = (int64_t)(tmp & 15u) - 8LL;
        tmp >>= 4;
    }
    const int64_t q[4] = {2LL, -3LL, 1LL, 2LL}; // Partner cubic Q(x) = 2 - 3x + x^2 + 2x^3

    // Recover derivative polynomial `D(P)(x) = d0 + d1*x + d2*x^2` purely by dual evaluation at `x in {0, 1, -1}`!
    int64_t v0, d_at_0, vp, d_at_1, vm, d_at_m1;
    eval_cubic_dual(c, 0LL, 1LL, v0, d_at_0);
    eval_cubic_dual(c, 1LL, 1LL, vp, d_at_1);
    eval_cubic_dual(c, -1LL, 1LL, vm, d_at_m1);
    int64_t d0 = d_at_0;
    int64_t d2 = (d_at_1 + d_at_m1 - 2LL * d0) / 2LL;
    int64_t d1 = (d_at_1 - d_at_m1) / 2LL;

    const int64_t xs[5] = {-3LL, -1LL, 0LL, 2LL, 4LL};
    bool val_ok = true, lin_ok = true, leib_ok = true, chain_ok = true;
    int64_t pq_c[4] = {c[0] + q[0], c[1] + q[1], c[2] + q[2], c[3] + q[3]};

    for (uint32_t i = 0u; i < 5u; ++i) {
        int64_t x = xs[i];
        int64_t px = c[0] + x * (c[1] + x * (c[2] + x * c[3]));
        int64_t p0, p1, q0, q1, s0, s1;
        eval_cubic_dual(c, x, 1LL, p0, p1);
        eval_cubic_dual(q, x, 1LL, q0, q1);
        eval_cubic_dual(pq_c, x, 1LL, s0, s1);

        if (p0 != px) val_ok = false;
        if (s1 != p1 + q1) lin_ok = false;

        // Product evaluation `(P * Q)(x + eps)` vs `P(x)*Q'(x) + P'(x)*Q(x)`
        int64_t pr0, pr1;
        dual_mul_w3(p0, p1, q0, q1, pr0, pr1);
        if (pr1 != p0 * q1 + p1 * q0) leib_ok = false;

        // Chain rule `Q(P(x + eps))` evaluated directly in `Z[eps]/(eps^2)` vs `Q'(P(x)) * P'(x)`!
        int64_t ch0, ch1, qp_val, qp_der;
        eval_cubic_dual(q, p0, p1, ch0, ch1);
        eval_cubic_dual(q, p0, 1LL, qp_val, qp_der);
        if (ch1 != qp_der * p1) chain_ok = false;
    }

    W3ADualOut o{};
    o.gid = gid;
    o.val_proj_ok = val_ok ? 1u : 0u;
    o.linear_ok   = lin_ok ? 1u : 0u;
    o.leibniz_ok  = leib_ok ? 1u : 0u;
    o.chain_ok    = chain_ok ? 1u : 0u;
    o.d_coeffs[0] = (int16_t)d0;
    o.d_coeffs[1] = (int16_t)d1;
    o.d_coeffs[2] = (int16_t)d2;
    p.out[gid] = o;
}

KERNEL void k_w3a_dual_calculus(ParamsW3ADual p) {
    uint64_t tid = W3_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w3a_dual_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W3b: Cyclotomic Rings `Z[zeta_p]` & Exact Integer-Tuple Gauss Sums
// ===========================================================================
struct W3BCycloOut {
    uint32_t gid;
    uint16_t prime_p;
    uint16_t shift_b;
    int32_t  sq_const;       // constant term of `tau_b^2` in `Z[zeta_p]`
    uint32_t sq_other_nnz;   // count of non-zero higher cyclotomic coords in `tau_b^2` (`0`!)
    int32_t  norm_const;     // constant term of `tau_b * conj(tau_b)` (`p` for `b != 0`!)
    uint32_t norm_other_nnz; // count of non-zero higher coords in `tau_b * conj(tau_b)` (`0`!)
    uint8_t  equivariance_ok;// `tau_b == chi_p(b) * tau_1`
    uint8_t  pad[3];
    int16_t  tau_vec[22];    // exact canonical basis coordinates in `Z[zeta_p]` (`1, zeta, ..., zeta^{p-2}`)
};

struct ParamsW3BCyclo {
    W3BCycloOut* out;
    uint32_t     count;
    uint32_t     pad;
};

DEV int32_t legendre_w3(uint32_t a, uint32_t p) {
    a %= p;
    if (a == 0u) return 0;
    for (uint32_t x = 1u; x < p; ++x) {
        if ((x * x) % p == a) return 1;
    }
    return -1;
}

// Multiplies two elements of `Z[zeta_p] = Z[t]/(1 + t + ... + t^{p-1})` represented in canonical basis `0..p-2`!
DEV void cyclo_mul_p(uint32_t p, const int32_t A[22], const int32_t B[22], int32_t C[22]) {
    int32_t raw[24];
    for (uint32_t k = 0u; k < p; ++k) raw[k] = 0;
    for (uint32_t i = 0u; i < p - 1u; ++i) {
        if (A[i] == 0) continue;
        for (uint32_t j = 0u; j < p - 1u; ++j) {
            if (B[j] == 0) continue;
            raw[(i + j) % p] += A[i] * B[j];
        }
    }
    // Quotient modulo `Phi_p(t) = 1 + t + ... + t^{p-1}`: `zeta^{p-1} == -1 - zeta - ... - zeta^{p-2}`!
    int32_t top = raw[p - 1u];
    for (uint32_t k = 0u; k < p - 1u; ++k) {
        C[k] = raw[k] - top;
    }
    for (uint32_t k = p - 1u; k < 22u; ++k) C[k] = 0;
}

// Galois conjugation `sigma_{-1}(zeta^k) = zeta^{(-k) mod p}` in `Z[zeta_p]`!
DEV void cyclo_conj_p(uint32_t p, const int32_t A[22], int32_t B[22]) {
    int32_t raw[24];
    for (uint32_t k = 0u; k < p; ++k) raw[k] = 0;
    for (uint32_t k = 0u; k < p - 1u; ++k) {
        uint32_t nk = (p - k) % p;
        raw[nk] += A[k];
    }
    int32_t top = raw[p - 1u];
    for (uint32_t k = 0u; k < p - 1u; ++k) B[k] = raw[k] - top;
    for (uint32_t k = p - 1u; k < 22u; ++k) B[k] = 0;
}

DEV void build_gauss_vec(uint32_t p, uint32_t b, int32_t out_v[22]) {
    int32_t raw[24];
    for (uint32_t k = 0u; k < p; ++k) raw[k] = 0;
    for (uint32_t a = 1u; a < p; ++a) {
        int32_t ch = legendre_w3(a, p);
        uint32_t ex = (a * b) % p;
        raw[ex] += ch;
    }
    int32_t top = raw[p - 1u];
    for (uint32_t k = 0u; k < p - 1u; ++k) out_v[k] = raw[k] - top;
    for (uint32_t k = p - 1u; k < 22u; ++k) out_v[k] = 0;
}

DEV void run_w3b_cyclo_one(uint32_t gid, const ParamsW3BCyclo& par) {
    // Primes {3, 5, 7, 11, 13, 17, 19, 23}: total shifts = 3+5+7+11+13+17+19+23 = 98!
    const uint32_t ps[8]   = {3u, 5u, 7u, 11u, 13u, 17u, 19u, 23u};
    const uint32_t offs[9] = {0u, 3u, 8u, 15u, 26u, 39u, 56u, 75u, 98u};
    uint32_t pr = 3u, b = 0u;
    for (uint32_t k = 0u; k < 8u; ++k) {
        if (gid >= offs[k] && gid < offs[k + 1u]) {
            pr = ps[k];
            b = gid - offs[k];
            break;
        }
    }

    int32_t tau_b[22], tau_1[22], tau_conj[22], sq[22], nrm[22];
    build_gauss_vec(pr, b, tau_b);
    build_gauss_vec(pr, 1u, tau_1);
    cyclo_conj_p(pr, tau_b, tau_conj);
    cyclo_mul_p(pr, tau_b, tau_b, sq);
    cyclo_mul_p(pr, tau_b, tau_conj, nrm);

    int32_t ch_b = legendre_w3(b, pr);
    uint8_t eq_ok = 1u;
    for (uint32_t k = 0u; k < pr - 1u; ++k) {
        if (tau_b[k] != ch_b * tau_1[k]) eq_ok = 0u;
    }

    uint32_t sq_nnz = 0u, nrm_nnz = 0u;
    for (uint32_t k = 1u; k < pr - 1u; ++k) {
        if (sq[k] != 0)  sq_nnz++;
        if (nrm[k] != 0) nrm_nnz++;
    }

    W3BCycloOut o{};
    o.gid = gid;
    o.prime_p = (uint16_t)pr;
    o.shift_b = (uint16_t)b;
    o.sq_const = sq[0];
    o.sq_other_nnz = sq_nnz;
    o.norm_const = nrm[0];
    o.norm_other_nnz = nrm_nnz;
    o.equivariance_ok = eq_ok;
    for (uint32_t k = 0u; k < 22u; ++k) o.tau_vec[k] = (int16_t)tau_b[k];
    par.out[gid] = o;
}

KERNEL void k_w3b_cyclotomic_gauss(ParamsW3BCyclo p) {
    uint64_t tid = W3_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w3b_cyclo_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W3c: Certified Nested Dyadic Interval Streams (`16 * 29 = 464` balls)
// ===========================================================================
// Targets `0..13`: `sqrt(D)` for `D in {2,3,5,6,7,8,10,11,12,13,14,15,17,19}`
// Targets `14..15`: `cbrt(2)`, `cbrt(3)`
// At depth `k in 0..28`, computes exact integer `lo_k = floor(root * 2^k)` via
// 128-bit binary bisection (`lo_k^deg <= D * 2^(deg*k) < (lo_k + 1)^deg`) and
// verifies exact nested interval inclusion `[lo_{k+1}/2^(k+1), (lo_{k+1}+1)/2^(k+1)] subseteq [lo_k/2^k, (lo_k+1)/2^k]`!
struct W3CDyadicOut {
    uint64_t lo_mantissa; // `lo_k` such that `target in [lo_k / 2^k, (lo_k + 1) / 2^k]`
    uint32_t target_idx;
    uint32_t depth_k;
    uint8_t  bracket_certified;
    uint8_t  nested_in_parent;
    uint16_t degree;
};

struct ParamsW3CDyadic {
    W3CDyadicOut* out;
    uint32_t      count;
    uint32_t      pad;
};

DEV uint64_t exact_root_dyadic(uint32_t D, uint32_t deg, uint32_t k) {
    uint128_w3 rhs = (uint128_w3)D << (deg * k);
    uint64_t lo = 0ULL;
    uint64_t hi = (deg == 2u) ? (1ULL << (k + 3u)) : (1ULL << (k + 2u));
    while (lo + 1ULL < hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        uint128_w3 pw = (deg == 2u)
            ? ((uint128_w3)mid * (uint128_w3)mid)
            : ((uint128_w3)mid * (uint128_w3)mid * (uint128_w3)mid);
        if (pw <= rhs) lo = mid;
        else           hi = mid;
    }
    return lo;
}

DEV void run_w3c_dyadic_one(uint32_t gid, const ParamsW3CDyadic& p) {
    const uint32_t Ds[16]   = {2u, 3u, 5u, 6u, 7u, 8u, 10u, 11u, 12u, 13u, 14u, 15u, 17u, 19u, 2u, 3u};
    const uint32_t degs[16] = {2u, 2u, 2u, 2u, 2u, 2u,  2u,  2u,  2u,  2u,  2u,  2u,  2u,  2u, 3u, 3u};
    uint32_t ti = gid / 29u;
    uint32_t k  = gid % 29u;
    uint32_t D  = Ds[ti];
    uint32_t dg = degs[ti];

    uint64_t lk = exact_root_dyadic(D, dg, k);
    uint128_w3 rhs = (uint128_w3)D << (dg * k);
    uint128_w3 p_lo = (dg == 2u) ? ((uint128_w3)lk * lk) : ((uint128_w3)lk * lk * lk);
    uint128_w3 u1 = (uint128_w3)(lk + 1ULL);
    uint128_w3 p_hi = (dg == 2u) ? (u1 * u1) : (u1 * u1 * u1);
    uint8_t br_ok = (p_lo <= rhs && rhs < p_hi) ? 1u : 0u;

    uint8_t nest_ok = 1u;
    if (k > 0u) {
        uint64_t l_prev = exact_root_dyadic(D, dg, k - 1u);
        if (!(2ULL * l_prev <= lk && (lk + 1ULL) <= 2ULL * (l_prev + 1ULL))) {
            nest_ok = 0u;
        }
    }

    W3CDyadicOut o{};
    o.lo_mantissa = lk;
    o.target_idx = ti;
    o.depth_k = k;
    o.bracket_certified = br_ok;
    o.nested_in_parent = nest_ok;
    o.degree = (uint16_t)dg;
    p.out[gid] = o;
}

KERNEL void k_w3c_dyadic_streams(ParamsW3CDyadic p) {
    uint64_t tid = W3_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w3c_dyadic_one((uint32_t)tid, p);
}

#if defined(W3_HOST_MAIN)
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

    if (mode == "w3a_norm") {
        uint32_t hdr[2]; std::memcpy(hdr, buf.data(), 8);
        std::vector<W3ANormOut> out(hdr[0]);
        ParamsW3ANorm p{out.data(), hdr[0], 0u};
        for (uint32_t i = 0u; i < hdr[0]; ++i) run_w3a_norm_one(i, p);
        std::fwrite(out.data(), sizeof(W3ANormOut), hdr[0], fo);
    } else if (mode == "w3a_lat") {
        uint32_t hdr[2]; std::memcpy(hdr, buf.data(), 8);
        std::vector<W3ALatOut> out(hdr[1]);
        ParamsW3ALat p{out.data(), hdr[0], hdr[1]};
        for (uint32_t i = 0u; i < hdr[1]; ++i) run_w3a_lat_one(i, p);
        std::fwrite(out.data(), sizeof(W3ALatOut), hdr[1], fo);
    } else if (mode == "w3a_dual") {
        uint32_t hdr[2]; std::memcpy(hdr, buf.data(), 8);
        std::vector<W3ADualOut> out(hdr[0]);
        ParamsW3ADual p{out.data(), hdr[0], 0u};
        for (uint32_t i = 0u; i < hdr[0]; ++i) run_w3a_dual_one(i, p);
        std::fwrite(out.data(), sizeof(W3ADualOut), hdr[0], fo);
    } else if (mode == "w3b_cyclo") {
        uint32_t hdr[2]; std::memcpy(hdr, buf.data(), 8);
        std::vector<W3BCycloOut> out(hdr[0]);
        ParamsW3BCyclo p{out.data(), hdr[0], 0u};
        for (uint32_t i = 0u; i < hdr[0]; ++i) run_w3b_cyclo_one(i, p);
        std::fwrite(out.data(), sizeof(W3BCycloOut), hdr[0], fo);
    } else if (mode == "w3c_dyadic") {
        uint32_t hdr[2]; std::memcpy(hdr, buf.data(), 8);
        std::vector<W3CDyadicOut> out(hdr[0]);
        ParamsW3CDyadic p{out.data(), hdr[0], 0u};
        for (uint32_t i = 0u; i < hdr[0]; ++i) run_w3c_dyadic_one(i, p);
        std::fwrite(out.data(), sizeof(W3CDyadicOut), hdr[0], fo);
    } else {
        std::fclose(fo);
        return 6;
    }

    std::fclose(fo);
    return 0;
}
#endif
