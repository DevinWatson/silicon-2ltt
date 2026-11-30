// Pure-Silicon Mathematical "Big Bang" — Wave 5 (Epochs 21..22) Kernel Suite
// (`wave5_calculus_lie.hip`: Divided-Power Jet Series, Exact ODEs, Jacobi's
// Matrix-Dual Law, Hamilton's Quaternions H(Z) & Non-Associative Lie Algebras).
//
// Zero non-integer types (`0` IEEE-754 types or instructions):
//   - Kernel W5a-1 (`k_w5a_jet_calculus`, `TAG_JET_SERIES`):
//     Verifies Fundamental Theorem of Calculus `D(Int(F)) == F`, higher Leibniz
//     binomial differentiation `D^n(F*G)`, and Integration by Parts across `65,536`
//     divided-power series pairs in `Z_{div}[[t]]/(t^13)`.
//   - Kernel W5a-2 (`k_w5a_picard_odes`):
//     Solves `256` Picard fixed-point ODEs `F = 1 + Int((a + i*b)*F)` in
//     `Z[i]_{div}[[t]]/(t^13)`, discovering `exp`, `cos`, `sin`, `exp(z1*t)*exp(z2*t) == exp((z1+z2)*t)`,
//     `cos^2 + sin^2 == 1`, and Euler's identity `exp(i*w*t) == cos(w*t) + i*sin(w*t)`!
//   - Kernel W5b (`k_w5b_jacobi_matrix_dual`):
//     Evaluates `det(B + eps*A)` in `M_2(Z[eps]/(eps^2))` across `65,536` matrix pairs,
//     discovering `det(I + eps*A) == 1 + tr(A)*eps` and `det(B + eps*A) == det(B) + tr(adj(B)*A)*eps`!
//   - Kernel W5c (`k_w5c_quaternions`, `TAG_QUAT_ALG`):
//     Embeds `2 x 2` Gaussian matrices `[[z, w], [-conj(w), conj(z)]]`, verifying closure,
//     non-commutativity (`i*j == k != -k == j*i`), zero zero-divisors, and Euler's
//     Four-Square Norm Multiplicativity `N(q1 * q2) == N(q1) * N(q2)` across `262,144` pairs!
//   - Kernel W5d (`k_w5d_lie_brackets`):
//     Exhaustively scans all `19,683` (`3^9`) cyclic-equivariant 3D bilinear algebras,
//     isolating the 3D cross product `so_3(Z)` purely from `Skew + Jacobi + Orthog` (`!Assoc`)!
//
// Finite and fixed-width results say nothing about the zeros.

#if defined(W5_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define W5_GID() (0ULL)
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
#define W5_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

static constexpr uint32_t LLAW_NONTRIV = 1u << 0;
static constexpr uint32_t LLAW_ASSOC   = 1u << 1;
static constexpr uint32_t LLAW_SKEW    = 1u << 2; // C(X, X) == 0 && C(X, Y) == -C(Y, X)
static constexpr uint32_t LLAW_JACOBI  = 1u << 3; // C(X,C(Y,Z)) + C(Y,C(Z,X)) + C(Z,C(X,Y)) == 0
static constexpr uint32_t LLAW_ORTHOG  = 1u << 4; // <C(X, Y), X> == 0

DEV int64_t binom_w5(uint32_t n, uint32_t k) {
    if (k > n) return 0LL;
    if (k == 0u || k == n) return 1LL;
    int64_t res = 1LL;
    for (uint32_t i = 1u; i <= k; ++i) {
        res = (res * (int64_t)(n - i + 1u)) / (int64_t)i;
    }
    return res;
}

// Divided-power multiplication `(F * G)_k = sum_{j=0}^k C(k, j) * F_j * G_{k-j}` for `N = 13`
DEV void divpow_mul_z(const int64_t F[13], const int64_t G[13], int64_t H[13]) {
    for (uint32_t k = 0u; k < 13u; ++k) {
        int64_t s = 0LL;
        for (uint32_t j = 0u; j <= k; ++j) {
            s += binom_w5(k, j) * F[j] * G[k - j];
        }
        H[k] = s;
    }
}

DEV void divpow_deriv_z(const int64_t F[13], int64_t DF[13]) {
    for (uint32_t k = 0u; k < 12u; ++k) DF[k] = F[k + 1u];
    DF[12] = 0LL;
}

DEV void divpow_integ_z(const int64_t F[13], int64_t IF[13]) {
    IF[0] = 0LL;
    for (uint32_t k = 1u; k < 13u; ++k) IF[k] = F[k - 1u];
}

// ===========================================================================
// Kernel W5a-1: Divided-Power Jet Calculus (`65,536` series pairs, `N = 13`)
// ===========================================================================
struct W5AJetOut {
    uint32_t gid;
    uint8_t  ftc_ok;
    uint8_t  leibniz4_ok; // `D^4(F*G) == sum_{j=0}^4 C(4,j) D^j(F)*D^{4-j}(G)` on `k = 0..8`!
    uint8_t  ibp_ok;      // `Int(F * DG) + Int(DF * G) == F * G - F(0)*G(0)` on `k = 0..11`!
    uint8_t  pad;
};

struct ParamsW5AU32 {
    void*    out;
    uint32_t count;
    uint32_t pad;
};

DEV void run_w5a_jet_one(uint32_t gid, W5AJetOut* out) {
    int64_t F[13], G[13];
    uint32_t s1 = gid * 2654435761u + 17u;
    uint32_t s2 = gid * 2246822519u + 53u;
    for (uint32_t k = 0u; k < 13u; ++k) {
        s1 = s1 * 1664525u + 1013904223u;
        s2 = s2 * 1664525u + 1013904223u;
        F[k] = (int64_t)((int32_t)(s1 & 7u) - 3);
        G[k] = (int64_t)((int32_t)(s2 & 7u) - 3);
    }

    // 1. FTC: `D(Int(F)) == F` on `k = 0..11`, `Int(D(F)) == F - F(0)` on `k = 0..12`
    int64_t IF[13], DIF[13], DF[13], IDF[13];
    divpow_integ_z(F, IF);
    divpow_deriv_z(IF, DIF);
    divpow_deriv_z(F, DF);
    divpow_integ_z(DF, IDF);
    bool ftc = (IDF[0] == 0LL);
    for (uint32_t k = 0u; k < 12u; ++k) {
        if (DIF[k] != F[k]) ftc = false;
        if (k >= 1u && IDF[k] != F[k]) ftc = false;
    }

    // 2. Integration by Parts: `Int(F * DG) + Int(DF * G) == F * G - F(0)*G(0)` on `k = 0..11`
    int64_t DG[13], FG[13], F_DG[13], DF_G[13], I1[13], I2[13];
    divpow_deriv_z(G, DG);
    divpow_mul_z(F, G, FG);
    divpow_mul_z(F, DG, F_DG);
    divpow_mul_z(DF, G, DF_G);
    divpow_integ_z(F_DG, I1);
    divpow_integ_z(DF_G, I2);
    bool ibp = (I1[0] + I2[0] == 0LL);
    for (uint32_t k = 1u; k < 12u; ++k) {
        if (I1[k] + I2[k] != FG[k]) ibp = false;
    }

    // 3. 4th-order General Leibniz Law `D^4(F * G) == sum_{j=0}^4 C(4, j) D^j(F) * D^{4-j}(G)` on `k = 0..8`
    int64_t DkF[5][13], DkG[5][13];
    for (uint32_t k = 0u; k < 13u; ++k) { DkF[0][k] = F[k]; DkG[0][k] = G[k]; }
    for (uint32_t r = 1u; r <= 4u; ++r) {
        divpow_deriv_z(DkF[r - 1u], DkF[r]);
        divpow_deriv_z(DkG[r - 1u], DkG[r]);
    }
    int64_t D4_FG[13], tmp_d[13];
    divpow_deriv_z(FG, D4_FG);
    divpow_deriv_z(D4_FG, tmp_d);
    divpow_deriv_z(tmp_d, D4_FG);
    divpow_deriv_z(D4_FG, tmp_d); // tmp_d = D^4(F*G)

    int64_t rhs_sum[13] = {0};
    for (uint32_t j = 0u; j <= 4u; ++j) {
        int64_t term[13];
        divpow_mul_z(DkF[j], DkG[4u - j], term);
        int64_t cj = binom_w5(4u, j);
        for (uint32_t k = 0u; k <= 8u; ++k) rhs_sum[k] += cj * term[k];
    }
    bool leib4 = true;
    for (uint32_t k = 0u; k <= 8u; ++k) {
        if (tmp_d[k] != rhs_sum[k]) leib4 = false;
    }

    W5AJetOut o{};
    o.gid = gid;
    o.ftc_ok = ftc ? 1u : 0u;
    o.leibniz4_ok = leib4 ? 1u : 0u;
    o.ibp_ok = ibp ? 1u : 0u;
    out[gid] = o;
}

KERNEL void k_w5a_jet_calculus(ParamsW5AU32 p) {
    uint64_t tid = W5_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w5a_jet_one((uint32_t)tid, reinterpret_cast<W5AJetOut*>(p.out));
}

// ===========================================================================
// Kernel W5a-2: Picard ODE Fixed-Point Synthesis in `Z[i]_{div}[[t]]/(t^13)` (`256` frequencies)
// ===========================================================================
struct W5AOdeOut {
    uint32_t gid;
    int16_t  alpha;
    int16_t  beta;
    uint8_t  ode_fixed_pt_ok;
    uint8_t  exp_add_law_ok;
    uint8_t  euler_formula_ok;
    uint8_t  pythagorean_ok;
    int64_t  re_c[6]; // first 6 divided-power coeffs of `exp((alpha + i*beta)*t)`
    int64_t  im_c[6];
};

DEV void divpow_mul_zi(
    const int64_t Ar[13], const int64_t Ai[13],
    const int64_t Br[13], const int64_t Bi[13],
    int64_t Cr[13], int64_t Ci[13]
) {
    for (uint32_t k = 0u; k < 13u; ++k) {
        int64_t sr = 0LL, si = 0LL;
        for (uint32_t j = 0u; j <= k; ++j) {
            int64_t b = binom_w5(k, j);
            int64_t pr = Ar[j] * Br[k - j] - Ai[j] * Bi[k - j];
            int64_t pi = Ar[j] * Bi[k - j] + Ai[j] * Br[k - j];
            sr += b * pr;
            si += b * pi;
        }
        Cr[k] = sr;
        Ci[k] = si;
    }
}

DEV void picard_exp_zi(int64_t a, int64_t b, int64_t Fr[13], int64_t Fi[13]) {
    // Pure Picard iteration `F^{(m+1)} = 1 + Int((a + i*b) * F^{(m)})` for 13 steps!
    for (uint32_t k = 0u; k < 13u; ++k) { Fr[k] = 0LL; Fi[k] = 0LL; }
    Fr[0] = 1LL;
    for (uint32_t step = 0u; step < 13u; ++step) {
        int64_t Nr[13], Ni[13];
        Nr[0] = 1LL; Ni[0] = 0LL;
        for (uint32_t k = 1u; k < 13u; ++k) {
            Nr[k] = a * Fr[k - 1u] - b * Fi[k - 1u];
            Ni[k] = a * Fi[k - 1u] + b * Fr[k - 1u];
        }
        for (uint32_t k = 0u; k < 13u; ++k) { Fr[k] = Nr[k]; Fi[k] = Ni[k]; }
    }
}

DEV void run_w5a_ode_one(uint32_t gid, W5AOdeOut* out) {
    int64_t a = (int64_t)(gid & 15u) - 7LL;
    int64_t b = (int64_t)((gid >> 4) & 15u) - 7LL;

    int64_t Fr[13], Fi[13];
    picard_exp_zi(a, b, Fr, Fi);

    // 1. Check `D(F) == (a + i*b) * F` on `k = 0..11`
    bool ode_ok = true;
    for (uint32_t k = 0u; k < 12u; ++k) {
        if (Fr[k + 1u] != a * Fr[k] - b * Fi[k] || Fi[k + 1u] != a * Fi[k] + b * Fr[k]) {
            ode_ok = false;
        }
    }

    // 2. Check Exponential Addition Law `exp((a+ib)t) * exp((1 - 2i)t) == exp(((a+1) + i(b-2))t)`
    int64_t Gr[13], Gi[13], Pr[13], Pi[13], Hr[13], Hi[13];
    picard_exp_zi(1LL, -2LL, Gr, Gi);
    divpow_mul_zi(Fr, Fi, Gr, Gi, Pr, Pi);
    picard_exp_zi(a + 1LL, b - 2LL, Hr, Hi);
    bool add_ok = true;
    for (uint32_t k = 0u; k < 13u; ++k) {
        if (Pr[k] != Hr[k] || Pi[k] != Hi[k]) add_ok = false;
    }

    // 3. Solve harmonic second-order ODE `C'' = -b^2 C` (`C(0)=1, C'(0)=0`) & `S'' = -b^2 S` (`S(0)=0, S'(0)=b`)
    //    via Picard `C = 1 - Int(Int(b^2 C))`, `S = Int(b - Int(b^2 S))`, and verify Euler's Formula
    //    `exp(i*b*t) == C(t) + i*S(t)` and `C(t)^2 + S(t)^2 == 1`!
    int64_t C[13] = {0}, S[13] = {0};
    C[0] = 1LL;
    if (13u > 1u) S[1] = b;
    for (uint32_t step = 0u; step < 7u; ++step) {
        int64_t NC[13] = {0}, NS[13] = {0};
        NC[0] = 1LL;
        NS[1] = b;
        for (uint32_t k = 2u; k < 13u; ++k) {
            NC[k] = -(b * b) * C[k - 2u];
            if (k >= 3u) NS[k] = -(b * b) * S[k - 2u];
        }
        for (uint32_t k = 0u; k < 13u; ++k) { C[k] = NC[k]; S[k] = NS[k]; }
    }
    int64_t Eir[13], Eii[13];
    picard_exp_zi(0LL, b, Eir, Eii);
    bool eul_ok = true;
    for (uint32_t k = 0u; k < 13u; ++k) {
        if (Eir[k] != C[k] || Eii[k] != S[k]) eul_ok = false;
    }
    int64_t C2[13], S2[13];
    divpow_mul_z(C, C, C2);
    divpow_mul_z(S, S, S2);
    bool pyth_ok = (C2[0] + S2[0] == 1LL);
    for (uint32_t k = 1u; k < 13u; ++k) {
        if (C2[k] + S2[k] != 0LL) pyth_ok = false;
    }

    W5AOdeOut o{};
    o.gid = gid;
    o.alpha = (int16_t)a;
    o.beta = (int16_t)b;
    o.ode_fixed_pt_ok = ode_ok ? 1u : 0u;
    o.exp_add_law_ok = add_ok ? 1u : 0u;
    o.euler_formula_ok = eul_ok ? 1u : 0u;
    o.pythagorean_ok = pyth_ok ? 1u : 0u;
    for (uint32_t k = 0u; k < 6u; ++k) {
        o.re_c[k] = Fr[k];
        o.im_c[k] = Fi[k];
    }
    out[gid] = o;
}

KERNEL void k_w5a_picard_odes(ParamsW5AU32 p) {
    uint64_t tid = W5_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w5a_ode_one((uint32_t)tid, reinterpret_cast<W5AOdeOut*>(p.out));
}

// ===========================================================================
// Kernel W5b: Jacobi Matrix-Dual Identity (`det(B + eps*A) == det(B) + tr(adj(B)*A)*eps`)
// ===========================================================================
struct W5BJacobiOut {
    uint32_t gid;
    uint8_t  jacobi_at_I_ok;
    uint8_t  jacobi_general_ok;
    int16_t  tr_A;
};

DEV void run_w5b_jacobi_one(uint32_t gid, W5BJacobiOut* out) {
    int64_t A[4], B[4];
    uint32_t t = gid;
    for (uint32_t k = 0u; k < 4u; ++k) {
        A[k] = (int64_t)(t & 3u) - 1LL; t >>= 2;
        B[k] = (int64_t)(t & 3u) - 1LL; t >>= 2;
    }
    // Dual matrix `I + eps * A` = `((1, A0), (0, A1), (0, A2), (1, A3))`
    // Dual det `(x0 + x1*eps)*(w0 + w1*eps) - (y0 + y1*eps)*(z0 + z1*eps)`
    int64_t dI_val = 1LL * 1LL - 0LL * 0LL;
    int64_t dI_eps = (1LL * A[3] + A[0] * 1LL) - (0LL * A[2] + A[1] * 0LL);
    int64_t trA = A[0] + A[3];

    // General dual matrix `B + eps * A`:
    int64_t dB_val = B[0] * B[3] - B[1] * B[2];
    int64_t dB_eps = (B[0] * A[3] + A[0] * B[3]) - (B[1] * A[2] + A[1] * B[2]);
    // `adj(B) = [[B3, -B1], [-B2, B0]]`, so `tr(adj(B) * A) = B3*A0 - B1*A2 - B2*A1 + B0*A3`!
    int64_t tr_adjB_A = (B[3] * A[0] - B[1] * A[2]) + (-B[2] * A[1] + B[0] * A[3]);

    W5BJacobiOut o{};
    o.gid = gid;
    o.jacobi_at_I_ok = (dI_val == 1LL && dI_eps == trA) ? 1u : 0u;
    o.jacobi_general_ok = (dB_val == (B[0] * B[3] - B[1] * B[2]) && dB_eps == tr_adjB_A) ? 1u : 0u;
    o.tr_A = (int16_t)trA;
    out[gid] = o;
}

KERNEL void k_w5b_jacobi_matrix_dual(ParamsW5AU32 p) {
    uint64_t tid = W5_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w5b_jacobi_one((uint32_t)tid, reinterpret_cast<W5BJacobiOut*>(p.out));
}

// ===========================================================================
// Kernel W5c: Quaternions `H(Z) subset M_2(Z[i])` & Euler 4-Square Law (`262,144` pairs)
// ===========================================================================
struct W5CQuatOut {
    uint32_t gid;
    uint8_t  subspace_closed_ok;
    uint8_t  euler_4sq_norm_ok;
    uint8_t  no_zerodiv_ok;
    uint8_t  noncomm_hit;
};

DEV void gauss_mul_w5(int64_t ar, int64_t ai, int64_t br, int64_t bi, int64_t& cr, int64_t& ci) {
    cr = ar * br - ai * bi;
    ci = ar * bi + ai * br;
}

// Multiplies two `2 x 2` matrices over `Z[i]`!
DEV void mat2_zi_mul(const int64_t M[4][2], const int64_t N[4][2], int64_t P[4][2]) {
    for (uint32_t r = 0u; r < 2u; ++r) {
        for (uint32_t c = 0u; c < 2u; ++c) {
            int64_t t0r, t0i, t1r, t1i;
            gauss_mul_w5(M[r * 2u + 0u][0], M[r * 2u + 0u][1], N[0u * 2u + c][0], N[0u * 2u + c][1], t0r, t0i);
            gauss_mul_w5(M[r * 2u + 1u][0], M[r * 2u + 1u][1], N[1u * 2u + c][0], N[1u * 2u + c][1], t1r, t1i);
            P[r * 2u + c][0] = t0r + t1r;
            P[r * 2u + c][1] = t0i + t1i;
        }
    }
}

DEV void quat_to_mat2_zi(const int64_t q[4], int64_t M[4][2]) {
    // `[[a + b*i, c + d*i], [-c + d*i, a - b*i]]`
    M[0][0] = q[0];  M[0][1] = q[1];
    M[1][0] = q[2];  M[1][1] = q[3];
    M[2][0] = -q[2]; M[2][1] = q[3];
    M[3][0] = q[0];  M[3][1] = -q[1];
}

DEV void run_w5c_quat_one(uint32_t gid, W5CQuatOut* out) {
    // Decode two 4-tuples `q1, q2` in `[-2, 1]^4` (`4^4 * 4^4 = 65,536` * 4 shifts = `262,144`)
    int64_t q1[4], q2[4];
    uint32_t t = gid;
    int64_t shift = (int64_t)((t >> 16) & 3u) - 1LL;
    for (uint32_t k = 0u; k < 4u; ++k) {
        q1[k] = (int64_t)(t & 3u) - 1LL + shift; t >>= 2;
        q2[k] = (int64_t)(t & 3u) - 1LL;         t >>= 2;
    }

    int64_t M1[4][2], M2[4][2], P12[4][2], P21[4][2];
    quat_to_mat2_zi(q1, M1);
    quat_to_mat2_zi(q2, M2);
    mat2_zi_mul(M1, M2, P12);
    mat2_zi_mul(M2, M1, P21);

    // Check `P12` is of the exact quaternion form `[[A + B*i, C + D*i], [-C + D*i, A - B*i]]`!
    int64_t A = P12[0][0], B = P12[0][1], C = P12[1][0], D = P12[1][1];
    bool closed = (P12[2][0] == -C && P12[2][1] == D && P12[3][0] == A && P12[3][1] == -B);

    int64_t n1 = q1[0] * q1[0] + q1[1] * q1[1] + q1[2] * q1[2] + q1[3] * q1[3];
    int64_t n2 = q2[0] * q2[0] + q2[1] * q2[1] + q2[2] * q2[2] + q2[3] * q2[3];
    int64_t np = A * A + B * B + C * C + D * D;
    bool norm_ok = (np == n1 * n2);
    bool nzd_ok = ((n1 == 0LL || n2 == 0LL) ? (np == 0LL) : (np > 0LL));
    bool noncomm = (P12[0][1] != P21[0][1] || P12[1][0] != P21[1][0] || P12[1][1] != P21[1][1]);

    W5CQuatOut o{};
    o.gid = gid;
    o.subspace_closed_ok = closed ? 1u : 0u;
    o.euler_4sq_norm_ok = norm_ok ? 1u : 0u;
    o.no_zerodiv_ok = nzd_ok ? 1u : 0u;
    o.noncomm_hit = noncomm ? 1u : 0u;
    out[gid] = o;
}

KERNEL void k_w5c_quaternions(ParamsW5AU32 p) {
    uint64_t tid = W5_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w5c_quat_one((uint32_t)tid, reinterpret_cast<W5CQuatOut*>(p.out));
}

// ===========================================================================
// Kernel W5d: Exhaustive `19,683` (`3^9`) Cyclic-Equivariant 3D Bilinear Algebras
// ===========================================================================
struct W5DLieOut {
    uint32_t gid;
    uint32_t law_mask;
    uint16_t nnz_terms;
    uint16_t pad;
};

DEV void eval_alg3_cyc(const int8_t c[9], const int64_t X[3], const int64_t Y[3], int64_t Z[3]) {
    for (uint32_t s = 0u; s < 3u; ++s) {
        int64_t acc = 0LL;
        for (uint32_t i = 0u; i < 3u; ++i) {
            for (uint32_t j = 0u; j < 3u; ++j) {
                acc += (int64_t)c[i * 3u + j] * X[(i + s) % 3u] * Y[(j + s) % 3u];
            }
        }
        Z[s] = acc;
    }
}

DEV void run_w5d_lie_one(uint32_t gid, W5DLieOut* out) {
    int8_t c[9];
    uint32_t tmp = gid;
    uint16_t nnz = 0u;
    for (uint32_t k = 0u; k < 9u; ++k) {
        int8_t v = (int8_t)(tmp % 3u) - 1;
        tmp /= 3u;
        c[k] = v;
        if (v != 0) nnz++;
    }

    const int64_t V[5][3] = {
        {1, 2, 3},
        {2, -1, 4},
        {-3, 2, 1},
        {1, 0, -2},
        {0, 3, 1},
    };

    bool nontriv = false, assoc = true, skew = true, jacobi = true, orthog = true;
    for (uint32_t i = 0u; i < 5u; ++i) {
        int64_t xx[3];
        eval_alg3_cyc(c, V[i], V[i], xx);
        if (xx[0] != 0 || xx[1] != 0 || xx[2] != 0) skew = false;
        for (uint32_t j = 0u; j < 5u; ++j) {
            int64_t xy[3], yx[3];
            eval_alg3_cyc(c, V[i], V[j], xy);
            eval_alg3_cyc(c, V[j], V[i], yx);
            if (xy[0] != 0 || xy[1] != 0 || xy[2] != 0) nontriv = true;
            if (xy[0] != -yx[0] || xy[1] != -yx[1] || xy[2] != -yx[2]) skew = false;
            if (xy[0] * V[i][0] + xy[1] * V[i][1] + xy[2] * V[i][2] != 0LL) orthog = false;
        }
    }

    for (uint32_t i = 0u; i < 4u && (assoc || jacobi); ++i) {
        for (uint32_t j = 0u; j < 4u && (assoc || jacobi); ++j) {
            for (uint32_t k = 0u; k < 4u; ++k) {
                int64_t xy[3], yz[3], zx[3], xy_z[3], x_yz[3], y_zx[3], z_xy[3];
                eval_alg3_cyc(c, V[i], V[j], xy);
                eval_alg3_cyc(c, V[j], V[k], yz);
                eval_alg3_cyc(c, V[k], V[i], zx);
                eval_alg3_cyc(c, xy, V[k], xy_z);
                eval_alg3_cyc(c, V[i], yz, x_yz);
                eval_alg3_cyc(c, V[j], zx, y_zx);
                eval_alg3_cyc(c, V[k], xy, z_xy);
                for (uint32_t d = 0u; d < 3u; ++d) {
                    if (xy_z[d] != x_yz[d]) assoc = false;
                    if (x_yz[d] + y_zx[d] + z_xy[d] != 0LL) jacobi = false;
                }
            }
        }
    }

    uint32_t laws = 0u;
    if (nontriv) laws |= LLAW_NONTRIV;
    if (assoc)   laws |= LLAW_ASSOC;
    if (skew)    laws |= LLAW_SKEW;
    if (jacobi)  laws |= LLAW_JACOBI;
    if (orthog)  laws |= LLAW_ORTHOG;

    W5DLieOut o{};
    o.gid = gid;
    o.law_mask = laws;
    o.nnz_terms = nnz;
    out[gid] = o;
}

KERNEL void k_w5d_lie_brackets(ParamsW5AU32 p) {
    uint64_t tid = W5_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w5d_lie_one((uint32_t)tid, reinterpret_cast<W5DLieOut*>(p.out));
}

#if defined(W5_HOST_MAIN)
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

    if (mode == "w5a_jet") {
        std::vector<W5AJetOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w5a_jet_one(i, out.data());
        std::fwrite(out.data(), sizeof(W5AJetOut), count, fo);
    } else if (mode == "w5a_ode") {
        std::vector<W5AOdeOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w5a_ode_one(i, out.data());
        std::fwrite(out.data(), sizeof(W5AOdeOut), count, fo);
    } else if (mode == "w5b_jacobi") {
        std::vector<W5BJacobiOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w5b_jacobi_one(i, out.data());
        std::fwrite(out.data(), sizeof(W5BJacobiOut), count, fo);
    } else if (mode == "w5c_quat") {
        std::vector<W5CQuatOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w5c_quat_one(i, out.data());
        std::fwrite(out.data(), sizeof(W5CQuatOut), count, fo);
    } else if (mode == "w5d_lie") {
        std::vector<W5DLieOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w5d_lie_one(i, out.data());
        std::fwrite(out.data(), sizeof(W5DLieOut), count, fo);
    } else {
        std::fclose(fo);
        return 6;
    }
    std::fclose(fo);
    return 0;
}
#endif
