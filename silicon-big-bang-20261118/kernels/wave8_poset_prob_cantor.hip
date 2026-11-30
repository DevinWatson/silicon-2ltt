// Pure-Silicon Mathematical "Big Bang" — Wave 8 (Epochs 27..28) Kernel Suite
// (`wave8_poset_prob_cantor.hip`: General Poset Mobius / Inclusion-Exclusion,
// Exact Integer-Rational Markov Chains & Cantor Powerset Diagonalization).
//
// Zero non-integer types (`0` IEEE-754 types or instructions):
//   - Kernel W8a (`k_w8a_poset_mobius`, `TAG_POSET_MOBIUS`):
//     Inverts the binary incidence matrix `zeta[i][j] = [x_i <= x_j]` (`N <= 72`)
//     over `Z` across 8 canonical `Theory_Poset` instances (Linear Chain, Boolean
//     Subset Lattice B_6, N-Divisibility, F_2[x]-Divisibility, Subspace Lattices
//     L(F_2^3) & L(F_2^4), and Set Partition Lattices Pi_4 & Pi_5), discovering
//     Telescoping Differences, Inclusion-Exclusion `(-1)^|B\A|`, Gaussian q-Mobius
//     `(-1)^d * 2^C(d,2)`, and Partition Cumulant Mobius `(-1)^(n-1) * (n-1)!`!
//   - Kernel W8b (`k_w8b_markov_chains`, `TAG_MARKOV_PROB`):
//     Evaluates `4,096` integer-scaled rational stochastic operators `(1/D) * W`
//     (`N <= 10`, `sum_j W_{ij} == D`), verifying Markov monoid closure `sum_j (W^k)_{ij} == D^k`,
//     exact stationary eigenvector law `pi * W == D * pi`, and ergodicity vs
//     bipartite parity periodicity (`(W^8)_{ij} > 0` vs `0`)!
//   - Kernel W8c (`k_w8c_cantor_diagonal`, `TAG_CANTOR_POW`):
//     Exhaustively scans all `66,066` maps `F : Q_m -> (Q_m -> BBit)` (`m = 1..4`),
//     synthesizing the constructive Cantor anti-diagonal subset `D_F(x) = !F(x)(x)`
//     and verifying `D_F not in im(F)` (`0` surjections out of `66,066`)!
//
// Finite and fixed-width results say nothing about the zeros.

#if defined(W8_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define W8_GID() (0ULL)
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
#define W8_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

static constexpr uint32_t MAX_POSET_N = 72u;

// ===========================================================================
// Kernel W8a: Universal Poset Incidence Zeta Inversion (`zeta * mu == I_N`)
// ===========================================================================
struct W8APosetIn {
    uint32_t n;
    uint32_t top_idx;
    uint8_t  zeta[MAX_POSET_N * MAX_POSET_N]; // topologically sorted: `zeta[i][j] == 0` for `i > j`!
};

struct W8APosetOut {
    uint32_t poset_idx;
    int32_t  mu_0_top;         // `mu(hat_0, hat_1)` or `mu(0, top_idx)`
    uint8_t  left_inv_ok;      // `zeta * mu == I_N`
    uint8_t  right_inv_ok;     // `mu * zeta == I_N`
    uint8_t  mobius_transform_ok;
    uint8_t  pad;
    int32_t  mu_row0[16];      // `mu(0, 0..15)` sample values
};

struct ParamsW8APoset {
    const W8APosetIn* posets;
    W8APosetOut*      out;
    uint32_t          count;
    uint32_t          pad;
};

DEV void run_w8a_poset_one(uint32_t gid, const ParamsW8APoset& p) {
    const W8APosetIn& P = p.posets[gid];
    uint32_t n = P.n;
    int32_t mu[MAX_POSET_N][MAX_POSET_N];
    for (uint32_t i = 0u; i < n; ++i) {
        for (uint32_t j = 0u; j < n; ++j) mu[i][j] = 0;
    }

    // Upper-triangular incidence inversion: `mu[i][i] = 1`, `mu[i][j] = -sum_{i <= k < j} zeta[i][k]*mu[k][j]`?
    // Wait: computing row `i` from `j = i+1 .. n-1`: `sum_{k = i}^{j} mu[i][k] * zeta[k][j] == 0`
    // => `mu[i][j] = -sum_{k = i}^{j - 1} mu[i][k] * zeta[k][j]`!
    for (uint32_t i = 0u; i < n; ++i) {
        mu[i][i] = 1;
        for (uint32_t j = i + 1u; j < n; ++j) {
            int32_t s = 0;
            for (uint32_t k = i; k < j; ++k) {
                if (P.zeta[k * MAX_POSET_N + j] != 0u) {
                    s += mu[i][k];
                }
            }
            mu[i][j] = -s;
        }
    }

    bool l_ok = true, r_ok = true;
    for (uint32_t i = 0u; i < n; ++i) {
        for (uint32_t j = 0u; j < n; ++j) {
            int32_t sl = 0, sr = 0;
            for (uint32_t k = 0u; k < n; ++k) {
                sl += (int32_t)P.zeta[i * MAX_POSET_N + k] * mu[k][j];
                sr += mu[i][k] * (int32_t)P.zeta[k * MAX_POSET_N + j];
            }
            int32_t id_ij = (i == j) ? 1 : 0;
            if (sl != id_ij) l_ok = false;
            if (sr != id_ij) r_ok = false;
        }
    }

    // Test Poset Mobius Inversion `G(y) = sum_{x <= y} F(x)  ==>  sum_{x <= y} G(x)*mu(x, y) == F(y)`!
    int64_t F[MAX_POSET_N], G[MAX_POSET_N];
    for (uint32_t i = 0u; i < n; ++i) F[i] = (int64_t)(i * 3u + 5u) - (int64_t)((i & 3u) * 4u);
    for (uint32_t y = 0u; y < n; ++y) {
        int64_t s = 0LL;
        for (uint32_t x = 0u; x <= y; ++x) {
            if (P.zeta[x * MAX_POSET_N + y] != 0u) s += F[x];
        }
        G[y] = s;
    }
    bool tr_ok = true;
    for (uint32_t y = 0u; y < n; ++y) {
        int64_t rec = 0LL;
        for (uint32_t x = 0u; x <= y; ++x) {
            rec += G[x] * (int64_t)mu[x][y];
        }
        if (rec != F[y]) tr_ok = false;
    }

    W8APosetOut o{};
    o.poset_idx = gid;
    o.mu_0_top = mu[0][P.top_idx];
    o.left_inv_ok = l_ok ? 1u : 0u;
    o.right_inv_ok = r_ok ? 1u : 0u;
    o.mobius_transform_ok = tr_ok ? 1u : 0u;
    for (uint32_t k = 0u; k < 16u; ++k) {
        o.mu_row0[k] = (k < n) ? mu[0][k] : 0;
    }
    p.out[gid] = o;
}

KERNEL void k_w8a_poset_mobius(ParamsW8APoset p) {
    uint64_t tid = W8_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w8a_poset_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W8b: Exact Integer-Scaled Rational Markov Chains (`4,096` chains)
// ===========================================================================
struct W8BMarkovIn {
    uint32_t n_states;
    uint32_t row_denom;
    uint16_t W[10 * 10];    // `sum_j W[i*10 + j] == row_denom`
    uint32_t stat_pi[10];   // exact integer stationary weights `pi * W == row_denom * pi`!
};

struct W8BMarkovOut {
    uint32_t gid;
    uint8_t  monoid_w2_ok;      // `sum_j (W^2)_{ij} == D^2`
    uint8_t  monoid_w4_ok;      // `sum_j (W^4)_{ij} == D^4`
    uint8_t  stationary_ok;     // `pi * W == D * pi`
    uint8_t  is_ergodic_w8;     // `1` iff all entries of `W^8` are strictly `> 0`!
};

struct ParamsW8BMarkov {
    const W8BMarkovIn* chains;
    W8BMarkovOut*      out;
    uint32_t           count;
    uint32_t           pad;
};

DEV void mat10_mul(uint32_t n, const uint64_t A[10][10], const uint64_t B[10][10], uint64_t C[10][10]) {
    for (uint32_t i = 0u; i < n; ++i) {
        for (uint32_t j = 0u; j < n; ++j) {
            uint64_t s = 0ULL;
            for (uint32_t k = 0u; k < n; ++k) s += A[i][k] * B[k][j];
            C[i][j] = s;
        }
    }
}

DEV void run_w8b_markov_one(uint32_t gid, const ParamsW8BMarkov& p) {
    const W8BMarkovIn& mc = p.chains[gid];
    uint32_t n = mc.n_states;
    uint64_t D = (uint64_t)mc.row_denom;

    uint64_t W1[10][10] = {{0}}, W2[10][10] = {{0}}, W4[10][10] = {{0}}, W8[10][10] = {{0}};
    for (uint32_t i = 0u; i < n; ++i) {
        for (uint32_t j = 0u; j < n; ++j) W1[i][j] = (uint64_t)mc.W[i * 10u + j];
    }
    mat10_mul(n, W1, W1, W2);
    mat10_mul(n, W2, W2, W4);
    mat10_mul(n, W4, W4, W8);

    uint64_t D2 = D * D;
    uint64_t D4 = D2 * D2;
    bool w2_ok = true, w4_ok = true, stat_ok = true, erg = true;

    for (uint32_t i = 0u; i < n; ++i) {
        uint64_t s2 = 0ULL, s4 = 0ULL;
        for (uint32_t j = 0u; j < n; ++j) {
            s2 += W2[i][j];
            s4 += W4[i][j];
            if (W8[i][j] == 0ULL) erg = false;
        }
        if (s2 != D2) w2_ok = false;
        if (s4 != D4) w4_ok = false;
    }

    for (uint32_t j = 0u; j < n; ++j) {
        uint64_t lhs = 0ULL;
        for (uint32_t i = 0u; i < n; ++i) lhs += (uint64_t)mc.stat_pi[i] * W1[i][j];
        if (lhs != D * (uint64_t)mc.stat_pi[j]) stat_ok = false;
    }

    W8BMarkovOut o{};
    o.gid = gid;
    o.monoid_w2_ok = w2_ok ? 1u : 0u;
    o.monoid_w4_ok = w4_ok ? 1u : 0u;
    o.stationary_ok = stat_ok ? 1u : 0u;
    o.is_ergodic_w8 = erg ? 1u : 0u;
    p.out[gid] = o;
}

KERNEL void k_w8b_markov_chains(ParamsW8BMarkov p) {
    uint64_t tid = W8_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w8b_markov_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W8c: Exhaustive Cantor Powerset Diagonalization (`66,066` maps, `m = 1..4`)
// ===========================================================================
struct W8CCantorOut {
    uint32_t gid;
    uint8_t  m;
    uint8_t  diag_subset_mask;
    uint8_t  diag_missed_ok;  // `1` iff `forall x < m: F(x) != D_F`!
    uint8_t  is_surjective;   // ALWAYS `0`!
};

struct ParamsW8CCantor {
    W8CCantorOut* out;
    uint32_t      count;
    uint32_t      pad;
};

DEV void run_w8c_cantor_one(uint32_t gid, const ParamsW8CCantor& p) {
    // m=1: 2^1=2, m=2: 2^4=16, m=3: 2^9=512, m=4: 2^16=65536 (total = 66,066)
    const uint32_t offs[5] = {0u, 2u, 18u, 530u, 66066u};
    uint32_t m = 1u, code = gid;
    for (uint32_t k = 0u; k < 4u; ++k) {
        if (gid >= offs[k] && gid < offs[k + 1u]) {
            m = k + 1u;
            code = gid - offs[k];
            break;
        }
    }

    uint32_t row_mask = (1u << m) - 1u;
    uint32_t fx[4] = {0, 0, 0, 0};
    uint32_t diag = 0u;
    uint32_t seen_subsets = 0u;
    for (uint32_t x = 0u; x < m; ++x) {
        fx[x] = (code >> (x * m)) & row_mask;
        seen_subsets |= (1u << fx[x]);
        uint32_t bit_xx = (fx[x] >> x) & 1u;
        if (bit_xx == 0u) diag |= (1u << x); // `D_F(x) = !F(x)(x)`!
    }

    bool missed = true;
    for (uint32_t x = 0u; x < m; ++x) {
        if (fx[x] == diag) missed = false;
    }
    uint32_t pow_sz = 1u << m;
    uint32_t full_pow_mask = (pow_sz == 16u) ? 0xFFFFu : ((1u << pow_sz) - 1u);
    bool surj = (seen_subsets == full_pow_mask);

    W8CCantorOut o{};
    o.gid = gid;
    o.m = (uint8_t)m;
    o.diag_subset_mask = (uint8_t)diag;
    o.diag_missed_ok = missed ? 1u : 0u;
    o.is_surjective = surj ? 1u : 0u;
    p.out[gid] = o;
}

KERNEL void k_w8c_cantor_diagonal(ParamsW8CCantor p) {
    uint64_t tid = W8_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w8c_cantor_one((uint32_t)tid, p);
}

#if defined(W8_HOST_MAIN)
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

    uint32_t hdr[2];
    std::memcpy(hdr, buf.data(), 8);
    uint32_t count = hdr[0];

    if (mode == "w8a_poset") {
        const W8APosetIn* ps = reinterpret_cast<const W8APosetIn*>(buf.data() + 8);
        std::vector<W8APosetOut> out(count);
        ParamsW8APoset p{ps, out.data(), count, 0u};
        for (uint32_t i = 0u; i < count; ++i) run_w8a_poset_one(i, p);
        std::fwrite(out.data(), sizeof(W8APosetOut), count, fo);
    } else if (mode == "w8b_markov") {
        const W8BMarkovIn* ms = reinterpret_cast<const W8BMarkovIn*>(buf.data() + 8);
        std::vector<W8BMarkovOut> out(count);
        ParamsW8BMarkov p{ms, out.data(), count, 0u};
        for (uint32_t i = 0u; i < count; ++i) run_w8b_markov_one(i, p);
        std::fwrite(out.data(), sizeof(W8BMarkovOut), count, fo);
    } else if (mode == "w8c_cantor") {
        std::vector<W8CCantorOut> out(count);
        ParamsW8CCantor p{out.data(), count, 0u};
        for (uint32_t i = 0u; i < count; ++i) run_w8c_cantor_one(i, p);
        std::fwrite(out.data(), sizeof(W8CCantorOut), count, fo);
    } else {
        std::fclose(fo);
        return 6;
    }

    std::fclose(fo);
    return 0;
}
#endif
