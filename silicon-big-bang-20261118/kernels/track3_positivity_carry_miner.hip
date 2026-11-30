// Pure-Silicon Mathematical "Big Bang" — Track 3 (Epochs 53..54) Kernel Suite
// (`kernels/track3_positivity_carry_miner.hip`: Open GPU 262,144-Vector Dyadic
// Weil Explicit-Formula Positivity Miner across 6 Growing Widths, Kummer's
// Binary Carry-Valuation Theorem, Carry-Save Convergence, and Exact Newton-Li
// Critical-Circle Moment Positivity across 2,612 Smooth Genus-2 Curves).
//
// Zero non-integer types or instructions exist anywhere in this file.
// Mandatory Scope Note: Finite and fixed-width results say nothing about the
// zeros of zeta(s) over Q; function-field positivity applies strictly to curves
// over F_p, and no route to RH is claimed.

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
// Kernel 3A: Open 262,144-Vector Dyadic-Interval Weil Quadratic Form Miner
//   Sweeps all `8^6 = 262,144` non-zero integer test vectors `c in {-3..+4}^6 \ {0}`
//   across `6` growing-width `6 x 6` dyadic-interval Weil matrices (`scale = 2^20`),
//   computing exact certified interval lower bounds:
//     `Q_lo^{(w)}(c) = sum_{i,j=0}^5 min(c_i * c_j * L_{ij}, c_i * c_j * U_{ij})`
//   plus `6 x 6` interval `LDL^T` pivot verification on Thread 0!
// ===========================================================================
static constexpr uint32_t T3_N_WIDTHS = 6u;
static constexpr uint32_t T3_DIM      = 6u;

struct T3aVecOut {
    int64_t  q_lower[T3_N_WIDTHS]; // certified lower bound at each width `w = 0..5`
    uint32_t norm_sq;              // `||c||_2^2 > 0`
    uint32_t all_widths_pos_ok;    // `1` iff `q_lower[w] > 0` for all `w = 0..5`!
};
static_assert(sizeof(T3aVecOut) == 56, "T3aVecOut must be 56 bytes");

struct T3aWidthSummary {
    int64_t  ldlt_min_pivots[T3_N_WIDTHS]; // minimum interval `LDL^T` lower pivot (`scale 2^20`)
    uint32_t widths_ldlt_certified_pd;     // `6 / 6`
    uint32_t pad;
};
static_assert(sizeof(T3aWidthSummary) == 56, "T3aWidthSummary must be 56 bytes");

struct ParamsT3a {
    const int64_t*   weil_lo; // `6 * 36 = 216` entries (`scale = 2^20`)
    const int64_t*   weil_hi; // `6 * 36 = 216` entries (`scale = 2^20`)
    T3aVecOut*       vec_out; // `262,144` entries
    T3aWidthSummary* summary;
    uint32_t         n_vecs;
    uint32_t         pad;
};

KERNEL void k_t3a_weil_testfn_positivity_miner(ParamsT3a p) {
#if defined(BB_HOST_MAIN)
    const unsigned int n_th = 16u;
    std::vector<std::thread> workers;
    workers.reserve(n_th);
    for (unsigned int tid = 0u; tid < n_th; ++tid) {
        workers.emplace_back([&, tid]() {
            for (uint32_t gid = tid; gid < p.n_vecs; gid += n_th) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_vecs) {
        {
#endif
                int64_t c[T3_DIM];
                uint32_t nsq = 0u;
                for (uint32_t k = 0u; k < T3_DIM; ++k) {
                    int64_t ck = (int64_t)((gid >> (3u * k)) & 7u) - 3LL;
                    c[k] = ck;
                    nsq += (uint32_t)(ck * ck);
                }
                // Remap the unique all-zero slot (`nsq == 0`) to `(1, 1, 1, 1, 1, 1)`
                if (nsq == 0u) {
                    for (uint32_t k = 0u; k < T3_DIM; ++k) c[k] = 1LL;
                    nsq = T3_DIM;
                }

                T3aVecOut vo = {};
                vo.norm_sq = nsq;
                bool all_pos = true;
                for (uint32_t w = 0u; w < T3_N_WIDTHS; ++w) {
                    const int64_t* Lw = p.weil_lo + w * 36u;
                    const int64_t* Uw = p.weil_hi + w * 36u;
                    int64_t q_lo = 0LL;
                    for (uint32_t i = 0u; i < T3_DIM; ++i) {
                        for (uint32_t j = 0u; j < T3_DIM; ++j) {
                            int64_t cij = c[i] * c[j];
                            int64_t t_lo = cij * Lw[i * T3_DIM + j];
                            int64_t t_hi = cij * Uw[i * T3_DIM + j];
                            q_lo += (t_lo < t_hi) ? t_lo : t_hi;
                        }
                    }
                    vo.q_lower[w] = q_lo;
                    if (q_lo <= 0LL) all_pos = false;
                }
                vo.all_widths_pos_ok = all_pos ? 1u : 0u;
                p.vec_out[gid] = vo;

                // Thread 0 performs rigorous `6 x 6` directed-rounding interval `LDL^T` (`scale = 2^20`)!
                if (gid == 0u) {
                    const int64_t SW = 1048576LL;
                    auto iv_mul = [&](int64_t a0, int64_t a1, int64_t b0, int64_t b1, int64_t& o0, int64_t& o1) {
                        int64_t p0 = a0 * b0, p1 = a0 * b1, p2 = a1 * b0, p3 = a1 * b1;
                        int64_t mn = p0; if (p1 < mn) mn = p1; if (p2 < mn) mn = p2; if (p3 < mn) mn = p3;
                        int64_t mx = p0; if (p1 > mx) mx = p1; if (p2 > mx) mx = p2; if (p3 > mx) mx = p3;
                        o0 = mn >> 20;
                        o1 = (mx + SW - 1LL) >> 20;
                    };
                    auto iv_div_pos = [&](int64_t a0, int64_t a1, int64_t d0, int64_t d1, int64_t& o0, int64_t& o1) {
                        int64_t n0 = a0 * SW, n1 = a1 * SW;
                        int64_t q0 = (n0 >= 0LL) ? (n0 / d1) : ((n0 - d0 + 1LL) / d0);
                        int64_t q1 = (n1 >= 0LL) ? ((n1 + d0 - 1LL) / d0) : (n1 / d1);
                        o0 = q0;
                        o1 = q1;
                    };

                    T3aWidthSummary sm = {};
                    uint32_t w_cert = 0u;
                    for (uint32_t w = 0u; w < T3_N_WIDTHS; ++w) {
                        int64_t Lo[6][6], Hi[6][6];
                        for (uint32_t r = 0u; r < 6u; ++r) {
                            for (uint32_t cl = 0u; cl < 6u; ++cl) {
                                Lo[r][cl] = p.weil_lo[w * 36u + r * 6u + cl];
                                Hi[r][cl] = p.weil_hi[w * 36u + r * 6u + cl];
                            }
                        }
                        int64_t min_piv = Lo[0][0];
                        bool w_ok = true;
                        for (uint32_t k = 0u; k < 6u; ++k) {
                            int64_t d0 = Lo[k][k], d1 = Hi[k][k];
                            if (d0 <= 0LL) { w_ok = false; break; }
                            if (d0 < min_piv) min_piv = d0;
                            for (uint32_t i = k + 1u; i < 6u; ++i) {
                                int64_t lik0, lik1;
                                iv_div_pos(Lo[i][k], Hi[i][k], d0, d1, lik0, lik1);
                                for (uint32_t j = k + 1u; j < 6u; ++j) {
                                    int64_t sub0, sub1;
                                    iv_mul(lik0, lik1, Lo[k][j], Hi[k][j], sub0, sub1);
                                    Lo[i][j] -= sub1;
                                    Hi[i][j] -= sub0;
                                }
                            }
                        }
                        sm.ldlt_min_pivots[w] = w_ok ? min_piv : -1LL;
                        if (w_ok) ++w_cert;
                    }
                    sm.widths_ldlt_certified_pd = w_cert;
                    p.summary[0] = sm;
                }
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
// Kernel 3B: Kummer's Carry-Valuation Identity (`65,536` pairs), Carry-Save
// Convergence Depth, and Exact Integer Newton-Fejer-Li Moment Positivity
// across `2,612` Smooth Genus-2 Curves over `F_3, F_5, F_7`!
// ===========================================================================
struct T3bCurveLPolyIn {
    int64_t p;
    int64_t s1;
    int64_t b2;
    int64_t pad;
};
static_assert(sizeof(T3bCurveLPolyIn) == 32, "T3bCurveLPolyIn must be 32 bytes");

struct T3bCurveLiOut {
    int64_t  N8_trace;               // `sum_{j=1}^4 alpha_j^8`
    int64_t  fejer_li_sum4;          // `sum_{m=1}^4 (4 * p^m - N_{2m}) >= 0`
    uint32_t cauchy_moment_1_to_8_ok;// `1` iff `16 * p^n - N_n^2 >= 0` for ALL `n = 1..8`!
    uint32_t fejer_even_1_to_4_ok;   // `1` iff `4 * p^m - N_{2m} >= 0` for ALL `m = 1..4`!
};
static_assert(sizeof(T3bCurveLiOut) == 24, "T3bCurveLiOut must be 24 bytes");

DEV uint32_t popcnt32_t3(uint32_t x) {
    uint32_t c = 0u;
    while (x != 0u) { x &= (x - 1u); ++c; }
    return c;
}

DEV uint32_t fact_nu2(uint32_t n) {
    uint32_t s = 0u;
    while (n > 0u) {
        n >>= 1u;
        s += n;
    }
    return s;
}

struct ParamsT3b {
    uint8_t*               carry_flags; // `65,536` entries
    uint8_t*               csa_depths;  // `65,536` entries
    const T3bCurveLPolyIn* curves;
    T3bCurveLiOut*         curve_out;
    uint32_t               n_pairs;
    uint32_t               n_curves;
};

KERNEL void k_t3b_kummer_carry_and_li_positivity(ParamsT3b p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_pairs; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_pairs) {
#endif
        uint32_t a = gid >> 8u;
        uint32_t b = gid & 0xFFu;

        // 1. Ripple carry count across bits `0..8`
        uint32_t carries = 0u;
        uint32_t c_in = 0u;
        for (uint32_t bit = 0u; bit < 9u; ++bit) {
            uint32_t ba = (a >> bit) & 1u;
            uint32_t bb = (b >> bit) & 1u;
            uint32_t c_out = (ba & bb) | (c_in & (ba ^ bb));
            if (c_out != 0u) ++carries;
            c_in = c_out;
        }

        // 2. Legendre 2-adic valuation `nu_2(C(a+b, a)) = nu_2((a+b)!) - nu_2(a!) - nu_2(b!)`
        uint32_t nu2_binom = fact_nu2(a + b) - fact_nu2(a) - fact_nu2(b);

        // 3. Popcount carry conservation & inclusion-exclusion
        uint32_t pa = popcnt32_t3(a), pb = popcnt32_t3(b);
        uint32_t p_sum = popcnt32_t3(a + b);
        uint32_t p_xor = popcnt32_t3(a ^ b);
        uint32_t p_and = popcnt32_t3(a & b);
        uint32_t p_or  = popcnt32_t3(a | b);

        // 4. Carry-Save Adder `(u, v) <- (u ^ v, (u & v) << 1)` exact convergence depth
        uint32_t u = a, v = b, depth = 0u;
        while (v != 0u && depth < 16u) {
            uint32_t nu = u ^ v;
            uint32_t nv = (u & v) << 1u;
            u = nu; v = nv;
            ++depth;
        }

        uint8_t flg = 0u;
        if (carries == nu2_binom && carries == (pa + pb - p_sum)) flg |= 1u; // Kummer Carry Theorem!
        if ((pa + pb) == (p_xor + 2u * p_and)) flg |= 2u;                    // XOR-AND Popcount Conservation!
        if ((p_or + p_and) == (pa + pb)) flg |= 4u;                          // Bitwise Inclusion-Exclusion!
        if (u == (a + b) && v == 0u) flg |= 8u;                              // Exact CSA Witt Convergence!

        p.carry_flags[gid] = flg;
        p.csa_depths[gid]  = (uint8_t)depth;

        // First `n_curves` threads also evaluate Exact Newton-Fejer-Li Positivity (`n = 1..8`)!
        if (gid < p.n_curves) {
            const T3bCurveLPolyIn cin = p.curves[gid];
            int64_t pr = cin.p, s1 = cin.s1, b2 = cin.b2;

            // Newton power sums `N[n] = sum_{j=1}^4 alpha_j^n` for `1 - s1*u + b2*u^2 - p*s1*u^3 + p^2*u^4`
            int64_t N[9] = {};
            N[0] = 4LL;
            N[1] = s1;
            N[2] = s1 * N[1] - 2LL * b2;
            N[3] = s1 * N[2] - b2 * N[1] + 3LL * pr * s1;
            for (uint32_t n = 4u; n <= 8u; ++n) {
                N[n] = s1 * N[n - 1u] - b2 * N[n - 2u] + pr * s1 * N[n - 3u] - (pr * pr) * N[n - 4u];
            }

            bool cauchy_ok = true;
            int64_t p_pow = 1LL;
            for (uint32_t n = 1u; n <= 8u; ++n) {
                p_pow *= pr;
                if (16LL * p_pow - N[n] * N[n] < 0LL) cauchy_ok = false;
            }

            bool fejer_ok = true;
            int64_t fej_sum = 0LL;
            int64_t pm = 1LL;
            for (uint32_t m = 1u; m <= 4u; ++m) {
                pm *= pr;
                int64_t term = 4LL * pm - N[2u * m];
                if (term < 0LL) fejer_ok = false;
                fej_sum += term;
            }

            T3bCurveLiOut co = {};
            co.N8_trace                = N[8];
            co.fejer_li_sum4           = fej_sum;
            co.cauchy_moment_1_to_8_ok = cauchy_ok ? 1u : 0u;
            co.fejer_even_1_to_4_ok    = fejer_ok ? 1u : 0u;
            p.curve_out[gid] = co;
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
        if (argc < 7) return 2;
        uint32_t nv = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<int64_t> wlo(216), whi(216);
        std::vector<T3aVecOut> vout(nv);
        T3aWidthSummary sm = {};
        if (!read_vec(argv[3], wlo.data(), 216 * sizeof(int64_t))) return 3;
        if (!read_vec(argv[4], whi.data(), 216 * sizeof(int64_t))) return 3;
        k_t3a_weil_testfn_positivity_miner(ParamsT3a{wlo.data(), whi.data(), vout.data(), &sm, nv, 0u});
        if (!write_vec(argv[5], vout.data(), nv * sizeof(T3aVecOut))) return 4;
        return write_vec(argv[6], &sm, sizeof(sm)) ? 0 : 4;
    }
    if (mode == 2) {
        if (argc < 8) return 2;
        uint32_t np = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        uint32_t nc = (uint32_t)std::strtoul(argv[3], nullptr, 10);
        std::vector<T3bCurveLPolyIn> cin_v(nc);
        std::vector<T3bCurveLiOut>   cout_v(nc);
        std::vector<uint8_t> cflg(np), cdep(np);
        if (!read_vec(argv[4], cin_v.data(), nc * sizeof(T3bCurveLPolyIn))) return 3;
        k_t3b_kummer_carry_and_li_positivity(ParamsT3b{cflg.data(), cdep.data(), cin_v.data(), cout_v.data(), np, nc});
        if (!write_vec(argv[5], cflg.data(), np)) return 4;
        if (!write_vec(argv[6], cdep.data(), np)) return 4;
        return write_vec(argv[7], cout_v.data(), nc * sizeof(T3bCurveLiOut)) ? 0 : 4;
    }
    return 2;
}
#endif
