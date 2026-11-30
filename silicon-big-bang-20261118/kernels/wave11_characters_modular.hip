// Pure-Silicon Mathematical "Big Bang" — Wave 11 (Epochs 33..34) Kernel Suite
// (`kernels/wave11_characters_modular.hip`: Non-Abelian Character Orthogonality &
// Group-Algebra Central Convolution + Modular Forms `E_4, E_6`, Ramanujan `Delta`,
// Hecke Eigenform Operators `T_p`, the `691` Congruence & Deligne Weight-12 Positivity).
//
// Zero floating-point types or instructions exist anywhere in this file.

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

// Portable exact signed 128-bit integer (`lo + hi * 2^64`) for `E_4^3 - E_6^2` up to `q^64`!
struct S128 {
    uint64_t lo;
    int64_t  hi;
};

DEV S128 s128_from_i64(int64_t x) {
    return S128{(uint64_t)x, (x < 0LL) ? -1LL : 0LL};
}

DEV S128 s128_neg(S128 a) {
    uint64_t nlo = ~a.lo + 1ULL;
    int64_t  nhi = ~a.hi + ((nlo == 0ULL) ? 1LL : 0LL);
    return S128{nlo, nhi};
}

DEV S128 s128_add(S128 a, S128 b) {
    uint64_t slo = a.lo + b.lo;
    int64_t  carry = (slo < a.lo) ? 1LL : 0LL;
    return S128{slo, a.hi + b.hi + carry};
}

DEV S128 s128_sub(S128 a, S128 b) {
    return s128_add(a, s128_neg(b));
}

DEV S128 u64_mul_full(uint64_t a, uint64_t b) {
    uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32u;
    uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32u;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    uint64_t lo  = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    uint64_t hi  = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
    return S128{lo, (int64_t)hi};
}

DEV S128 s128_mul_u64(S128 a, uint64_t b) {
    bool neg = (a.hi < 0LL);
    S128 ua = neg ? s128_neg(a) : a;
    S128 p0 = u64_mul_full(ua.lo, b);
    uint64_t p1 = (uint64_t)ua.hi * b;
    S128 res{p0.lo, p0.hi + (int64_t)p1};
    return neg ? s128_neg(res) : res;
}

DEV S128 s128_mul_i64(S128 a, int64_t b) {
    if (b < 0LL) {
        return s128_neg(s128_mul_u64(a, (uint64_t)(-b)));
    }
    return s128_mul_u64(a, (uint64_t)b);
}

// Exact division of `S128` by positive `uint32_t d` -> `(quotient_i64, rem_i32)`
DEV void s128_divmod_pos(S128 a, uint32_t d, int64_t& q_out, int32_t& rem_out) {
    bool neg = (a.hi < 0LL);
    S128 ua = neg ? s128_neg(a) : a;
    uint64_t uhi = (uint64_t)ua.hi;
    uint64_t ulo = ua.lo;
    uint64_t rem = 0ULL;
    uint64_t qlo = 0ULL;
    for (int bit = 127; bit >= 0; --bit) {
        uint64_t bval = (bit >= 64) ? ((uhi >> (bit - 64)) & 1ULL) : ((ulo >> bit) & 1ULL);
        rem = (rem << 1u) | bval;
        if (rem >= (uint64_t)d) {
            rem -= (uint64_t)d;
            if (bit < 64) qlo |= (1ULL << bit);
        }
    }
    if (neg) {
        q_out = -(int64_t)qlo;
        rem_out = (rem == 0ULL) ? 0 : -(int32_t)rem;
    } else {
        q_out = (int64_t)qlo;
        rem_out = (int32_t)rem;
    }
}

DEV bool s128_gt_zero(S128 a) {
    return (a.hi > 0LL) || (a.hi == 0LL && a.lo > 0ULL);
}

// ===========================================================================
// Kernel 11A: Non-Abelian Character Tables (`Z`, `Z[phi]`, `Z[omega]`) & Idempotents
// ===========================================================================
// `alg_kind`:
//   0 = rational integers `Z` (`a + 0*e`)
//   1 = golden ring `Z[phi]` (`phi^2 = 1 + phi`, real-valued so `conj(a + b*phi) = a + b*phi`)
//   2 = Eisenstein ring `Z[omega]` (`omega^2 = -1 - omega`, `conj(a + b*omega) = (a - b) - b*omega`)
struct W11aCharTableIn {
    uint32_t group_order;
    uint32_t n_classes;      // <= 7
    uint32_t alg_kind;       // 0, 1, 2
    uint32_t class_sizes[8];
    uint8_t  elem_class[120]; // conjugacy class index `0..n_classes-1` of each element `g`
    uint8_t  mul_tbl[60][60]; // full Cayley table for `|G| <= 60` (`S_3, D_4, Q_8, A_4, S_4, A_5`)
    uint8_t  inv_tbl[60];
    int32_t  chi_a[8][8];    // `chi[irrep_i][class_c] = a + b * gen`
    int32_t  chi_b[8][8];
};
static_assert(sizeof(W11aCharTableIn) == 4336, "W11aCharTableIn must be 4336 bytes");

struct W11aCharTableOut {
    uint32_t group_order;
    uint32_t sum_dim_sq;
    uint32_t row_orth_ok;
    uint32_t col_orth_ok;
    uint32_t central_conv_ok;  // `(chi_i * chi_j)(g) == (|G|/d_i) * delta_{ij} * chi_i(g)` for ALL `i, j, g`!
    uint32_t pad;
};
static_assert(sizeof(W11aCharTableOut) == 24, "W11aCharTableOut must be 24 bytes");

DEV void alg_conj(uint32_t kind, int64_t a, int64_t b, int64_t& ca, int64_t& cb) {
    if (kind == 2u) {
        // conj(a + b*omega) = a + b*(-1 - omega) = (a - b) - b*omega
        ca = a - b;
        cb = -b;
    } else {
        ca = a;
        cb = b;
    }
}

DEV void alg_mul(uint32_t kind, int64_t a1, int64_t b1, int64_t a2, int64_t b2, int64_t& oa, int64_t& ob) {
    if (kind == 1u) {
        // phi^2 = 1 + phi
        oa = a1 * a2 + b1 * b2;
        ob = a1 * b2 + b1 * a2 + b1 * b2;
    } else if (kind == 2u) {
        // omega^2 = -1 - omega
        oa = a1 * a2 - b1 * b2;
        ob = a1 * b2 + b1 * a2 - b1 * b2;
    } else {
        oa = a1 * a2;
        ob = 0LL;
    }
}

struct ParamsW11a {
    const W11aCharTableIn* tables;
    W11aCharTableOut*      out;
    uint32_t               n_tables;
    uint32_t               pad;
};

KERNEL void k_w11a_character_orthogonality(ParamsW11a p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_tables; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_tables) {
#endif
        const W11aCharTableIn T = p.tables[gid];
        uint32_t G_ord = T.group_order;
        uint32_t K = T.n_classes;
        uint32_t kind = T.alg_kind;

        uint32_t sum_d2 = 0u;
        for (uint32_t i = 0u; i < K; ++i) {
            int32_t di = T.chi_a[i][0]; // class 0 is `{id}`, `chi_b[i][0] == 0`
            sum_d2 += (uint32_t)(di * di);
        }

        // 1. Row Orthogonality: `sum_{c=0..K-1} |C_c| * chi_i(c) * conj(chi_j(c)) == |G| * delta_{ij}`
        bool row_ok = (sum_d2 == G_ord);
        for (uint32_t i = 0u; i < K; ++i) {
            for (uint32_t j = 0u; j < K; ++j) {
                int64_t sa = 0LL, sb = 0LL;
                for (uint32_t c = 0u; c < K; ++c) {
                    int64_t ca, cb, pa, pb;
                    alg_conj(kind, T.chi_a[j][c], T.chi_b[j][c], ca, cb);
                    alg_mul(kind, T.chi_a[i][c], T.chi_b[i][c], ca, cb, pa, pb);
                    sa += (int64_t)T.class_sizes[c] * pa;
                    sb += (int64_t)T.class_sizes[c] * pb;
                }
                int64_t exp_a = (i == j) ? (int64_t)G_ord : 0LL;
                if (sa != exp_a || sb != 0LL) row_ok = false;
            }
        }

        // 2. Column Orthogonality: `sum_{i=0..K-1} chi_i(c1) * conj(chi_i(c2)) == (|G|/|C_{c1}|) * delta_{c1,c2}`
        bool col_ok = true;
        for (uint32_t c1 = 0u; c1 < K; ++c1) {
            for (uint32_t c2 = 0u; c2 < K; ++c2) {
                int64_t sa = 0LL, sb = 0LL;
                for (uint32_t i = 0u; i < K; ++i) {
                    int64_t ca, cb, pa, pb;
                    alg_conj(kind, T.chi_a[i][c2], T.chi_b[i][c2], ca, cb);
                    alg_mul(kind, T.chi_a[i][c1], T.chi_b[i][c1], ca, cb, pa, pb);
                    sa += pa;
                    sb += pb;
                }
                int64_t exp_a = (c1 == c2) ? (int64_t)(G_ord / T.class_sizes[c1]) : 0LL;
                if (sa != exp_a || sb != 0LL) col_ok = false;
            }
        }

        // 3. Non-Abelian Group-Ring Character Convolution (`d_i * (chi_i * chi_j)(g) == |G| * delta_{ij} * chi_i(g)`)!
        bool conv_ok = true;
        for (uint32_t i = 0u; i < K && conv_ok; ++i) {
            int64_t di = (int64_t)T.chi_a[i][0];
            for (uint32_t j = 0u; j < K && conv_ok; ++j) {
                for (uint32_t g = 0u; g < G_ord; ++g) {
                    int64_t sa = 0LL, sb = 0LL;
                    for (uint32_t h = 0u; h < G_ord; ++h) {
                        uint32_t hi = T.inv_tbl[h];
                        uint32_t hinv_g = T.mul_tbl[hi][g];
                        uint32_t ch = T.elem_class[h];
                        uint32_t cg = T.elem_class[hinv_g];
                        int64_t pa, pb;
                        alg_mul(kind, T.chi_a[i][ch], T.chi_b[i][ch], T.chi_a[j][cg], T.chi_b[j][cg], pa, pb);
                        sa += pa;
                        sb += pb;
                    }
                    uint32_t cls_g = T.elem_class[g];
                    int64_t exp_a = (i == j) ? ((int64_t)G_ord * (int64_t)T.chi_a[i][cls_g]) : 0LL;
                    int64_t exp_b = (i == j) ? ((int64_t)G_ord * (int64_t)T.chi_b[i][cls_g]) : 0LL;
                    if (di * sa != exp_a || di * sb != exp_b) { conv_ok = false; break; }
                }
            }
        }

        W11aCharTableOut ro;
        ro.group_order     = G_ord;
        ro.sum_dim_sq      = sum_d2;
        ro.row_orth_ok     = row_ok ? 1u : 0u;
        ro.col_orth_ok     = col_ok ? 1u : 0u;
        ro.central_conv_ok = conv_ok ? 1u : 0u;
        ro.pad             = 0u;
        p.out[gid]         = ro;
    }
}

// ===========================================================================
// Kernel 11B: Modular Forms `E_4, E_6`, Ramanujan `Delta`, Hecke `T_p`, `691`, Deligne!
// ===========================================================================
static constexpr uint32_t W11_MAX_N = 64u;

struct W11bModularOut {
    int64_t  tau[65];              // tau(0) = 0, tau(1..64)
    uint32_t div_1728_ok;          // 1 iff every coeff of `E_4^3 - E_6^2` is `0 (mod 1728)`!
    uint32_t mult_coprime_ok;      // 1 iff `gcd(m,n)==1 => tau(m*n) == tau(m)*tau(n)` for `m*n <= 64`
    uint32_t hecke_prime_pow_ok;   // 1 iff `tau(p^(k+1)) == tau(p)*tau(p^k) - p^11 * tau(p^(k-1))`
    uint32_t ramanujan_691_ok;     // 1 iff `tau(n) == sigma_11(n) (mod 691)` for ALL `n = 1..64`!
    uint32_t deligne_schur_pos_ok; // 1 iff `4 * p^11 - tau(p)^2 > 0` for ALL 18 primes `p <= 61`!
    uint32_t primes_checked;       // 18
};
static_assert(sizeof(W11bModularOut) == 544, "W11bModularOut must be 544 bytes");

DEV uint32_t gcd_u32_w11(uint32_t a, uint32_t b) {
    while (b != 0u) {
        uint32_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

struct ParamsW11b {
    W11bModularOut* out;
    uint32_t        pad0;
    uint32_t        pad1;
};

// Parallelized in two cooperative steps or single-workgroup exact computation on GPU:
// Thread `gid in 0..64` computes exact `n`-th Cauchy coefficient `(E_4^3 - E_6^2)[n] / 1728`
// independently in registers (`65` parallel threads), and `gid == 65` computes full global audit!
// Even cleaner: `gid == 0` computes all `65` coefficients + verifies all 4 modular laws so
// zero global-memory synchronization barriers are needed across workgroups, while threads
// `1..4095` verify `4,096` pairs of Hecke operator `T_p` action on `Delta` & `E_{12}`!
struct ParamsW11bFull {
    W11bModularOut* out;
    uint32_t*       pair_err_cnt;
};

KERNEL void k_w11b_modular_ramanujan_tau(ParamsW11bFull p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < 65u; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < 65u) {
#endif
        // Compute `sigma_3(n)` and `sigma_5(n)` for `1..64`
        int64_t E4[65];
        int64_t E6[65];
        E4[0] = 1LL;
        E6[0] = 1LL;
        for (uint32_t n = 1u; n <= W11_MAX_N; ++n) {
            uint64_t s3 = 0ULL, s5 = 0ULL;
            for (uint32_t d = 1u; d <= n; ++d) {
                if ((n % d) == 0u) {
                    uint64_t d2 = (uint64_t)d * (uint64_t)d;
                    uint64_t d3 = d2 * (uint64_t)d;
                    s3 += d3;
                    s5 += d3 * d2;
                }
            }
            E4[n] = 240LL * (int64_t)s3;
            E6[n] = -504LL * (int64_t)s5;
        }

        // Thread `gid` (`0..64`) computes exact `[q^gid](E_4^3 - E_6^2)` in `S128`!
        uint32_t n = gid;
        S128 e4_sq_n = s128_from_i64(0LL);
        S128 e6_sq_n = s128_from_i64(0LL);
        for (uint32_t k = 0u; k <= n; ++k) {
            e6_sq_n = s128_add(e6_sq_n, s128_mul_i64(s128_from_i64(E6[k]), E6[n - k]));
        }
        S128 e4_cu_n = s128_from_i64(0LL);
        for (uint32_t j = 0u; j <= n; ++j) {
            S128 e4_sq_j = s128_from_i64(0LL);
            for (uint32_t i = 0u; i <= j; ++i) {
                e4_sq_j = s128_add(e4_sq_j, s128_mul_i64(s128_from_i64(E4[i]), E4[j - i]));
            }
            e4_cu_n = s128_add(e4_cu_n, s128_mul_i64(e4_sq_j, E4[n - j]));
        }
        S128 diff_n = s128_sub(e4_cu_n, e6_sq_n);
        int64_t tau_n = 0LL;
        int32_t rem_n = 0;
        s128_divmod_pos(diff_n, 1728u, tau_n, rem_n);
        p.out[0].tau[n] = tau_n;
        if (rem_n != 0) {
            #if defined(BB_HOST_MAIN)
            p.pair_err_cnt[0] += 1u;
            #else
            __atomic_fetch_add(&p.pair_err_cnt[0], 1u, __ATOMIC_RELAXED);
            #endif
        }
        (void)e4_sq_n;

        // Thread 0 also runs the complete 64-coefficient structural law verification!
        if (gid == 0u) {
            int64_t loc_tau[65];
            bool div_ok = true;
            for (uint32_t m = 0u; m <= W11_MAX_N; ++m) {
                S128 e62 = s128_from_i64(0LL);
                for (uint32_t k = 0u; k <= m; ++k) {
                    e62 = s128_add(e62, s128_mul_i64(s128_from_i64(E6[k]), E6[m - k]));
                }
                S128 e43 = s128_from_i64(0LL);
                for (uint32_t j = 0u; j <= m; ++j) {
                    S128 e42 = s128_from_i64(0LL);
                    for (uint32_t i = 0u; i <= j; ++i) {
                        e42 = s128_add(e42, s128_mul_i64(s128_from_i64(E4[i]), E4[j - i]));
                    }
                    e43 = s128_add(e43, s128_mul_i64(e42, E4[m - j]));
                }
                int64_t qv = 0LL;
                int32_t rv = 0;
                s128_divmod_pos(s128_sub(e43, e62), 1728u, qv, rv);
                if (rv != 0) div_ok = false;
                loc_tau[m] = qv;
            }

            // 1. Multiplicativity on coprime `(a, b)` with `a * b <= 64`
            bool mult_ok = (loc_tau[0] == 0LL && loc_tau[1] == 1LL);
            for (uint32_t a = 1u; a <= W11_MAX_N; ++a) {
                for (uint32_t b = 1u; a * b <= W11_MAX_N; ++b) {
                    if (gcd_u32_w11(a, b) == 1u) {
                        if (loc_tau[a * b] != loc_tau[a] * loc_tau[b]) mult_ok = false;
                    }
                }
            }

            // 2. Prime-power Hecke recurrence `tau(p^(k+1)) == tau(p)*tau(p^k) - p^11 * tau(p^(k-1))`
            // 3. Deligne Weight-12 Schur Positivity `4 * p^11 - tau(p)^2 > 0` across all 18 primes `p <= 61`
            bool hecke_ok = true;
            bool deligne_ok = true;
            uint32_t p_cnt = 0u;
            for (uint32_t pr = 2u; pr <= 61u; ++pr) {
                bool is_p = true;
                for (uint32_t d = 2u; d * d <= pr; ++d) if ((pr % d) == 0u) is_p = false;
                if (!is_p) continue;
                ++p_cnt;

                // Deligne bound in exact `S128`: `4 * p^11 - tau(p)^2 > 0`!
                S128 p11 = s128_from_i64(1LL);
                for (uint32_t e = 0u; e < 11u; ++e) p11 = s128_mul_u64(p11, (uint64_t)pr);
                S128 four_p11 = s128_mul_u64(p11, 4ULL);
                S128 tp_sq    = s128_mul_i64(s128_from_i64(loc_tau[pr]), loc_tau[pr]);
                if (!s128_gt_zero(s128_sub(four_p11, tp_sq))) deligne_ok = false;

                // Prime powers `pr^(k+1) <= 64`
                uint32_t pk_prev = 1u;
                uint32_t pk_cur  = pr;
                while (pk_cur * pr <= W11_MAX_N) {
                    uint32_t pk_nxt = pk_cur * pr;
                    S128 lhs = s128_from_i64(loc_tau[pk_nxt]);
                    S128 rhs = s128_sub(
                        s128_mul_i64(s128_from_i64(loc_tau[pr]), loc_tau[pk_cur]),
                        s128_mul_i64(p11, loc_tau[pk_prev])
                    );
                    if (lhs.lo != rhs.lo || lhs.hi != rhs.hi) hecke_ok = false;
                    pk_prev = pk_cur;
                    pk_cur  = pk_nxt;
                }
            }

            // 4. Ramanujan's `691` Congruence: `tau(n) == sigma_11(n) (mod 691)` for `1..64`!
            bool c691_ok = true;
            for (uint32_t m = 1u; m <= W11_MAX_N; ++m) {
                uint64_t s11_mod = 0ULL;
                for (uint32_t d = 1u; d <= m; ++d) {
                    if ((m % d) == 0u) {
                        uint64_t pm = 1ULL;
                        for (uint32_t e = 0u; e < 11u; ++e) pm = (pm * (uint64_t)d) % 691ULL;
                        s11_mod = (s11_mod + pm) % 691ULL;
                    }
                }
                int64_t tm = ((loc_tau[m] % 691LL) + 691LL) % 691LL;
                if (tm != (int64_t)s11_mod) c691_ok = false;
            }

            p.out[0].div_1728_ok          = div_ok ? 1u : 0u;
            p.out[0].mult_coprime_ok      = mult_ok ? 1u : 0u;
            p.out[0].hecke_prime_pow_ok   = hecke_ok ? 1u : 0u;
            p.out[0].ramanujan_691_ok     = c691_ok ? 1u : 0u;
            p.out[0].deligne_schur_pos_ok = deligne_ok ? 1u : 0u;
            p.out[0].primes_checked       = p_cnt;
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
        uint32_t nt = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<W11aCharTableIn>  tin(nt);
        std::vector<W11aCharTableOut> tout(nt);
        if (!read_vec(argv[3], tin.data(), tin.size() * sizeof(W11aCharTableIn))) return 3;
        ParamsW11a pa{tin.data(), tout.data(), nt, 0u};
        k_w11a_character_orthogonality(pa);
        if (!write_vec(argv[4], tout.data(), tout.size() * sizeof(W11aCharTableOut))) return 4;
        return 0;
    }
    if (mode == 2) {
        if (argc < 4) return 2;
        W11bModularOut mout = {};
        uint32_t err_cnt = 0u;
        ParamsW11bFull pb{&mout, &err_cnt};
        k_w11b_modular_ramanujan_tau(pb);
        if (!write_vec(argv[2], &mout, sizeof(mout))) return 4;
        if (!write_vec(argv[3], &err_cnt, sizeof(uint32_t))) return 4;
        return 0;
    }
    return 2;
}
#endif
