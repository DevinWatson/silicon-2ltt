// Pure-Silicon Mathematical "Big Bang" — Frontier 3 (Epochs 61..64) Kernel Suite
// (`kernels/frontier3_s256_weil_evolutionary.hip`: Freestanding 256-Bit `S256`
// (`2^-96` Precision, 512-Bit Intermediate Product) Directed-Rounding Interval
// `LDL^T` Positivity Certifier across 8 Growing `20 x 20` Weil Explicit-Formula
// Matrices Reaching All 116 Prime Powers `p^m <= 509`, plus 16,384-Walker
// Parallel Integer Evolutionary Test-Function Generator over `Z^20 \ {0}`).
//
// Zero non-integer types or instructions exist anywhere in this file.
// Mandatory Scope Note: Finite and fixed-width results say nothing about the
// zeros of zeta(s) over Q; no route to RH is claimed.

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

static constexpr uint32_t F3_DIM      = 20u;
static constexpr uint32_t F3_MAT_ELEM = F3_DIM * F3_DIM; // 400

// ===========================================================================
// Freestanding Two's-Complement 256-Bit (`S256`) & 512-Bit (`U512`) Arithmetic
// Fixed-point unit `1 == 2^96` (`w[1] = 1ULL << 32`).
// ===========================================================================
struct S256 {
    uint64_t w[4]; // little-endian 64-bit limbs; bit 63 of `w[3]` is sign bit
};
static_assert(sizeof(S256) == 32, "S256 must be 32 bytes");

struct U512 {
    uint64_t w[8];
};

DEV S256 s256_zero() {
    S256 z = {{0ULL, 0ULL, 0ULL, 0ULL}};
    return z;
}

DEV bool s256_is_neg(const S256& a) {
    return (a.w[3] >> 63u) != 0ULL;
}

DEV bool s256_is_zero(const S256& a) {
    return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0ULL;
}

DEV bool s256_is_pos(const S256& a) {
    return !s256_is_neg(a) && !s256_is_zero(a);
}

DEV S256 s256_add(const S256& a, const S256& b) {
    S256 r;
    uint64_t c = 0ULL;
    for (uint32_t i = 0u; i < 4u; ++i) {
        uint64_t s1 = a.w[i] + b.w[i];
        uint64_t c1 = (s1 < a.w[i]) ? 1ULL : 0ULL;
        uint64_t s2 = s1 + c;
        uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
        r.w[i] = s2;
        c = c1 | c2;
    }
    return r;
}

DEV S256 s256_neg(const S256& a) {
    S256 inv = {{~a.w[0], ~a.w[1], ~a.w[2], ~a.w[3]}};
    S256 one = {{1ULL, 0ULL, 0ULL, 0ULL}};
    return s256_add(inv, one);
}

DEV S256 s256_sub(const S256& a, const S256& b) {
    return s256_add(a, s256_neg(b));
}

DEV int s256_cmp(const S256& a, const S256& b) {
    bool na = s256_is_neg(a);
    bool nb = s256_is_neg(b);
    if (na != nb) return na ? -1 : 1;
    for (int i = 3; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

DEV S256 s256_abs_u(const S256& a) {
    return s256_is_neg(a) ? s256_neg(a) : a;
}

DEV void mul64_u128(uint64_t a, uint64_t b, uint64_t& lo, uint64_t& hi) {
    uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32u;
    uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32u;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    lo = (p00 & 0xFFFFFFFFULL) | (mid << 32u);
    hi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
}

DEV S256 s256_mul_u64(const S256& a, uint64_t m) {
    if (m == 0ULL) return s256_zero();
    bool neg = s256_is_neg(a);
    S256 ua = s256_abs_u(a);
    S256 r = s256_zero();
    uint64_t carry = 0ULL;
    for (uint32_t i = 0u; i < 4u; ++i) {
        uint64_t lo, hi;
        mul64_u128(ua.w[i], m, lo, hi);
        uint64_t s = lo + carry;
        uint64_t c1 = (s < lo) ? 1ULL : 0ULL;
        r.w[i] = s;
        carry = hi + c1;
    }
    return neg ? s256_neg(r) : r;
}

DEV S256 s256_mul_i64(const S256& a, int64_t m) {
    if (m == 0LL) return s256_zero();
    if (m > 0LL) return s256_mul_u64(a, (uint64_t)m);
    return s256_neg(s256_mul_u64(a, (uint64_t)(-m)));
}

// Signed `S256 * S256` -> exact two's-complement `U512`, then exact floor/ceil shift by `96`!
DEV void s256_mul_s512(const S256& a, const S256& b, U512& out) {
    bool neg_a = s256_is_neg(a);
    bool neg_b = s256_is_neg(b);
    S256 ua = s256_abs_u(a);
    S256 ub = s256_abs_u(b);
    U512 p = {{0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL}};
    for (uint32_t i = 0u; i < 4u; ++i) {
        uint64_t carry = 0ULL;
        for (uint32_t j = 0u; j < 4u; ++j) {
            uint64_t lo, hi;
            mul64_u128(ua.w[i], ub.w[j], lo, hi);
            uint64_t s1 = p.w[i + j] + lo;
            uint64_t c1 = (s1 < p.w[i + j]) ? 1ULL : 0ULL;
            uint64_t s2 = s1 + carry;
            uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
            p.w[i + j] = s2;
            carry = hi + c1 + c2;
        }
        p.w[i + 4u] += carry;
    }
    bool nonz = false;
    for (uint32_t k = 0u; k < 8u; ++k) if (p.w[k] != 0ULL) nonz = true;
    if ((neg_a != neg_b) && nonz) {
        uint64_t c = 1ULL;
        for (uint32_t k = 0u; k < 8u; ++k) {
            uint64_t inv = ~p.w[k];
            uint64_t s = inv + c;
            c = (s < inv) ? 1ULL : 0ULL;
            p.w[k] = s;
        }
    }
    out = p;
}

DEV void s512_shr96_floor_ceil(const U512& p, S256& flr, S256& cil) {
    flr.w[0] = (p.w[1] >> 32u) | (p.w[2] << 32u);
    flr.w[1] = (p.w[2] >> 32u) | (p.w[3] << 32u);
    flr.w[2] = (p.w[3] >> 32u) | (p.w[4] << 32u);
    flr.w[3] = (p.w[4] >> 32u) | (p.w[5] << 32u);
    bool rem_nz = (p.w[0] != 0ULL) || ((p.w[1] & 0xFFFFFFFFULL) != 0ULL);
    if (rem_nz) {
        S256 one = {{1ULL, 0ULL, 0ULL, 0ULL}};
        cil = s256_add(flr, one);
    } else {
        cil = flr;
    }
}

DEV void s256_iv_mul_shr96(const S256& a0, const S256& a1, const S256& b0, const S256& b1, S256& o0, S256& o1) {
    S256 fl[4], cl[4];
    U512 p;
    s256_mul_s512(a0, b0, p); s512_shr96_floor_ceil(p, fl[0], cl[0]);
    s256_mul_s512(a0, b1, p); s512_shr96_floor_ceil(p, fl[1], cl[1]);
    s256_mul_s512(a1, b0, p); s512_shr96_floor_ceil(p, fl[2], cl[2]);
    s256_mul_s512(a1, b1, p); s512_shr96_floor_ceil(p, fl[3], cl[3]);
    S256 mn = fl[0], mx = cl[0];
    for (uint32_t k = 1u; k < 4u; ++k) {
        if (s256_cmp(fl[k], mn) < 0) mn = fl[k];
        if (s256_cmp(cl[k], mx) > 0) mx = cl[k];
    }
    o0 = mn;
    o1 = mx;
}

// Unsigned 384-bit `(ua << 96)` divided by unsigned positive `ud` (`S256` with `ud > 0`)!
DEV void u384_shl96_div_u256(const S256& ua, const S256& ud, S256& q_out, bool& rem_nz) {
    // Construct 6-limb unsigned dividend `N = ua << 96` (`N[0..5]`)
    uint64_t N[6];
    N[0] = 0ULL;
    N[1] = ua.w[0] << 32u;
    N[2] = (ua.w[0] >> 32u) | (ua.w[1] << 32u);
    N[3] = (ua.w[1] >> 32u) | (ua.w[2] << 32u);
    N[4] = (ua.w[2] >> 32u) | (ua.w[3] << 32u);
    N[5] = ua.w[3] >> 32u;

    uint64_t R[5] = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    S256 Q = s256_zero();

    for (int bit = 383; bit >= 0; --bit) {
        // Shift `R` left by 1 bit and shift in bit `bit` of `N`
        uint64_t in_b = (N[bit >> 6] >> (bit & 63)) & 1ULL;
        R[4] = (R[4] << 1u) | (R[3] >> 63u);
        R[3] = (R[3] << 1u) | (R[2] >> 63u);
        R[2] = (R[2] << 1u) | (R[1] >> 63u);
        R[1] = (R[1] << 1u) | (R[0] >> 63u);
        R[0] = (R[0] << 1u) | in_b;

        // Check `R >= ud` (5-limb vs 4-limb)
        bool ge = false;
        if (R[4] > 0ULL) {
            ge = true;
        } else {
            ge = true;
            for (int k = 3; k >= 0; --k) {
                if (R[k] > ud.w[k]) { ge = true; break; }
                if (R[k] < ud.w[k]) { ge = false; break; }
            }
        }
        if (ge) {
            // `R -= ud`
            uint64_t borrow = 0ULL;
            for (uint32_t k = 0u; k < 4u; ++k) {
                uint64_t sub1 = R[k] - ud.w[k];
                uint64_t b1 = (R[k] < ud.w[k]) ? 1ULL : 0ULL;
                uint64_t sub2 = sub1 - borrow;
                uint64_t b2 = (sub1 < borrow) ? 1ULL : 0ULL;
                R[k] = sub2;
                borrow = b1 | b2;
            }
            R[4] -= borrow;
            if (bit < 256) {
                Q.w[bit >> 6] |= (1ULL << (bit & 63));
            }
        }
    }
    q_out = Q;
    rem_nz = (R[0] | R[1] | R[2] | R[3] | R[4]) != 0ULL;
}

DEV S256 s256_shl96_div_floor(const S256& a, const S256& d_pos) {
    if (s256_is_zero(a)) return s256_zero();
    bool neg = s256_is_neg(a);
    S256 ua = s256_abs_u(a);
    S256 q;
    bool rnz = false;
    u384_shl96_div_u256(ua, d_pos, q, rnz);
    if (!neg) return q;
    S256 nq = s256_neg(q);
    if (rnz) {
        S256 one = {{1ULL, 0ULL, 0ULL, 0ULL}};
        nq = s256_sub(nq, one);
    }
    return nq;
}

DEV S256 s256_shl96_div_ceil(const S256& a, const S256& d_pos) {
    if (s256_is_zero(a)) return s256_zero();
    bool neg = s256_is_neg(a);
    S256 ua = s256_abs_u(a);
    S256 q;
    bool rnz = false;
    u384_shl96_div_u256(ua, d_pos, q, rnz);
    if (!neg) {
        if (rnz) {
            S256 one = {{1ULL, 0ULL, 0ULL, 0ULL}};
            q = s256_add(q, one);
        }
        return q;
    }
    return s256_neg(q);
}

DEV void s256_iv_div_pos(const S256& a0, const S256& a1, const S256& d0, const S256& d1, S256& o0, S256& o1) {
    o0 = s256_is_neg(a0) ? s256_shl96_div_floor(a0, d0) : s256_shl96_div_floor(a0, d1);
    o1 = s256_is_neg(a1) ? s256_shl96_div_ceil(a1, d1)  : s256_shl96_div_ceil(a1, d0);
}

// ===========================================================================
// Kernel 3A: `20 x 20` Directed-Rounding `S256` (`2^-96`) Interval `LDL^T`
// Certifies strict positive-definiteness across all 8 growing support widths
// reaching `21*h = 105/16 > ln(509)` (all 116 prime powers `p^m <= 509`)!
// ===========================================================================
struct F3aWidthOut {
    S256     pivots_lo[F3_DIM];  // all 20 certified lower pivots (`scale = 2^96`)
    S256     min_pivot_lo;       // minimum pivot across `k = 0..19`
    S256     max_diag_width;     // max `Hi[k][k] - Lo[k][k]` (`< 2^-80`!)
    uint32_t certified_pd;       // `1` iff all 20 lower pivots `> 0`
    uint32_t pad[7];
};
static_assert(sizeof(F3aWidthOut) == 736, "F3aWidthOut must be 736 bytes");

struct ParamsF3a {
    const S256*  weil_lo; // `8 * 400 = 3,200` `S256` entries
    const S256*  weil_hi; // `8 * 400 = 3,200` `S256` entries
    F3aWidthOut* out;     // `8` entries
    uint32_t     n_widths;
    uint32_t     pad;
};

KERNEL void k_f3a_s256_interval_ldlt_certifier(ParamsF3a p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_widths; ++gid) {
        {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_widths) {
        {
#endif
            S256 Lo[F3_DIM][F3_DIM];
            S256 Hi[F3_DIM][F3_DIM];
            const S256* base_lo = p.weil_lo + gid * F3_MAT_ELEM;
            const S256* base_hi = p.weil_hi + gid * F3_MAT_ELEM;
            for (uint32_t i = 0u; i < F3_DIM; ++i) {
                for (uint32_t j = 0u; j < F3_DIM; ++j) {
                    Lo[i][j] = base_lo[i * F3_DIM + j];
                    Hi[i][j] = base_hi[i * F3_DIM + j];
                }
            }

            F3aWidthOut wo = {};
            S256 min_piv = Lo[0][0];
            S256 max_rad = s256_zero();
            bool ok = true;

            for (uint32_t k = 0u; k < F3_DIM; ++k) {
                S256 d0 = Lo[k][k];
                S256 d1 = Hi[k][k];
                wo.pivots_lo[k] = d0;
                S256 rad = s256_sub(d1, d0);
                if (s256_cmp(rad, max_rad) > 0) max_rad = rad;
                if (!s256_is_pos(d0)) {
                    ok = false;
                    min_piv = d0;
                    break;
                }
                if (s256_cmp(d0, min_piv) < 0) min_piv = d0;

                for (uint32_t i = k + 1u; i < F3_DIM; ++i) {
                    S256 lik0, lik1;
                    s256_iv_div_pos(Lo[i][k], Hi[i][k], d0, d1, lik0, lik1);
                    for (uint32_t j = k + 1u; j < F3_DIM; ++j) {
                        S256 sub0, sub1;
                        s256_iv_mul_shr96(lik0, lik1, Lo[k][j], Hi[k][j], sub0, sub1);
                        Lo[i][j] = s256_sub(Lo[i][j], sub1);
                        Hi[i][j] = s256_sub(Hi[i][j], sub0);
                    }
                }
            }
            wo.min_pivot_lo   = min_piv;
            wo.max_diag_width = max_rad;
            wo.certified_pd   = ok ? 1u : 0u;
            p.out[gid] = wo;
        }
    }
}

// ===========================================================================
// Kernel 3B: `16,384`-Walker Parallel Integer Evolutionary Test-Function Miner
// Each walker evolves in `Z^20 \ {0}` (`c_k in [-15, +15]`) across `64`
// deterministic coordinate mutations (`1,048,576` exact 20D `S256` evaluations)
// judged strictly by the exact cross-multiplied `S256` Rayleigh lower bound:
//   `Q_lo(c') * ||c||_2^2 < Q_lo(c) * ||c'||_2^2`!
// ===========================================================================
struct F3bWalkerOut {
    S256     best_q_lo;          // certified `S256` lower bound of `Q(c_best)`
    int32_t  best_c[F3_DIM];     // evolved 20D integer test vector (`80` bytes)
    uint32_t best_norm_sq;       // `||c_best||_2^2 > 0`
    uint32_t all_evals_pos_ok;   // `1` iff all `65` evaluated vectors satisfied `Q_lo > 0`
    uint32_t accepted_improvements;
    uint32_t pad;
};
static_assert(sizeof(F3bWalkerOut) == 128, "F3bWalkerOut must be 128 bytes");

struct ParamsF3b {
    const S256*   w7_lo;      // `400` `S256` entries (`w = 7`, all 116 prime powers `<= 509`)
    const S256*   w7_hi;      // `400` `S256` entries
    F3bWalkerOut* out;        // `16,384` entries
    uint32_t      n_walkers;  // `16,384`
    uint32_t      n_steps;    // `64`
};

DEV uint64_t f3_splitmix64(uint64_t& state) {
    state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = state;
    z = (z ^ (z >> 30u)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27u)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31u);
}

DEV S256 eval_weil20_q_lower(const int32_t c[F3_DIM], const S256* Lo, const S256* Hi) {
    S256 acc = s256_zero();
    for (uint32_t i = 0u; i < F3_DIM; ++i) {
        int64_t ci = (int64_t)c[i];
        if (ci == 0LL) continue;
        acc = s256_add(acc, s256_mul_i64(Lo[i * F3_DIM + i], ci * ci));
        for (uint32_t j = i + 1u; j < F3_DIM; ++j) {
            int64_t cj = (int64_t)c[j];
            if (cj == 0LL) continue;
            int64_t two_cij = 2LL * ci * cj;
            //Symmetric `[Lo, Hi]`: if `two_cij > 0`, lower bound uses `Lo[i][j]`, else `Hi[i][j]`!
            const S256& bnd = (two_cij > 0LL) ? Lo[i * F3_DIM + j] : Hi[i * F3_DIM + j];
            acc = s256_add(acc, s256_mul_i64(bnd, two_cij));
        }
    }
    return acc;
}

KERNEL void k_f3b_evolutionary_testfn_miner(ParamsF3b p) {
#if defined(BB_HOST_MAIN)
    const unsigned int n_th = 16u;
    std::vector<std::thread> workers;
    workers.reserve(n_th);
    for (unsigned int tid = 0u; tid < n_th; ++tid) {
        workers.emplace_back([&, tid]() {
            for (uint32_t gid = tid; gid < p.n_walkers; gid += n_th) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_walkers) {
        {
#endif
                uint64_t rng = 0xD1B54A32D192ED03ULL ^ ((uint64_t)gid * 0x94D049BB133111EBULL);
                int32_t c[F3_DIM];
                uint32_t nsq = 0u;
                for (uint32_t k = 0u; k < F3_DIM; ++k) {
                    uint64_t r = f3_splitmix64(rng);
                    int32_t v = (int32_t)(r % 15ULL) - 7;
                    c[k] = v;
                    nsq += (uint32_t)(v * v);
                }
                if (nsq == 0u) {
                    c[9] = 1; c[10] = 1;
                    nsq = 2u;
                }

                S256 q_cur = eval_weil20_q_lower(c, p.w7_lo, p.w7_hi);
                bool all_pos = s256_is_pos(q_cur);
                uint32_t acc_cnt = 0u;

                for (uint32_t st = 0u; st < p.n_steps; ++st) {
                    uint64_t r = f3_splitmix64(rng);
                    uint32_t idx = (uint32_t)(r % F3_DIM);
                    static const int32_t DELTAS[4] = {-2, -1, 1, 2};
                    int32_t dl = DELTAS[(r >> 8u) & 3ULL];
                    bool sym_move = ((r >> 12u) & 3ULL) == 0ULL; // 25% bilateral palindromic mutation proposal!

                    int32_t cand[F3_DIM];
                    for (uint32_t k = 0u; k < F3_DIM; ++k) cand[k] = c[k];

                    int32_t nv = cand[idx] + dl;
                    if (nv < -15) nv = -15;
                    if (nv > 15)  nv = 15;
                    cand[idx] = nv;
                    if (sym_move && (19u - idx != idx)) {
                        int32_t nv2 = cand[19u - idx] + dl;
                        if (nv2 < -15) nv2 = -15;
                        if (nv2 > 15)  nv2 = 15;
                        cand[19u - idx] = nv2;
                    }

                    uint32_t cand_nsq = 0u;
                    for (uint32_t k = 0u; k < F3_DIM; ++k) cand_nsq += (uint32_t)(cand[k] * cand[k]);
                    if (cand_nsq == 0u) continue;

                    S256 q_cand = eval_weil20_q_lower(cand, p.w7_lo, p.w7_hi);
                    if (!s256_is_pos(q_cand)) all_pos = false;

                    // Exact cross-multiplied Rayleigh comparison: `q_cand * nsq < q_cur * cand_nsq`!
                    S256 lhs = s256_mul_u64(q_cand, (uint64_t)nsq);
                    S256 rhs = s256_mul_u64(q_cur,  (uint64_t)cand_nsq);
                    if (s256_cmp(lhs, rhs) < 0) {
                        for (uint32_t k = 0u; k < F3_DIM; ++k) c[k] = cand[k];
                        nsq   = cand_nsq;
                        q_cur = q_cand;
                        ++acc_cnt;
                    }
                }

                F3bWalkerOut wo = {};
                wo.best_q_lo = q_cur;
                for (uint32_t k = 0u; k < F3_DIM; ++k) wo.best_c[k] = c[k];
                wo.best_norm_sq          = nsq;
                wo.all_evals_pos_ok      = all_pos ? 1u : 0u;
                wo.accepted_improvements = acc_cnt;
                p.out[gid] = wo;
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

#if defined(BB_HOST_MAIN)
int main(int argc, char** argv) {
    if (argc < 2) return 1;
    int mode = std::atoi(argv[1]);
    if (mode == 1) {
        uint32_t nw = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<S256> lo(nw * F3_MAT_ELEM), hi(nw * F3_MAT_ELEM);
        std::vector<F3aWidthOut> out(nw);
        FILE* f = std::fopen(argv[3], "rb"); std::fread(lo.data(), sizeof(S256), lo.size(), f); std::fclose(f);
        f = std::fopen(argv[4], "rb"); std::fread(hi.data(), sizeof(S256), hi.size(), f); std::fclose(f);
        ParamsF3a p{lo.data(), hi.data(), out.data(), nw, 0u};
        k_f3a_s256_interval_ldlt_certifier(p);
        f = std::fopen(argv[5], "wb"); std::fwrite(out.data(), sizeof(F3aWidthOut), nw, f); std::fclose(f);
        return 0;
    } else if (mode == 2) {
        uint32_t nwalk = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        uint32_t nstep = (uint32_t)std::strtoul(argv[3], nullptr, 10);
        std::vector<S256> lo(F3_MAT_ELEM), hi(F3_MAT_ELEM);
        std::vector<F3bWalkerOut> out(nwalk);
        FILE* f = std::fopen(argv[4], "rb"); std::fread(lo.data(), sizeof(S256), F3_MAT_ELEM, f); std::fclose(f);
        f = std::fopen(argv[5], "rb"); std::fread(hi.data(), sizeof(S256), F3_MAT_ELEM, f); std::fclose(f);
        ParamsF3b p{lo.data(), hi.data(), out.data(), nwalk, nstep};
        k_f3b_evolutionary_testfn_miner(p);
        f = std::fopen(argv[6], "wb"); std::fwrite(out.data(), sizeof(F3bWalkerOut), nwalk, f); std::fclose(f);
        return 0;
    }
    return 1;
}
#endif
