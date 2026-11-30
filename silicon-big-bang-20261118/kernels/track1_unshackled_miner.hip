// Pure-Silicon Mathematical "Big Bang" — Track 1 (Epochs 41..44) Kernel Suite
// (`kernels/track1_unshackled_miner.hip`: Unshackling the Discovery Filters —
// 4-State Synchronous Automata, 2-Register Coupled Binary Recurrences with
// Two-Tier Modular Fingerprinting, Dominance-Lattice Inequality/Divisibility
// Mining, and Horn-Clause Conditional Theorem Rescue of Epoch-6 Collisions).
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

static constexpr uint64_t BB_MAX_VAL = (1ULL << 62) - 1ULL;
static constexpr uint64_t BB_OVF_VAL = 0xFFFFFFFFFFFFFFFFULL;
static constexpr uint64_t MOD_P1     = 1000000007ULL;
static constexpr uint64_t MOD_P2     = 998244353ULL;

DEV uint64_t mix64_t1(uint64_t x) {
    x ^= x >> 30u;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27u;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31u;
    return x;
}

DEV uint32_t popcnt64_t1(uint64_t x) {
    uint32_t c = 0u;
    while (x != 0ULL) { x &= (x - 1ULL); ++c; }
    return c;
}

DEV uint32_t bitlen64_t1(uint64_t x) {
    uint32_t d = 0u;
    while (x != 0ULL) { x >>= 1u; ++d; }
    return d;
}

DEV uint64_t gcd64_t1(uint64_t a, uint64_t b) {
    while (b != 0ULL) {
        uint64_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

DEV uint64_t clmul64_t1(uint64_t a, uint64_t b) {
    uint64_t r = 0ULL;
    for (uint32_t i = 0u; i < 31u; ++i) {
        if ((b >> i) & 1ULL) r ^= ((a & 0x7FFFFFFFULL) << i);
    }
    return r;
}

// ===========================================================================
// Kernel 1A-1: Exhaustive 65,536 4-State Binary DFAO Miner
//   - Discovers exact `mod 3` binary divisibility DFAs (impossible in 2-state
//     Epoch-4 `BinScan`) and proves universal equivalence via 12-state product
//     automaton reachability on GPU.
//   - Discovers Rudin-Shapiro (`11`-block parity) autonomously via multi-scale
//     dyadic Fast Walsh-Hadamard flatness (`max_sq(16)==16`, `max_sq(64)==64`,
//     `max_sq(128)==256`, `max_sq(256)==256`).
//   - Discovers Thue-Morse (`popcnt(n) mod 2`) autonomously via overlap-freeness
//     (`0` factors of form `w w w[0]` on `n = 0..255`).
// ===========================================================================
struct T1aDfaoOut {
    uint32_t cfg;
    uint32_t mod3_universal_mask;
    uint32_t rudin_shapiro_bent_mask;
    uint32_t overlap_free_mask;
    uint32_t min_walsh256_max_sq;
    uint32_t nonperiodic_mask;
};
static_assert(sizeof(T1aDfaoOut) == 24, "T1aDfaoOut must be 24 bytes");

struct ParamsT1aDfao {
    T1aDfaoOut* out;
    uint32_t    n_cfgs;
    uint32_t    pad;
};

DEV uint32_t eval_dfao4_msb(uint32_t cfg, uint32_t n) {
    uint32_t s = 0u;
    if (n == 0u) return s;
    uint32_t L = bitlen64_t1((uint64_t)n);
    for (uint32_t k = 0u; k < L; ++k) {
        uint32_t b = (n >> (L - 1u - k)) & 1u;
        uint32_t shift = ((s * 2u + b) * 2u);
        s = (cfg >> shift) & 3u;
    }
    return s;
}

// Universal 12-state product automaton proving `(out_mask >> s(n)) & 1 == (n % 3 == 0 ? 1 : 0)`
// for ALL `n in N` (unbounded bit-length!), requiring leading-zero invariance `delta(0, 0) == 0`.
DEV bool prove_dfao4_is_mod3_zero(uint32_t cfg, uint32_t out_mask) {
    // Check n == 0 (`0 % 3 == 0` -> must output 1)
    if (((out_mask >> 0u) & 1u) != 1u) return false;
    // Canonical MSB-first invariance or explicit reachable pairs `(s, r)` from `(0, 0)` after first `1` bit:
    // First bit of any `n >= 1` is `b = 1` from `(s=0, r=0)`:
    uint32_t s1 = (cfg >> 2u) & 3u; // delta(0, 1)
    uint32_t r1 = 1u;               // 1 % 3 == 1
    uint32_t init_pid = s1 * 3u + r1;
    uint32_t visited = (1u << init_pid);
    uint32_t queue   = (1u << init_pid);

    while (queue != 0u) {
        uint32_t pid = 0u;
        while (((queue >> pid) & 1u) == 0u) { ++pid; }
        queue &= ~(1u << pid);

        uint32_t s = pid / 3u;
        uint32_t r = pid % 3u;
        uint32_t out_b = (out_mask >> s) & 1u;
        uint32_t exp_b = (r == 0u) ? 1u : 0u;
        if (out_b != exp_b) return false;

        for (uint32_t b = 0u; b < 2u; ++b) {
            uint32_t ns = (cfg >> ((s * 2u + b) * 2u)) & 3u;
            uint32_t nr = (2u * r + b) % 3u;
            uint32_t npid = ns * 3u + nr;
            if (((visited >> npid) & 1u) == 0u) {
                visited |= (1u << npid);
                queue   |= (1u << npid);
            }
        }
    }
    return true;
}

DEV uint32_t fwht_max_sq(const uint8_t* seq, uint32_t N, uint32_t logN) {
    int32_t w[256];
    for (uint32_t i = 0u; i < N; ++i) {
        w[i] = (seq[i] != 0u) ? -1 : 1;
    }
    for (uint32_t st = 0u; st < logN; ++st) {
        uint32_t half = 1u << st;
        uint32_t step = half << 1u;
        for (uint32_t base = 0u; base < N; base += step) {
            for (uint32_t j = 0u; j < half; ++j) {
                int32_t u = w[base + j];
                int32_t v = w[base + j + half];
                w[base + j]        = u + v;
                w[base + j + half] = u - v;
            }
        }
    }
    uint32_t mx = 0u;
    for (uint32_t i = 0u; i < N; ++i) {
        uint32_t sq = (uint32_t)(w[i] * w[i]);
        if (sq > mx) mx = sq;
    }
    return mx;
}

KERNEL void k_t1a_dfao_4state(ParamsT1aDfao p) {
#if defined(BB_HOST_MAIN)
    const unsigned int n_th = 16u;
    std::vector<std::thread> workers;
    workers.reserve(n_th);
    for (unsigned int tid = 0u; tid < n_th; ++tid) {
        workers.emplace_back([&, tid]() {
            for (uint32_t cfg = tid; cfg < p.n_cfgs; cfg += n_th) {
#else
    uint32_t cfg = (uint32_t)BB_GID();
    if (cfg < p.n_cfgs) {
        {
#endif
                uint8_t states[256];
                for (uint32_t n = 0u; n < 256u; ++n) {
                    states[n] = (uint8_t)eval_dfao4_msb(cfg, n);
                }

                uint32_t mod3_mask = 0u;
                uint32_t rs_mask   = 0u;
                uint32_t ovf_free  = 0u;
                uint32_t nonper    = 0u;
                uint32_t best_w256 = 0xFFFFFFFFu;

                uint8_t seq[256];
                for (uint32_t om = 1u; om <= 14u; ++om) {
                    for (uint32_t n = 0u; n < 256u; ++n) {
                        seq[n] = (uint8_t)((om >> states[n]) & 1u);
                    }

                    if (prove_dfao4_is_mod3_zero(cfg, om)) {
                        mod3_mask |= (1u << om);
                    }

                    // Check ultimate periodicity on `n = 64..255` for period `per = 1..32`
                    bool is_periodic = false;
                    for (uint32_t per = 1u; per <= 32u; ++per) {
                        bool ok = true;
                        for (uint32_t i = 64u; i + per < 256u; ++i) {
                            if (seq[i] != seq[i + per]) { ok = false; break; }
                        }
                        if (ok) { is_periodic = true; break; }
                    }

                    if (!is_periodic) {
                        nonper |= (1u << om);
                        uint32_t m256 = fwht_max_sq(seq, 256u, 8u);
                        if (m256 < best_w256) best_w256 = m256;

                        if (m256 == 256u) {
                            uint32_t m128 = fwht_max_sq(seq, 128u, 7u);
                            uint32_t m64  = fwht_max_sq(seq, 64u,  6u);
                            uint32_t m16  = fwht_max_sq(seq, 16u,  4u);
                            if (m128 == 256u && m64 == 64u && m16 == 16u) {
                                rs_mask |= (1u << om);
                            }
                        }

                        // Check overlap-freeness (`0` factors `w w w[0]` of length `2*L + 1` on `0..255`)
                        bool has_overlap = false;
                        for (uint32_t L = 1u; L <= 40u && !has_overlap; ++L) {
                            for (uint32_t pos = 0u; pos + 2u * L < 256u; ++pos) {
                                if (seq[pos] != seq[pos + 2u * L]) continue;
                                bool match = true;
                                for (uint32_t j = 0u; j < L; ++j) {
                                    if (seq[pos + j] != seq[pos + L + j]) { match = false; break; }
                                }
                                if (match) { has_overlap = true; break; }
                            }
                        }
                        if (!has_overlap) {
                            ovf_free |= (1u << om);
                        }
                    }
                }

                T1aDfaoOut ro;
                ro.cfg                     = cfg;
                ro.mod3_universal_mask     = mod3_mask;
                ro.rudin_shapiro_bent_mask = rs_mask;
                ro.overlap_free_mask       = ovf_free;
                ro.min_walsh256_max_sq     = best_w256;
                ro.nonperiodic_mask        = nonper;
                p.out[cfg] = ro;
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
// Kernel 1A-2: 262,144 Coupled 2-Register Binary Recurrences `(u, v)`
//   - Eliminates the `ovf_cnt == 0` 20-bit guillotine via Two-Tier Evaluation:
//       Tier 1: Exact `u64` on small `(x, n)` pairs (`n <= 15, x <= 7`)
//       Tier 2: Exact Modular `(mod 1000000007, mod 998244353)` on 20-bit `n`!
//   - Discovers Calkin-Wilf / Stern-Brocot coprime rationals, Binary Matrix
//     Fibonacci + Cassini's Law, Montgomery Exponentiation Ladder, and CSA!
// ===========================================================================
struct T1aCoupledOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t cand_idx;
    uint32_t law_flags;
};
static_assert(sizeof(T1aCoupledOut) == 24, "T1aCoupledOut must be 24 bytes");

struct ParamsT1aCoupled {
    T1aCoupledOut* out;
    uint32_t       n_cands;
    uint32_t       pad;
};

// 16 exact micro-expressions over `(u, v, x)` (exact `u64` with `BB_OVF_VAL` cap)
DEV uint64_t step_expr_u64(uint32_t op, uint64_t u, uint64_t v, uint64_t x) {
    if (u == BB_OVF_VAL || v == BB_OVF_VAL) return BB_OVF_VAL;
    uint64_t res = 0ULL;
    switch (op & 15u) {
        case 0u:  res = u; break;
        case 1u:  res = v; break;
        case 2u:  res = 1ULL; break;
        case 3u:  res = u + v; break;
        case 4u:  res = (v <= (BB_MAX_VAL >> 1u)) ? (u + 2ULL * v) : BB_OVF_VAL; break;
        case 5u:  res = (u <= (BB_MAX_VAL >> 1u)) ? (2ULL * u + v) : BB_OVF_VAL; break;
        case 6u:  res = (v <= 0x7FFFFFFFULL) ? (v * v) : BB_OVF_VAL; break;
        case 7u:  res = (u <= 0x7FFFFFFFULL) ? (u * u) : BB_OVF_VAL; break;
        case 8u:  res = (u == 0ULL || v <= BB_MAX_VAL / u) ? (u * v) : BB_OVF_VAL; break;
        case 9u:  res = (u == 0ULL || x <= BB_MAX_VAL / u) ? (u * x) : BB_OVF_VAL; break;
        case 10u: res = (u <= 0x5A827999ULL && v <= 0x5A827999ULL) ? (u * u + v * v) : BB_OVF_VAL; break;
        case 11u: {
            if (v > (BB_MAX_VAL >> 1u)) return BB_OVF_VAL;
            uint64_t tv = 2ULL * v;
            if (tv < u) return BB_OVF_VAL;
            uint64_t df = tv - u;
            res = (u == 0ULL || df <= BB_MAX_VAL / u) ? (u * df) : BB_OVF_VAL;
            break;
        }
        case 12u: {
            if (u > (BB_MAX_VAL >> 1u)) return BB_OVF_VAL;
            uint64_t s = 2ULL * u + v;
            res = (v == 0ULL || s <= BB_MAX_VAL / v) ? (v * s) : BB_OVF_VAL;
            break;
        }
        case 13u: res = u ^ v; break;
        case 14u: res = (u & v) << 1u; break;
        default:  res = (u == 0ULL || x <= (BB_MAX_VAL >> 1u) / u) ? (x * u + v) : BB_OVF_VAL; break;
    }
    return (res > BB_MAX_VAL) ? BB_OVF_VAL : res;
}

// Modular twin `mod P` (`P < 2^30`, so all products fit in `uint64_t` with zero overflow!)
DEV uint64_t step_expr_mod(uint32_t op, uint64_t u, uint64_t v, uint64_t x, uint64_t P) {
    switch (op & 15u) {
        case 0u:  return u;
        case 1u:  return v;
        case 2u:  return 1ULL;
        case 3u:  return (u + v) % P;
        case 4u:  return (u + 2ULL * v) % P;
        case 5u:  return (2ULL * u + v) % P;
        case 6u:  return (v * v) % P;
        case 7u:  return (u * u) % P;
        case 8u:  return (u * v) % P;
        case 9u:  return (u * x) % P;
        case 10u: return (u * u + v * v) % P;
        case 11u: {
            uint64_t df = (2ULL * v + P - u) % P;
            return (u * df) % P;
        }
        case 12u: {
            uint64_t s = (2ULL * u + v) % P;
            return (v * s) % P;
        }
        case 13u: return (u ^ v) % P;
        case 14u: return ((u & v) << 1u) % P;
        default:  return (x * u + v) % P;
    }
}

DEV void eval_coupled_u64(uint32_t init_id, uint32_t st0, uint32_t st1, uint64_t x, uint32_t n, uint64_t& u_out, uint64_t& v_out) {
    uint64_t u = (init_id == 0u) ? 0ULL : 1ULL;
    uint64_t v = (init_id == 1u) ? 0ULL : ((init_id == 3u) ? x : 1ULL);
    if (n > 0u) {
        uint32_t L = bitlen64_t1((uint64_t)n);
        for (uint32_t k = 0u; k < L; ++k) {
            uint32_t b = (n >> (L - 1u - k)) & 1u;
            uint32_t st = (b == 0u) ? st0 : st1;
            uint64_t nu = step_expr_u64(st >> 4u, u, v, x);
            uint64_t nv = step_expr_u64(st & 15u, u, v, x);
            u = nu; v = nv;
            if (u == BB_OVF_VAL || v == BB_OVF_VAL) { u_out = BB_OVF_VAL; v_out = BB_OVF_VAL; return; }
        }
    }
    u_out = u;
    v_out = v;
}

DEV void eval_coupled_mod(uint32_t init_id, uint32_t st0, uint32_t st1, uint64_t x, uint32_t n, uint64_t P, uint64_t& u_out, uint64_t& v_out) {
    uint64_t u = (init_id == 0u) ? 0ULL : 1ULL;
    uint64_t v = (init_id == 1u) ? 0ULL : ((init_id == 3u) ? (x % P) : 1ULL);
    if (n > 0u) {
        uint32_t L = bitlen64_t1((uint64_t)n);
        for (uint32_t k = 0u; k < L; ++k) {
            uint32_t b = (n >> (L - 1u - k)) & 1u;
            uint32_t st = (b == 0u) ? st0 : st1;
            uint64_t nu = step_expr_mod(st >> 4u, u, v, x % P, P);
            uint64_t nv = step_expr_mod(st & 15u, u, v, x % P, P);
            u = nu; v = nv;
        }
    }
    u_out = u;
    v_out = v;
}

// Law bitflags for `T1aCoupledOut::law_flags`:
static constexpr uint32_t CLAW_NONCONST_U     = 1u << 0;
static constexpr uint32_t CLAW_NONCONST_V     = 1u << 1;
static constexpr uint32_t CLAW_COPRIME_TREE   = 1u << 2; // Calkin-Wilf / Stern-Brocot rational bijection!
static constexpr uint32_t CLAW_CASSINI_UNIT   = 1u << 3; // |u^2 + u*v - v^2| == 1 (Fibonacci doubling!)
static constexpr uint32_t CLAW_LADDER_POW     = 1u << 4; // v == x * u & u > 1 growth (Montgomery x^n, x^{n+1}!)
static constexpr uint32_t CLAW_CSA_INVARIANT  = 1u << 5; // u' + v' == u + v (Carry-Save Adder!)
static constexpr uint32_t CLAW_RESCUED_FROM_OVF = 1u << 6; // Overflows u64 on 20-bit n, rescued by modular tier!

KERNEL void k_t1a_coupled_rec2(ParamsT1aCoupled p) {
#if defined(BB_HOST_MAIN)
    const unsigned int n_th = 16u;
    std::vector<std::thread> workers;
    workers.reserve(n_th);
    for (unsigned int tid = 0u; tid < n_th; ++tid) {
        workers.emplace_back([&, tid]() {
            for (uint32_t gid = tid; gid < p.n_cands; gid += n_th) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_cands) {
        {
#endif
                uint32_t st1     = gid & 0xFFu;
                uint32_t st0     = (gid >> 8u) & 0xFFu;
                uint32_t init_id = (gid >> 16u) & 3u;

                uint64_t h_lo = 0x243F6A8885A308D3ULL;
                uint64_t h_hi = 0x13198A2E03707344ULL;

                uint64_t u00, v00;
                eval_coupled_u64(init_id, st0, st1, 2ULL, 0u, u00, v00);
                bool nonconst_u = false, nonconst_v = false;

                // Tier 1: Small exact cube `x in {2, 3, 5}`, `n in 0..11` (36 probes)
                const uint64_t xs_small[3] = {2ULL, 3ULL, 5ULL};
                uint32_t idx_p = 0u;
                for (uint32_t xi = 0u; xi < 3u; ++xi) {
                    for (uint32_t n = 0u; n < 12u; ++n) {
                        uint64_t u, v;
                        eval_coupled_u64(init_id, st0, st1, xs_small[xi], n, u, v);
                        if (u != u00) nonconst_u = true;
                        if (v != v00) nonconst_v = true;
                        uint64_t pack = mix64_t1(u ^ mix64_t1(v + 0x9E3779B97F4A7C15ULL * (uint64_t)(idx_p + 1u)));
                        h_lo = mix64_t1(h_lo ^ pack);
                        ++idx_p;
                    }
                }

                // Tier 2: Large 20-bit probes `(x, n)` up to `1,000,000` via exact modular residues `MOD_P1`, `MOD_P2`!
                const uint32_t ns_large[8] = {19u, 64u, 127u, 1000u, 4095u, 65535u, 524287u, 1000000u};
                const uint64_t xs_large[4] = {2ULL, 3ULL, 7ULL, 13ULL};
                bool u64_ovf_seen = false;
                for (uint32_t li = 0u; li < 8u; ++li) {
                    uint64_t u_chk, v_chk;
                    eval_coupled_u64(init_id, st0, st1, xs_large[li & 3u], ns_large[li], u_chk, v_chk);
                    if (u_chk == BB_OVF_VAL || v_chk == BB_OVF_VAL) u64_ovf_seen = true;

                    uint64_t um1, vm1, um2, vm2;
                    eval_coupled_mod(init_id, st0, st1, xs_large[li & 3u], ns_large[li], MOD_P1, um1, vm1);
                    eval_coupled_mod(init_id, st0, st1, xs_large[li & 3u], ns_large[li], MOD_P2, um2, vm2);
                    uint64_t mpack = mix64_t1((um1 << 32u) ^ vm1) ^ mix64_t1((um2 << 32u) ^ vm2 ^ (uint64_t)(li + 17u));
                    h_hi = mix64_t1(h_hi + mpack);
                }

                uint32_t flags = 0u;
                if (nonconst_u) flags |= CLAW_NONCONST_U;
                if (nonconst_v) flags |= CLAW_NONCONST_V;
                if (u64_ovf_seen && nonconst_u) flags |= CLAW_RESCUED_FROM_OVF;

                if (nonconst_u && nonconst_v) {
                    // Test 1: Calkin-Wilf / Stern-Brocot Coprime Rational Tree on `n = 1..64` (`x = 1`)
                    bool coprime_ok = true;
                    uint64_t seen_hash[64];
                    for (uint32_t n = 1u; n <= 64u; ++n) {
                        uint64_t u, v;
                        eval_coupled_u64(init_id, st0, st1, 1ULL, n, u, v);
                        if (u == 0ULL || v == 0ULL || u == BB_OVF_VAL || v == BB_OVF_VAL || gcd64_t1(u, v) != 1ULL) {
                            coprime_ok = false;
                            break;
                        }
                        uint64_t fh = (u << 32u) | (v & 0xFFFFFFFFULL);
                        for (uint32_t prev = 0u; prev + 1u < n; ++prev) {
                            if (seen_hash[prev] == fh) { coprime_ok = false; break; }
                        }
                        if (!coprime_ok) break;
                        seen_hash[n - 1u] = fh;
                    }
                    if (coprime_ok) flags |= CLAW_COPRIME_TREE;

                    // Test 2: Cassini Unimodular Determinant `|u^2 + u*v - v^2| == 1` across `n = 0..24` (`x = 1`)
                    bool cassini_ok = true;
                    uint64_t u24 = 0ULL;
                    for (uint32_t n = 0u; n <= 24u; ++n) {
                        uint64_t u, v;
                        eval_coupled_u64(init_id, st0, st1, 1ULL, n, u, v);
                        if (u == BB_OVF_VAL || v == BB_OVF_VAL || u > 0x7FFFFFFFULL || v > 0x7FFFFFFFULL) {
                            cassini_ok = false; break;
                        }
                        int64_t lhs = (int64_t)(u * u + u * v);
                        int64_t rhs = (int64_t)(v * v);
                        int64_t diff = (lhs >= rhs) ? (lhs - rhs) : (rhs - lhs);
                        if (diff != 1LL) { cassini_ok = false; break; }
                        if (n == 24u) u24 = u;
                    }
                    if (cassini_ok && u24 > 1000ULL) flags |= CLAW_CASSINI_UNIT;

                    // Test 3: Montgomery Powering Ladder `v(x, n) == x * u(x, n)` & `u(2, 10) == 1024`
                    bool ladder_ok = true;
                    for (uint64_t x_t = 2ULL; x_t <= 5ULL && ladder_ok; ++x_t) {
                        for (uint32_t n = 0u; n <= 12u; ++n) {
                            uint64_t u, v;
                            eval_coupled_u64(init_id, st0, st1, x_t, n, u, v);
                            if (u == BB_OVF_VAL || v == BB_OVF_VAL || v != x_t * u) {
                                ladder_ok = false; break;
                            }
                            if (x_t == 2ULL && n == 10u && u != 1024ULL) {
                                ladder_ok = false; break;
                            }
                        }
                    }
                    if (ladder_ok) flags |= CLAW_LADDER_POW;
                }

                // Test 4: Carry-Save Sum Invariance `step(u, v)` preserves `u + v` across test inputs
                if (st0 == st1 && (st0 >> 4u) != 0u && (st0 & 15u) != 1u) {
                    bool csa_ok = true;
                    const uint64_t tu[6] = {3ULL, 7ULL, 15ULL, 42ULL, 85ULL, 255ULL};
                    const uint64_t tv[6] = {5ULL, 7ULL, 17ULL, 23ULL, 42ULL, 255ULL};
                    for (uint32_t k = 0u; k < 6u; ++k) {
                        uint64_t nu = step_expr_u64(st0 >> 4u, tu[k], tv[k], 1ULL);
                        uint64_t nv = step_expr_u64(st0 & 15u, tu[k], tv[k], 1ULL);
                        if (nu == BB_OVF_VAL || nv == BB_OVF_VAL || (nu + nv) != (tu[k] + tv[k]) || (nu == tu[k] && nv == tv[k])) {
                            csa_ok = false; break;
                        }
                    }
                    if (csa_ok) flags |= CLAW_CSA_INVARIANT;
                }

                T1aCoupledOut co;
                co.sig_lo    = h_lo;
                co.sig_hi    = h_hi;
                co.cand_idx  = gid;
                co.law_flags = flags;
                p.out[gid]   = co;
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
// Kernel 1B-1: Dominance-Lattice Inequality (`<=`), Divisibility (`|`),
// Fold-Sum & Carry-Free Implication Miner across 64 Expressions x 4,096 Probes
// ===========================================================================
static constexpr uint32_t T1_N_EXPRS = 64u;

DEV uint64_t binom_small(uint32_t n, uint32_t k) {
    if (k > n) return 0ULL;
    if (k == 0u || k == n) return 1ULL;
    uint64_t r = 1ULL;
    for (uint32_t i = 1u; i <= k; ++i) {
        r = (r * (uint64_t)(n - i + 1u)) / (uint64_t)i;
    }
    return r;
}

DEV uint64_t fib_small(uint32_t n) {
    uint64_t a = 0ULL, b = 1ULL;
    for (uint32_t i = 0u; i < n; ++i) {
        uint64_t c = a + b;
        a = b;
        b = c;
    }
    return a;
}

DEV void stern_pair_small(uint32_t n, uint64_t& u, uint64_t& v) {
    u = 1ULL; v = 1ULL;
    if (n <= 1u) return;
    uint32_t L = bitlen64_t1((uint64_t)n);
    for (uint32_t k = 1u; k < L; ++k) {
        uint32_t b = (n >> (L - 1u - k)) & 1u;
        if (b == 0u) u = u + v;
        else         v = u + v;
    }
}

DEV uint64_t eval_catalog_expr(uint32_t eid, uint64_t x, uint64_t y, uint64_t z) {
    (void)z;
    uint64_t mn = (x < y) ? x : y;
    uint64_t mx = (x > y) ? x : y;
    uint64_t df = mx - mn;
    uint32_t nb = (uint32_t)(x & 15ULL);
    switch (eid) {
        case 0u:  return 0ULL;
        case 1u:  return 1ULL;
        case 2u:  return x;
        case 3u:  return y;
        case 4u:  return mn;
        case 5u:  return mx;
        case 6u:  return x & y;
        case 7u:  return x ^ y;
        case 8u:  return x | y;
        case 9u:  return 2ULL * (x & y);
        case 10u: return (x ^ y) + (x & y);
        case 11u: return (x ^ y) + 2ULL * (x & y);
        case 12u: return x + y;
        case 13u: return df;
        case 14u: return 2ULL * mn;
        case 15u: return 2ULL * mx;
        case 16u: return x * y;
        case 17u: return 2ULL * x * y;
        case 18u: return 4ULL * x * y;
        case 19u: return x * x + y * y;
        case 20u: return df * df;
        case 21u: return (x + y) * (x + y);
        case 22u: return x * x * x + y * y * y;
        case 23u: return (x + y) * (x + y) * (x + y);
        case 24u: return gcd64_t1(x, y);
        case 25u: {
            uint64_t g = gcd64_t1(x, y);
            return (g == 0ULL) ? 0ULL : ((x / g) * y);
        }
        case 26u: return gcd64_t1(x, x + y);
        case 27u: return gcd64_t1(x + y, x * y);
        case 28u: return (uint64_t)popcnt64_t1(x);
        case 29u: return (uint64_t)popcnt64_t1(y);
        case 30u: return (uint64_t)popcnt64_t1(x & y);
        case 31u: return (uint64_t)popcnt64_t1(x ^ y);
        case 32u: return (uint64_t)popcnt64_t1(x | y);
        case 33u: return (uint64_t)popcnt64_t1(x + y);
        case 34u: return (uint64_t)(popcnt64_t1(x) + popcnt64_t1(y));
        case 35u: return (uint64_t)(popcnt64_t1(x ^ y) + 2u * popcnt64_t1(x & y));
        case 36u: return (uint64_t)bitlen64_t1(x);
        case 37u: return (uint64_t)bitlen64_t1(y);
        case 38u: {
            uint32_t bx = bitlen64_t1(x), by = bitlen64_t1(y);
            return (uint64_t)((bx > by) ? bx : by);
        }
        case 39u: return (uint64_t)bitlen64_t1(x | y);
        case 40u: return (uint64_t)bitlen64_t1(x ^ y);
        case 41u: return (uint64_t)bitlen64_t1(x + y);
        case 42u: return (uint64_t)(bitlen64_t1(x | y) + 1u);
        case 43u: return (uint64_t)(bitlen64_t1(x) + bitlen64_t1(y));
        case 44u: return (uint64_t)bitlen64_t1(x * y);
        case 45u: return clmul64_t1(x, y);
        case 46u: return clmul64_t1(x, x);
        case 47u: return clmul64_t1(y, y);
        case 48u: return clmul64_t1(x, x) ^ clmul64_t1(y, y);
        case 49u: return clmul64_t1(x ^ y, x ^ y);
        case 50u: {
            uint64_t u, v;
            stern_pair_small(nb + 1u, u, v);
            return u;
        }
        case 51u: {
            uint64_t u, v;
            stern_pair_small(nb + 1u, u, v);
            return v;
        }
        case 52u: {
            uint64_t u, v;
            stern_pair_small(nb + 1u, u, v);
            return gcd64_t1(u, v);
        }
        case 53u: return fib_small(nb);
        case 54u: return fib_small(nb + 1u);
        case 55u: return fib_small(nb + 2u);
        case 56u: {
            uint64_t s = 1ULL;
            for (uint32_t j = 0u; j <= nb; ++j) s += fib_small(j);
            return s;
        }
        case 57u: return 1ULL << nb;
        case 58u: {
            uint64_t s = 0ULL;
            for (uint32_t j = 0u; j <= nb; ++j) s += binom_small(nb, j);
            return s;
        }
        case 59u: return binom_small(2u * nb, nb);
        case 60u: {
            uint64_t s = 0ULL;
            for (uint32_t j = 0u; j <= nb; ++j) {
                uint64_t b = binom_small(nb, j);
                s += b * b;
            }
            return s;
        }
        case 61u: {
            uint64_t s = 0ULL;
            for (uint32_t j = 1u; j <= nb; ++j) s += (uint64_t)j * binom_small(nb, j);
            return s;
        }
        case 62u: return (nb == 0u) ? 0ULL : ((uint64_t)nb << (nb - 1u));
        default:  return (x + y) - (x ^ y);
    }
}

static constexpr uint8_t DOM_LE             = 1u << 0; // E_i <= E_j universally
static constexpr uint8_t DOM_STRICT_LT      = 1u << 1; // E_i < E_j witnessed
static constexpr uint8_t DOM_EQ             = 1u << 2; // E_i == E_j universally
static constexpr uint8_t DOM_DIVIDES        = 1u << 3; // E_i > 0 => E_i | E_j universally (with E_i != E_j)
static constexpr uint8_t DOM_DISJOINT_EQ    = 1u << 4; // (x & y) == 0 => E_i == E_j (when not unconditionally ==)

struct ParamsT1bDominance {
    const uint64_t* px;
    const uint64_t* py;
    const uint64_t* pz;
    uint8_t*        rel_matrix; // 64 x 64 = 4,096 entries
    uint32_t        n_probes;
    uint32_t        pad;
};

KERNEL void k_t1b_dominance_pairs(ParamsT1bDominance p) {
    const uint32_t total = T1_N_EXPRS * T1_N_EXPRS;
#if defined(BB_HOST_MAIN)
    const unsigned int n_th = 16u;
    std::vector<std::thread> workers;
    workers.reserve(n_th);
    for (unsigned int tid = 0u; tid < n_th; ++tid) {
        workers.emplace_back([&, tid]() {
            for (uint32_t gid = tid; gid < total; gid += n_th) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < total) {
        {
#endif
                uint32_t ei = gid / T1_N_EXPRS;
                uint32_t ej = gid % T1_N_EXPRS;

                bool all_le = true;
                bool any_lt = false;
                bool all_eq = true;
                bool all_div = true;
                uint32_t pos_div_witnesses = 0u;
                bool disj_eq = true;
                uint32_t disj_witnesses = 0u;

                for (uint32_t k = 0u; k < p.n_probes; ++k) {
                    uint64_t x = p.px[k], y = p.py[k], z = p.pz[k];
                    uint64_t vi = eval_catalog_expr(ei, x, y, z);
                    uint64_t vj = eval_catalog_expr(ej, x, y, z);

                    if (vi > vj) all_le = false;
                    if (vi < vj) any_lt = true;
                    if (vi != vj) all_eq = false;

                    if (vi > 0ULL) {
                        ++pos_div_witnesses;
                        if ((vj % vi) != 0ULL) all_div = false;
                    } else if (vj != 0ULL) {
                        all_div = false;
                    }

                    if ((x & y) == 0ULL) {
                        ++disj_witnesses;
                        if (vi != vj) disj_eq = false;
                    }
                }

                uint8_t mask = 0u;
                if (all_le) mask |= DOM_LE;
                if (all_le && any_lt) mask |= DOM_STRICT_LT;
                if (all_eq) mask |= DOM_EQ;
                if (all_div && pos_div_witnesses > 16u && !all_eq && ei != 1u) mask |= DOM_DIVIDES;
                if (disj_eq && disj_witnesses > 16u && !all_eq) mask |= DOM_DISJOINT_EQ;

                p.rel_matrix[gid] = mask;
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
// Kernel 1B-2: Horn-Clause Conditional Theorem Rescue of Epoch-6 Collisions
//   Tests all `186` refuted Epoch-6 boundary collisions across `16` natural
//   atomic guards over `32,768` dense refuter triples on GPU!
// ===========================================================================
enum OpKindT1 : uint8_t {
    OPK_CONST0_T1 = 0,
    OPK_CONST1_T1 = 1,
    OPK_VAR0_T1   = 2,
    OPK_VAR1_T1   = 3,
    OPK_VAR2_T1   = 4,
    OPK_SCAN0_T1  = 5,
    OPK_SCAN1_T1  = 6,
    OPK_BINREC_T1 = 7
};

struct PrimOpT1 {
    uint8_t  kind;
    uint8_t  arity;
    uint16_t mux_cost;
    uint32_t param;
    uint32_t arena_id;
    uint32_t pad;
};
static_assert(sizeof(PrimOpT1) == 16, "PrimOpT1 must be 16 bytes");

struct MiniDagT1 {
    uint8_t  mode;
    uint8_t  op1;
    uint8_t  op2;
    uint8_t  leaf_a;
    uint8_t  leaf_b;
    uint8_t  leaf_c;
    uint16_t cost;
};
static_assert(sizeof(MiniDagT1) == 8, "MiniDagT1 must be 8 bytes");

struct BinRecDefT1 {
    MiniDagT1 base_dag;
    MiniDagT1 step0_dag;
    MiniDagT1 step1_dag;
    uint32_t  arena_id;
    uint32_t  pad;
};
static_assert(sizeof(BinRecDefT1) == 32, "BinRecDefT1 must be 32 bytes");

struct SideSpecT1 {
    uint16_t is_comp;
    uint16_t iop;
    uint16_t il;
    uint16_t ir;
};
static_assert(sizeof(SideSpecT1) == 8, "SideSpecT1 must be 8 bytes");

struct PairSpecT1 {
    SideSpecT1 lhs;
    SideSpecT1 rhs;
};
static_assert(sizeof(PairSpecT1) == 16, "PairSpecT1 must be 16 bytes");

struct HornGuardOut {
    uint32_t pair_idx;
    uint32_t guard_idx;
    uint32_t sat_count;
    uint32_t viol_count;
};
static_assert(sizeof(HornGuardOut) == 16, "HornGuardOut must be 16 bytes");

DEV uint64_t eval_transducer_t1(uint32_t cfg, uint64_t x, uint64_t y) {
    uint32_t out_tt = cfg & 0xFFu;
    uint32_t st_tt  = (cfg >> 8u) & 0xFFu;
    uint32_t s      = (cfg >> 16u) & 1u;
    uint32_t tail   = (cfg >> 17u) & 1u;
    uint32_t mode   = (cfg >> 18u) & 1u;

    if (mode == 1u) {
        uint64_t u = x | y;
        while (u != 0ULL) {
            uint32_t idx = s | (uint32_t)((x & 1ULL) << 1u) | (uint32_t)((y & 1ULL) << 2u);
            s = (st_tt >> idx) & 1u;
            x >>= 1u; y >>= 1u; u >>= 1u;
        }
        return (uint64_t)s;
    }

    uint64_t res = 0ULL;
    uint32_t shift = 0u;
    uint64_t u = x | y;
    while (u != 0ULL) {
        uint32_t idx = s | (uint32_t)((x & 1ULL) << 1u) | (uint32_t)((y & 1ULL) << 2u);
        uint32_t ob  = (out_tt >> idx) & 1u;
        s            = (st_tt >> idx) & 1u;
        if (ob) {
            if (shift >= 62u) return BB_OVF_VAL;
            res |= (1ULL << shift);
        }
        ++shift;
        x >>= 1u; y >>= 1u; u >>= 1u;
    }
    if (tail) {
        uint32_t ob = (out_tt >> s) & 1u;
        if (ob) {
            if (shift >= 62u) return BB_OVF_VAL;
            res |= (1ULL << shift);
        }
    }
    return res;
}

DEV uint64_t eval_leaf_t1(uint8_t leaf, uint64_t v0, uint64_t v1, uint64_t v2) {
    switch (leaf) {
        case 0u: return 0ULL;
        case 1u: return 1ULL;
        case 2u: return v0;
        case 3u: return v1;
        default: return v2;
    }
}

DEV uint64_t eval_primop_t0_h(const PrimOpT1& op, uint64_t a, uint64_t b) {
    if (a == BB_OVF_VAL || b == BB_OVF_VAL) return BB_OVF_VAL;
    switch (op.kind) {
        case OPK_CONST0_T1: return 0ULL;
        case OPK_CONST1_T1: return 1ULL;
        case OPK_VAR0_T1:   return a;
        case OPK_VAR1_T1:   return b;
        case OPK_SCAN0_T1:
        case OPK_SCAN1_T1:  return eval_transducer_t1(op.param, a, b);
        default:            return BB_OVF_VAL;
    }
}

DEV uint64_t eval_minidag_t0_h(const MiniDagT1& d, uint64_t v0, uint64_t v1, uint64_t v2, const PrimOpT1* ops) {
    uint64_t la = eval_leaf_t1(d.leaf_a, v0, v1, v2);
    if (d.mode == 0u) return la;
    uint64_t lb = eval_leaf_t1(d.leaf_b, v0, v1, v2);
    if (d.mode == 1u) return eval_primop_t0_h(ops[d.op1], la, lb);
    uint64_t lc = eval_leaf_t1(d.leaf_c, v0, v1, v2);
    if (d.mode == 2u) {
        uint64_t mid = eval_primop_t0_h(ops[d.op2], la, lb);
        return eval_primop_t0_h(ops[d.op1], mid, lc);
    }
    uint64_t mid = eval_primop_t0_h(ops[d.op2], lb, lc);
    return eval_primop_t0_h(ops[d.op1], la, mid);
}

DEV uint64_t eval_primop_t1_h(const PrimOpT1& op, uint64_t a, uint64_t b, const PrimOpT1* ops, const BinRecDefT1* recs) {
    if (a == BB_OVF_VAL || b == BB_OVF_VAL) return BB_OVF_VAL;
    if (op.kind != OPK_BINREC_T1) return eval_primop_t0_h(op, a, b);
    const BinRecDefT1& rd = recs[op.param];
    uint64_t acc = eval_minidag_t0_h(rd.base_dag, a, 0ULL, 0ULL, ops);
    if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    if (b == 0ULL) return acc;
    uint32_t L = bitlen64_t1(b);
    for (uint32_t step = 0u; step < L; ++step) {
        uint32_t bit_i = L - 1u - step;
        uint64_t pref  = (bit_i + 1u < 64u) ? (b >> (bit_i + 1u)) : 0ULL;
        uint32_t bit   = (uint32_t)((b >> bit_i) & 1ULL);
        acc = (bit == 0u)
            ? eval_minidag_t0_h(rd.step0_dag, a, pref, acc, ops)
            : eval_minidag_t0_h(rd.step1_dag, a, pref, acc, ops);
        if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    }
    return acc;
}

DEV uint64_t eval_minidag_t1_h(const MiniDagT1& d, uint64_t v0, uint64_t v1, uint64_t v2, const PrimOpT1* ops, const BinRecDefT1* recs) {
    uint64_t la = eval_leaf_t1(d.leaf_a, v0, v1, v2);
    if (d.mode == 0u) return la;
    uint64_t lb = eval_leaf_t1(d.leaf_b, v0, v1, v2);
    if (d.mode == 1u) return eval_primop_t1_h(ops[d.op1], la, lb, ops, recs);
    uint64_t lc = eval_leaf_t1(d.leaf_c, v0, v1, v2);
    if (d.mode == 2u) {
        uint64_t mid = eval_primop_t1_h(ops[d.op2], la, lb, ops, recs);
        return eval_primop_t1_h(ops[d.op1], mid, lc, ops, recs);
    }
    uint64_t mid = eval_primop_t1_h(ops[d.op2], lb, lc, ops, recs);
    return eval_primop_t1_h(ops[d.op1], la, mid, ops, recs);
}

DEV uint64_t eval_primop_t2_h(const PrimOpT1& op, uint64_t a, uint64_t b, const PrimOpT1* ops, const BinRecDefT1* recs) {
    if (a == BB_OVF_VAL || b == BB_OVF_VAL) return BB_OVF_VAL;
    if (op.kind != OPK_BINREC_T1) return eval_primop_t0_h(op, a, b);
    const BinRecDefT1& rd = recs[op.param];
    uint64_t acc = eval_minidag_t1_h(rd.base_dag, a, 0ULL, 0ULL, ops, recs);
    if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    if (b == 0ULL) return acc;
    uint32_t L = bitlen64_t1(b);
    for (uint32_t step = 0u; step < L; ++step) {
        uint32_t bit_i = L - 1u - step;
        uint64_t pref  = (bit_i + 1u < 64u) ? (b >> (bit_i + 1u)) : 0ULL;
        uint32_t bit   = (uint32_t)((b >> bit_i) & 1ULL);
        acc = (bit == 0u)
            ? eval_minidag_t1_h(rd.step0_dag, a, pref, acc, ops, recs)
            : eval_minidag_t1_h(rd.step1_dag, a, pref, acc, ops, recs);
        if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    }
    return acc;
}

DEV uint64_t eval_minidag_t2_h(const MiniDagT1& d, uint64_t v0, uint64_t v1, uint64_t v2, const PrimOpT1* ops, const BinRecDefT1* recs) {
    uint64_t la = eval_leaf_t1(d.leaf_a, v0, v1, v2);
    if (d.mode == 0u) return la;
    uint64_t lb = eval_leaf_t1(d.leaf_b, v0, v1, v2);
    if (d.mode == 1u) return eval_primop_t2_h(ops[d.op1], la, lb, ops, recs);
    uint64_t lc = eval_leaf_t1(d.leaf_c, v0, v1, v2);
    if (d.mode == 2u) {
        uint64_t mid = eval_primop_t2_h(ops[d.op2], la, lb, ops, recs);
        return eval_primop_t2_h(ops[d.op1], mid, lc, ops, recs);
    }
    uint64_t mid = eval_primop_t2_h(ops[d.op2], lb, lc, ops, recs);
    return eval_primop_t2_h(ops[d.op1], la, mid, ops, recs);
}

DEV uint64_t eval_side_t1(
    const SideSpecT1& s,
    uint64_t x,
    uint64_t y,
    uint64_t z,
    const PrimOpT1* ops,
    const BinRecDefT1* recs,
    const MiniDagT1* sub_dags
) {
    uint64_t vl = eval_minidag_t2_h(sub_dags[s.il], x, y, z, ops, recs);
    if (s.is_comp == 0u) return vl;
    const PrimOpT1& rop = ops[s.iop];
    uint64_t vr = (rop.arity == 1u) ? 0ULL : eval_minidag_t2_h(sub_dags[s.ir], x, y, z, ops, recs);
    return eval_primop_t2_h(rop, vl, vr, ops, recs);
}

DEV bool eval_guard16(uint32_t g, uint64_t x0, uint64_t x1, uint64_t x2) {
    switch (g & 15u) {
        case 0u:  return x0 >= 1ULL;
        case 1u:  return x1 >= 1ULL;
        case 2u:  return x2 >= 1ULL;
        case 3u:  return (x0 >= 1ULL) && (x1 >= 1ULL);
        case 4u:  return (x0 >= 1ULL) && (x2 >= 1ULL);
        case 5u:  return (x1 >= 1ULL) && (x2 >= 1ULL);
        case 6u:  return (x0 >= 1ULL) && (x1 >= 1ULL) && (x2 >= 1ULL);
        case 7u:  return x0 >= 2ULL;
        case 8u:  return x1 >= 2ULL;
        case 9u:  return x2 >= 2ULL;
        case 10u: return x0 == 0ULL;
        case 11u: return x1 == 0ULL;
        case 12u: return x0 == x1;
        case 13u: return x1 == x2;
        case 14u: return x0 <= x1;
        default:  return (x0 & x1) == 0ULL;
    }
}

struct ParamsT1bHorn {
    const uint64_t*    tx;
    const uint64_t*    ty;
    const uint64_t*    tz;
    const PrimOpT1*    ops;
    const BinRecDefT1* recs;
    const MiniDagT1*   sub_dags;
    const PairSpecT1*  pairs;
    HornGuardOut*      out;
    uint32_t           n_pairs;
    uint32_t           n_triples;
};

KERNEL void k_t1b_horn_guard_rescue(ParamsT1bHorn p) {
    uint32_t total = p.n_pairs * 16u;
#if defined(BB_HOST_MAIN)
    const unsigned int n_th = 16u;
    std::vector<std::thread> workers;
    workers.reserve(n_th);
    for (unsigned int tid = 0u; tid < n_th; ++tid) {
        workers.emplace_back([&, tid]() {
            for (uint32_t gid = tid; gid < total; gid += n_th) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < total) {
        {
#endif
                uint32_t pi = gid / 16u;
                uint32_t gi = gid % 16u;
                const PairSpecT1 ps = p.pairs[pi];

                uint32_t sat = 0u;
                uint32_t viol = 0u;
                for (uint32_t k = 0u; k < p.n_triples; ++k) {
                    uint64_t x = p.tx[k], y = p.ty[k], z = p.tz[k];
                    if (!eval_guard16(gi, x, y, z)) continue;
                    ++sat;
                    uint64_t vl = eval_side_t1(ps.lhs, x, y, z, p.ops, p.recs, p.sub_dags);
                    uint64_t vr = eval_side_t1(ps.rhs, x, y, z, p.ops, p.recs, p.sub_dags);
                    if (vl != vr) ++viol;
                }

                HornGuardOut ho;
                ho.pair_idx  = pi;
                ho.guard_idx = gi;
                ho.sat_count = sat;
                ho.viol_count = viol;
                p.out[gid]   = ho;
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
        if (argc < 4) return 2;
        uint32_t n_cfgs = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<T1aDfaoOut> out(n_cfgs);
        ParamsT1aDfao p{out.data(), n_cfgs, 0u};
        k_t1a_dfao_4state(p);
        return write_vec(argv[3], out.data(), out.size() * sizeof(T1aDfaoOut)) ? 0 : 4;
    }
    if (mode == 2) {
        if (argc < 4) return 2;
        uint32_t n_cands = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<T1aCoupledOut> out(n_cands);
        ParamsT1aCoupled p{out.data(), n_cands, 0u};
        k_t1a_coupled_rec2(p);
        return write_vec(argv[3], out.data(), out.size() * sizeof(T1aCoupledOut)) ? 0 : 4;
    }
    if (mode == 3) {
        if (argc < 7) return 2;
        uint32_t np = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<uint64_t> px(np), py(np), pz(np);
        std::vector<uint8_t> rel(T1_N_EXPRS * T1_N_EXPRS);
        if (!read_vec(argv[3], px.data(), np * sizeof(uint64_t))) return 3;
        if (!read_vec(argv[4], py.data(), np * sizeof(uint64_t))) return 3;
        if (!read_vec(argv[5], pz.data(), np * sizeof(uint64_t))) return 3;
        ParamsT1bDominance pd{px.data(), py.data(), pz.data(), rel.data(), np, 0u};
        k_t1b_dominance_pairs(pd);
        return write_vec(argv[6], rel.data(), rel.size()) ? 0 : 4;
    }
    if (mode == 4) {
        if (argc < 12) return 2;
        uint32_t n_pairs   = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        uint32_t n_triples = (uint32_t)std::strtoul(argv[3], nullptr, 10);
        uint32_t n_ops     = (uint32_t)std::strtoul(argv[4], nullptr, 10);
        uint32_t n_recs    = (uint32_t)std::strtoul(argv[5], nullptr, 10);
        uint32_t n_subs    = (uint32_t)std::strtoul(argv[6], nullptr, 10);
        std::vector<uint64_t>    tx(n_triples), ty(n_triples), tz(n_triples);
        std::vector<PrimOpT1>    ops(n_ops);
        std::vector<BinRecDefT1> recs(n_recs);
        std::vector<MiniDagT1>   subs(n_subs);
        std::vector<PairSpecT1>  pairs(n_pairs);
        std::vector<HornGuardOut> out(n_pairs * 16u);
        FILE* fb = std::fopen(argv[7], "rb");
        if (!fb) return 3;
        bool ok = true;
        ok = ok && (std::fread(tx.data(), sizeof(uint64_t), n_triples, fb) == n_triples);
        ok = ok && (std::fread(ty.data(), sizeof(uint64_t), n_triples, fb) == n_triples);
        ok = ok && (std::fread(tz.data(), sizeof(uint64_t), n_triples, fb) == n_triples);
        ok = ok && (std::fread(ops.data(), sizeof(PrimOpT1), n_ops, fb) == n_ops);
        ok = ok && (std::fread(recs.data(), sizeof(BinRecDefT1), n_recs, fb) == n_recs);
        ok = ok && (std::fread(subs.data(), sizeof(MiniDagT1), n_subs, fb) == n_subs);
        ok = ok && (std::fread(pairs.data(), sizeof(PairSpecT1), n_pairs, fb) == n_pairs);
        std::fclose(fb);
        if (!ok) return 3;
        (void)argv[8]; (void)argv[9]; (void)argv[10];
        ParamsT1bHorn ph{tx.data(), ty.data(), tz.data(), ops.data(), recs.data(), subs.data(), pairs.data(), out.data(), n_pairs, n_triples};
        k_t1b_horn_guard_rescue(ph);
        return write_vec(argv[11], out.data(), out.size() * sizeof(HornGuardOut)) ? 0 : 4;
    }
    return 2;
}
#endif
