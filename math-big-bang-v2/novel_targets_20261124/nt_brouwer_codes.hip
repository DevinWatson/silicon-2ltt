// ============================================================================
// Pure-Silicon Zero-FP Binary & Constant-Weight Code Hunter (`gfx1100` Wave32)
//   Targets: Brouwer A(n, d) (even-weight reduction, 0 in C) and A(n, d, w).
//   Algorithm: 32-lane parallel 0-conflict add + 1-conflict tabu plateau swap
//              + evicted-ball 1-out/2-in probe + XOR/cyclic closure + ruin kick.
//   Strict ISA laws: ZERO FP/BF16, ZERO v_div, ZERO scratch/spills, Wave32.
// ============================================================================

#if defined(__AMDGCN__) || defined(__HIP_DEVICE_COMPILE__)
#if !defined(_STDINT_H) && !defined(_STDINT_H_) && !defined(__CLANG_STDINT_H) && !defined(UINT64_MAX)
typedef signed char        int8_t;
typedef unsigned char      uint8_t;
typedef short              int16_t;
typedef unsigned short     uint16_t;
typedef int                int32_t;
typedef unsigned int       uint32_t;
typedef long long          int64_t;
typedef unsigned long long uint64_t;
#endif
#else
#include <stdint.h>
#endif

#define DEV static inline __attribute__((device))
#define SHARED __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(32, 32)))

static constexpr uint32_t MAX_M         = 512u;
static constexpr uint32_t TABU_LEN      = 32u;

struct BrouwerBlockLds {
    uint32_t code[MAX_M];
    uint32_t tabu[TABU_LEN];
    uint32_t evicted;
    uint32_t tabu_pos;
};

static_assert(sizeof(BrouwerBlockLds) <= 4096u, "BrouwerBlockLds must fit in 4 KiB LDS");

static SHARED BrouwerBlockLds g_lds;

DEV uint64_t sm64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

DEV uint64_t sm64_next(uint64_t& st) {
    st += 0x9E3779B97F4A7C15ULL;
    return sm64_mix(st);
}

// Division-free Lemire range in [0, bound - 1], bound >= 1
DEV uint32_t fast_range(uint32_t r, uint32_t bound) {
    return (uint32_t)(((uint64_t)r * (uint64_t)bound) >> 32);
}

DEV uint32_t u32_uniform(uint32_t x) {
    return (uint32_t)__builtin_amdgcn_readfirstlane((int32_t)x);
}

DEV uint32_t w32_bcast_u32(uint32_t val, uint32_t src_lane) {
    return (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(src_lane << 2), (int32_t)val);
}

DEV void w32_argmin_u64(uint64_t key, uint32_t lane, uint64_t& out_key, uint32_t& out_lane) {
    uint64_t bk = key;
    uint32_t bl = lane;
    #pragma clang loop unroll(disable)
    for (uint32_t d = 16u; d > 0u; d >>= 1) {
        uint32_t peer = lane ^ d;
        uint32_t plo = (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), (int32_t)(uint32_t)(bk & 0xFFFFFFFFULL));
        uint32_t phi = (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), (int32_t)(uint32_t)(bk >> 32));
        uint64_t pk  = ((uint64_t)phi << 32) | (uint64_t)plo;
        uint32_t pl  = (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)(peer << 2), (int32_t)bl);
        if (pk < bk || (pk == bk && pl < bl)) {
            bk = pk;
            bl = pl;
        }
    }
    out_key = bk;
    out_lane = bl;
}

// k-th set bit in 32-bit mask (0 <= k < popcount(mask)), zero division, zero scratch
DEV uint32_t nth_set_bit32(uint32_t mask, uint32_t k) {
    uint32_t m = mask;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < k; ++i) {
        m &= (m - 1u);
    }
    return (uint32_t)__builtin_ctz(m);
}

// Rotate lower n bits left by r (0 <= r < n)
DEV uint32_t rotl_n(uint32_t x, uint32_t r, uint32_t n, uint32_t mask_n) {
    if (r == 0u) return x & mask_n;
    return (((x << r) | (x >> (n - r))) & mask_n);
}

// Uniform random weight-w word in {0,1}^n
DEV uint32_t rand_cw_word(uint64_t& rng, uint32_t n, uint32_t w, uint32_t mask_n) {
    uint32_t x = 0u;
    uint32_t avail = mask_n;
    uint32_t rem = n;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < w; ++i) {
        uint32_t r = (uint32_t)sm64_next(rng);
        uint32_t k = fast_range(r, rem);
        uint32_t b = nth_set_bit32(avail, k);
        x |= (1u << b);
        avail ^= (1u << b);
        rem -= 1u;
    }
    return x;
}

// Mutate a weight-w word by `swaps` exact (1->0, 0->1) bit swaps
DEV uint32_t mutate_cw_word(uint32_t x, uint64_t& rng, uint32_t n, uint32_t w, uint32_t mask_n, uint32_t swaps) {
    uint32_t nw = n - w;
    #pragma clang loop unroll(disable)
    for (uint32_t s = 0u; s < swaps; ++s) {
        uint64_t r = sm64_next(rng);
        uint32_t k1 = fast_range((uint32_t)r, w);
        uint32_t k0 = fast_range((uint32_t)(r >> 32), nw);
        uint32_t b1 = nth_set_bit32(x, k1);
        uint32_t b0 = nth_set_bit32((~x) & mask_n, k0);
        x ^= (1u << b1) | (1u << b0);
    }
    return x;
}

// Enforce even Hamming weight on a general binary word in {0,1}^n
DEV uint32_t make_even_word(uint32_t x, uint32_t r, uint32_t n, uint32_t mask_n) {
    x &= mask_n;
    if ((uint32_t)__builtin_popcount(x) & 1u) {
        uint32_t b = fast_range(r, n);
        x ^= (1u << b);
    }
    return x;
}

// Flip `pairs` pairs of distinct bits in an even-weight word (preserves even weight)
DEV uint32_t mutate_even_word(uint32_t x, uint64_t& rng, uint32_t n, uint32_t mask_n, uint32_t pairs) {
    #pragma clang loop unroll(disable)
    for (uint32_t p = 0u; p < pairs; ++p) {
        uint64_t r = sm64_next(rng);
        uint32_t b1 = fast_range((uint32_t)r, n);
        uint32_t b2 = fast_range((uint32_t)(r >> 32), n - 1u);
        if (b2 >= b1) b2 += 1u;
        x ^= (1u << b1) | (1u << b2);
    }
    return x & mask_n;
}

// Crossover of two weight-w words: keep common 1-bits, fill remaining from union/random
DEV uint32_t crossover_cw(uint32_t a, uint32_t b, uint64_t& rng, uint32_t n, uint32_t w, uint32_t mask_n) {
    uint32_t x = a & b;
    uint32_t cur_w = (uint32_t)__builtin_popcount(x);
    uint32_t pool = (a ^ b) & mask_n;
    uint32_t pool_cnt = (uint32_t)__builtin_popcount(pool);
    #pragma clang loop unroll(disable)
    while (cur_w < w && pool_cnt > 0u) {
        uint32_t r = (uint32_t)sm64_next(rng);
        uint32_t k = fast_range(r, pool_cnt);
        uint32_t bit = nth_set_bit32(pool, k);
        x |= (1u << bit);
        pool ^= (1u << bit);
        pool_cnt -= 1u;
        cur_w += 1u;
    }
    uint32_t rem_mask = (~x) & mask_n;
    uint32_t rem_cnt = n - cur_w;
    #pragma clang loop unroll(disable)
    while (cur_w < w) {
        uint32_t r = (uint32_t)sm64_next(rng);
        uint32_t k = fast_range(r, rem_cnt);
        uint32_t bit = nth_set_bit32(rem_mask, k);
        x |= (1u << bit);
        rem_mask ^= (1u << bit);
        rem_cnt -= 1u;
        cur_w += 1u;
    }
    return x;
}

KERNEL void nt_brouwer_step(
    uint32_t* d_best_codes,
    uint32_t* d_best_sizes,
    uint32_t* d_cur_codes,
    uint32_t* d_cur_sizes,
    uint64_t* d_rng_states,
    uint32_t* d_stalls,
    const uint32_t* d_elite_code,
    uint32_t elite_size,
    uint32_t n_bits,
    uint32_t d_min,
    uint32_t weight_w,
    uint32_t iters,
    uint32_t batch_idx
) {
    const uint32_t lane  = (uint32_t)__builtin_amdgcn_workitem_id_x() & 31u;
    const uint32_t wid   = (uint32_t)__builtin_amdgcn_workgroup_id_x();

    const uint32_t mask_n = (n_bits == 32u) ? 0xFFFFFFFFu : ((1u << n_bits) - 1u);
    const uint32_t max_ov = (weight_w > 0u) ? (weight_w - (d_min >> 1)) : 0u;

    uint32_t cur_m  = u32_uniform(d_cur_sizes[wid]);
    uint32_t best_m = u32_uniform(d_best_sizes[wid]);
    uint32_t stall  = u32_uniform(d_stalls[wid]);
    uint64_t warp_rng = d_rng_states[wid];
    uint64_t lane_rng = sm64_mix(warp_rng ^ ((uint64_t)(lane + 1u) * 0x9E3779B97F4A7C15ULL) ^ ((uint64_t)batch_idx << 32));

    // Load working code into LDS collaboratively
    const uint32_t base = wid * MAX_M;
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < cur_m; i += 32u) {
        g_lds.code[i] = d_cur_codes[base + i];
    }
    g_lds.tabu[lane] = 0xFFFFFFFFu;
    if (lane == 0u) {
        g_lds.tabu_pos = 0u;
        g_lds.evicted = (cur_m > 0u) ? g_lds.code[cur_m - 1u] : 0u;
    }
    __builtin_amdgcn_s_barrier();

    // Initialize empty warp if cur_m == 0
    if (cur_m == 0u) {
        if (lane == 0u) {
            uint32_t w0 = (weight_w > 0u) ? rand_cw_word(warp_rng, n_bits, weight_w, mask_n) : 0u;
            g_lds.code[0] = w0;
            g_lds.evicted = w0;
        }
        cur_m = 1u;
        __builtin_amdgcn_s_barrier();
        if (best_m < 1u) {
            best_m = 1u;
            if (lane == 0u) {
                d_best_codes[base] = g_lds.code[0];
            }
        }
        __builtin_amdgcn_s_barrier();
    }

    // Per-warp patience diversity: 800 .. 4300 steps before ruin-and-recreate kick
    const uint32_t kick_thresh = 800u + ((wid & 7u) * 500u);

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < iters; ++it) {
        // Generate 32 diverse legal candidate codewords across the 32 lanes
        uint32_t cand = 0u;
        uint32_t ev = g_lds.evicted;

        if (weight_w > 0u) {
            // Constant-weight A(n, d, w) candidate families
            if (lane < 10u) {
                uint32_t sw = (lane < 6u) ? 1u : 2u;
                cand = mutate_cw_word(ev, lane_rng, n_bits, weight_w, mask_n, sw);
            } else if (lane < 18u) {
                uint32_t idx = fast_range((uint32_t)sm64_next(lane_rng), cur_m);
                uint32_t base_w = g_lds.code[idx];
                uint32_t sw = (lane < 13u) ? 1u : ((lane < 16u) ? 2u : 3u);
                cand = mutate_cw_word(base_w, lane_rng, n_bits, weight_w, mask_n, sw);
            } else if (lane < 24u) {
                uint64_t r = sm64_next(lane_rng);
                uint32_t i1 = fast_range((uint32_t)r, cur_m);
                uint32_t w1 = g_lds.code[i1];
                if (lane < 21u) {
                    uint32_t rot = 1u + fast_range((uint32_t)(r >> 32), n_bits - 1u);
                    cand = rotl_n(w1, rot, n_bits, mask_n);
                } else {
                    uint32_t i2 = fast_range((uint32_t)(r >> 32), cur_m);
                    uint32_t w2 = g_lds.code[i2];
                    cand = crossover_cw(w1, w2, lane_rng, n_bits, weight_w, mask_n);
                }
            } else {
                cand = rand_cw_word(lane_rng, n_bits, weight_w, mask_n);
            }
        } else {
            // General binary A(n, d) candidate families (even-weight, 0 pinned at code[0])
            if (lane < 10u) {
                uint32_t prs = (lane < 6u) ? 1u : 2u;
                cand = mutate_even_word(ev, lane_rng, n_bits, mask_n, prs);
                if (cand == 0u) cand = mutate_even_word(ev, lane_rng, n_bits, mask_n, 3u);
            } else if (lane < 18u) {
                uint32_t idx = fast_range((uint32_t)sm64_next(lane_rng), cur_m);
                uint32_t base_w = g_lds.code[idx];
                uint32_t prs = (lane < 13u) ? 1u : ((lane < 16u) ? 2u : 3u);
                cand = mutate_even_word(base_w, lane_rng, n_bits, mask_n, prs);
            } else if (lane < 25u) {
                uint64_t r = sm64_next(lane_rng);
                uint32_t ia = fast_range((uint32_t)r, cur_m);
                uint32_t ib = fast_range((uint32_t)(r >> 32), cur_m);
                if (lane < 22u) {
                    uint32_t ic = fast_range((uint32_t)sm64_next(lane_rng), cur_m);
                    cand = (g_lds.code[ia] ^ g_lds.code[ib] ^ g_lds.code[ic]) & mask_n;
                    if (lane == 21u) {
                        cand = mutate_even_word(cand, lane_rng, n_bits, mask_n, 1u);
                    }
                } else if (lane < 24u) {
                    uint32_t rot = 1u + fast_range((uint32_t)(r >> 32), n_bits - 1u);
                    cand = rotl_n(g_lds.code[ia], rot, n_bits, mask_n);
                } else {
                    cand = make_even_word((~g_lds.code[ia]) & mask_n, (uint32_t)(r >> 32), n_bits, mask_n);
                }
            } else {
                uint64_t r = sm64_next(lane_rng);
                if (lane < 28u) {
                    cand = rand_cw_word(lane_rng, n_bits, d_min, mask_n);
                } else {
                    cand = make_even_word((uint32_t)r, (uint32_t)(r >> 32), n_bits, mask_n);
                }
            }
        }

        // Exact conflict scan against cur_m codewords (early exit on conf >= 2)
        uint32_t conf = 0u;
        uint32_t hit_idx = 0u;
        if (weight_w > 0u) {
            #pragma clang loop unroll(disable)
            for (uint32_t j = 0u; j < cur_m; ++j) {
                uint32_t cj = g_lds.code[j];
                if ((uint32_t)__builtin_popcount(cand & cj) > max_ov) {
                    hit_idx = j;
                    conf += 1u;
                    if (conf >= 2u) break;
                }
            }
        } else {
            #pragma clang loop unroll(disable)
            for (uint32_t j = 0u; j < cur_m; ++j) {
                uint32_t cj = g_lds.code[j];
                if ((uint32_t)__builtin_popcount(cand ^ cj) < d_min) {
                    hit_idx = j;
                    conf += 1u;
                    if (conf >= 2u) break;
                }
            }
        }

        // Reject trivial identity swap or pinned code[0]=0 swap, and check short tabu ring
        uint32_t valid_swap = 0u;
        if (conf == 1u) {
            uint32_t existing = g_lds.code[hit_idx];
            if (cand != existing && !(weight_w == 0u && hit_idx == 0u)) {
                uint32_t is_tabu = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t t = 0u; t < TABU_LEN; ++t) {
                    if (g_lds.tabu[t] == cand) {
                        is_tabu = 1u;
                        break;
                    }
                }
                if (is_tabu == 0u) valid_swap = 1u;
            }
        }

        // Build deterministic priority key: 0 = ADD (best), 1 = SWAP, 2 = NOOP
        uint64_t key = (2ULL << 32) | (uint64_t)lane;
        if (conf == 0u && cur_m < MAX_M) {
            key = (0ULL << 32) | (uint64_t)lane;
        } else if (valid_swap != 0u) {
            uint32_t tie = (uint32_t)sm64_next(lane_rng) & 0xFFFFu;
            key = (1ULL << 32) | ((uint64_t)tie << 8) | (uint64_t)lane;
        }

        uint64_t best_key = 0ULL;
        uint32_t win_lane = 0u;
        w32_argmin_u64(key, lane, best_key, win_lane);

        uint32_t action = (uint32_t)(best_key >> 32);
        uint32_t win_cand = w32_bcast_u32(cand, win_lane);
        uint32_t win_hit  = w32_bcast_u32(hit_idx, win_lane);

        if (action == 0u) {
            if (lane == 0u) {
                g_lds.code[cur_m] = win_cand;
            }
            cur_m += 1u;
            stall = 0u;
            __builtin_amdgcn_s_barrier();
            if (cur_m > best_m) {
                best_m = cur_m;
                #pragma clang loop unroll(disable)
                for (uint32_t i = lane; i < best_m; i += 32u) {
                    d_best_codes[base + i] = g_lds.code[i];
                }
            }
        } else if (action == 1u) {
            if (lane == 0u) {
                uint32_t old_w = g_lds.code[win_hit];
                g_lds.code[win_hit] = win_cand;
                uint32_t tp = g_lds.tabu_pos;
                g_lds.tabu[tp & (TABU_LEN - 1u)] = old_w;
                g_lds.tabu_pos = tp + 1u;
                g_lds.evicted = old_w;
            }
            stall += 1u;
            __builtin_amdgcn_s_barrier();
        } else {
            stall += 1u;
        }

        // Ruin-and-recreate kick on stagnation (with periodic global elite cloning)
        if (stall >= kick_thresh) {
            uint64_t kr = sm64_next(warp_rng);
            uint32_t kr_lo = u32_uniform((uint32_t)kr);
            uint32_t kr_hi = u32_uniform((uint32_t)(kr >> 32));

            if ((kr_lo & 1u) == 0u && elite_size > 0u && elite_size <= MAX_M) {
                cur_m = elite_size;
                #pragma clang loop unroll(disable)
                for (uint32_t i = lane; i < cur_m; i += 32u) {
                    g_lds.code[i] = d_elite_code[i];
                }
            } else if (best_m > 0u) {
                cur_m = best_m;
                #pragma clang loop unroll(disable)
                for (uint32_t i = lane; i < cur_m; i += 32u) {
                    g_lds.code[i] = d_best_codes[base + i];
                }
            }
            __builtin_amdgcn_s_barrier();

            uint32_t k_drop = 2u + (kr_hi & 7u);
            if (k_drop > 7u) k_drop = 7u;
            if (cur_m > 1u + k_drop) {
                if (lane == 0u) {
                    uint32_t last_ev = g_lds.evicted;
                    #pragma clang loop unroll(disable)
                    for (uint32_t d = 0u; d < k_drop; ++d) {
                        uint32_t span = (weight_w == 0u) ? (cur_m - 1u) : cur_m;
                        uint32_t ridx = fast_range((uint32_t)sm64_next(warp_rng), span);
                        if (weight_w == 0u) ridx += 1u;
                        last_ev = g_lds.code[ridx];
                        g_lds.code[ridx] = g_lds.code[cur_m - 1u];
                        cur_m -= 1u;
                    }
                    g_lds.evicted = last_ev;
                }
                cur_m = u32_uniform(cur_m);
            }
            g_lds.tabu[lane] = 0xFFFFFFFFu;
            stall = 0u;
            __builtin_amdgcn_s_barrier();
        }
    }

    // Persist working code & stats back to VRAM
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < cur_m; i += 32u) {
        d_cur_codes[base + i] = g_lds.code[i];
    }
    if (lane == 0u) {
        d_cur_sizes[wid]  = cur_m;
        d_best_sizes[wid] = best_m;
        d_stalls[wid]     = stall;
        d_rng_states[wid] = warp_rng;
    }
}
