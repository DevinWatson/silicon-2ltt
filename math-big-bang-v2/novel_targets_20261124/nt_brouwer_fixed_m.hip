// ============================================================================
// Pure-Silicon Zero-FP Fixed-M Hamming-Repulsion Code Hunter (`gfx1100` Wave32)
//   Exploits A(n, 2t) == A(n-1, 2t-1) so ALL n-1 exact 1-bit neighbors of any
//   conflicted codeword fit simultaneously across lanes 0..n-2 of a Wave32 warp!
//   Also supports constant-weight A(n, d, w) via exact 1-swap / 2-swap moves.
//   Minimizes quadratic Hamming repulsion sum_{(i,j)} max(0, d - dist(i,j))^2
//   + raw conflicting pair count raw_E -> 0 (exact valid code of size M!).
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

static constexpr uint32_t MAX_M    = 160u;
static constexpr uint32_t TABU_LEN = 32u;

struct FixedMBlockLds {
    uint32_t code[MAX_M];
    uint16_t conf[MAX_M];
    uint32_t tabu_word[TABU_LEN];
    uint32_t tabu_pos;
    uint32_t n_conf_idx;
    uint16_t conf_list[MAX_M];
};

static_assert(sizeof(FixedMBlockLds) <= 4096u, "FixedMBlockLds must fit in 4 KiB LDS");

static SHARED FixedMBlockLds g_lds;

DEV uint64_t sm64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

DEV uint64_t sm64_next(uint64_t& st) {
    st += 0x9E3779B97F4A7C15ULL;
    return sm64_mix(st);
}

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

DEV uint32_t nth_set_bit32(uint32_t mask, uint32_t k) {
    uint32_t m = mask;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < k; ++i) {
        m &= (m - 1u);
    }
    return (uint32_t)__builtin_ctz(m);
}

DEV uint32_t mutate_cw(uint32_t x, uint64_t& rng, uint32_t n, uint32_t w, uint32_t mask_n, uint32_t swaps) {
    uint32_t nw = n - w;
    #pragma clang loop unroll(disable)
    for (uint32_t s = 0u; s < swaps; ++s) {
        uint64_t r = sm64_next(rng);
        uint32_t b1 = nth_set_bit32(x, fast_range((uint32_t)r, w));
        uint32_t b0 = nth_set_bit32((~x) & mask_n, fast_range((uint32_t)(r >> 32), nw));
        x ^= (1u << b1) | (1u << b0);
    }
    return x;
}

DEV uint32_t pair_pen(uint32_t a, uint32_t b, uint32_t d_min) {
    uint32_t dist = (uint32_t)__builtin_popcount(a ^ b);
    if (dist >= d_min) return 0u;
    uint32_t gap = d_min - dist;
    return gap * gap;
}

// Recompute exact conf[0..M-1], raw_E (unordered conflicting pairs), and pen_E
DEV void recompute_energy(uint32_t M, uint32_t d_min, uint32_t lane, uint32_t& out_raw_E, uint32_t& out_pen_E) {
    uint32_t raw_acc = 0u;
    uint32_t pen_acc = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < M; i += 32u) {
        uint32_t ci = g_lds.code[i];
        uint32_t c_i = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < M; ++j) {
            if (j == i) continue;
            uint32_t dist = (uint32_t)__builtin_popcount(ci ^ g_lds.code[j]);
            if (dist < d_min) {
                c_i += 1u;
                if (j > i) {
                    raw_acc += 1u;
                    uint32_t g = d_min - dist;
                    pen_acc += g * g;
                }
            }
        }
        g_lds.conf[i] = (uint16_t)c_i;
    }
    #pragma clang loop unroll(disable)
    for (uint32_t s = 16u; s > 0u; s >>= 1) {
        raw_acc += (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ s) << 2), (int32_t)raw_acc);
        pen_acc += (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ s) << 2), (int32_t)pen_acc);
    }
    __builtin_amdgcn_s_barrier();
    out_raw_E = raw_acc;
    out_pen_E = pen_acc;
}

KERNEL void nt_brouwer_fixed_m_step(
    uint32_t* d_best_codes,     // num_warps * MAX_M
    uint32_t* d_best_raw_E,     // num_warps
    uint32_t* d_cur_codes,      // num_warps * MAX_M
    uint32_t* d_cur_raw_E,      // num_warps
    uint64_t* d_rng_states,     // num_warps
    uint32_t* d_stalls,         // num_warps
    const uint32_t* d_elite,    // MAX_M
    uint32_t elite_raw_E,
    uint32_t M,
    uint32_t n_bits,
    uint32_t d_min,
    uint32_t weight_w,          // 0 = unrestricted binary A(n_bits, d_min); >0 = constant-weight A(n_bits, d_min, weight_w)
    uint32_t iters,
    uint32_t batch_idx
) {
    const uint32_t lane = (uint32_t)__builtin_amdgcn_workitem_id_x() & 31u;
    const uint32_t wid  = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    const uint32_t base = wid * MAX_M;
    const uint32_t mask_n = (n_bits == 32u) ? 0xFFFFFFFFu : ((1u << n_bits) - 1u);

    uint64_t warp_rng = d_rng_states[wid];
    uint64_t lane_rng = sm64_mix(warp_rng ^ ((uint64_t)(lane + 1u) * 0x9E3779B97F4A7C15ULL) ^ ((uint64_t)batch_idx << 32));

    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < M; i += 32u) {
        g_lds.code[i] = d_cur_codes[base + i];
    }
    g_lds.tabu_word[lane] = 0xFFFFFFFFu;
    if (lane == 0u) g_lds.tabu_pos = 0u;
    __builtin_amdgcn_s_barrier();

    uint32_t cur_raw_E = 0u;
    uint32_t cur_pen_E = 0u;
    recompute_energy(M, d_min, lane, cur_raw_E, cur_pen_E);

    uint32_t best_raw_E = u32_uniform(d_best_raw_E[wid]);
    uint32_t stall      = u32_uniform(d_stalls[wid]);

    if (cur_raw_E < best_raw_E) {
        best_raw_E = cur_raw_E;
        #pragma clang loop unroll(disable)
        for (uint32_t i = lane; i < M; i += 32u) {
            d_best_codes[base + i] = g_lds.code[i];
        }
    }

    const uint32_t kick_thresh = 2500u + ((wid & 7u) * 1000u);
    // Temperature diversity across warps: allow small uphill moves probabilistically
    const uint32_t noise_mask = ((wid & 7u) <= 1u) ? 7u : (((wid & 7u) <= 4u) ? 15u : 31u);

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < iters; ++it) {
        if (cur_raw_E == 0u) break;

        // Lane 0 selects a conflicted codeword `idx` (never index 0 if w==0 and pin_zero)
        uint32_t idx = 0u;
        if (lane == 0u) {
            uint32_t nc = 0u;
            uint32_t max_c = 0u;
            uint32_t arg_max = 0u;
            uint32_t start_i = (weight_w == 0u) ? 1u : 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t i = start_i; i < M; ++i) {
                uint32_t ci = (uint32_t)g_lds.conf[i];
                if (ci > 0u) {
                    g_lds.conf_list[nc++] = (uint16_t)i;
                    if (ci > max_c) {
                        max_c = ci;
                        arg_max = i;
                    }
                }
            }
            if (nc == 0u) {
                idx = start_i;
            } else {
                uint64_t r = sm64_next(warp_rng);
                if (((uint32_t)r & 3u) == 0u) {
                    idx = arg_max;
                } else {
                    idx = (uint32_t)g_lds.conf_list[fast_range((uint32_t)(r >> 32), nc)];
                }
            }
        }
        idx = u32_uniform(idx);
        uint32_t old_w = g_lds.code[idx];

        // Compute old penalty & raw conflicts of `old_w`
        uint32_t old_raw = (uint32_t)g_lds.conf[idx];
        uint32_t old_pen = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < M; ++j) {
            if (j == idx) continue;
            old_pen += pair_pen(old_w, g_lds.code[j], d_min);
        }

        // Generate 32 candidate replacements for `code[idx]` across all 32 lanes!
        uint32_t cand = old_w;
        if (weight_w == 0u) {
            if (lane < n_bits) {
                // EXACT FULL 1-BIT FLIP NEIGHBORHOOD across lanes 0..n_bits-1!
                cand = old_w ^ (1u << lane);
            } else if (lane < 29u) {
                // 2-bit flip
                uint64_t r = sm64_next(lane_rng);
                uint32_t b1 = fast_range((uint32_t)r, n_bits);
                uint32_t b2 = fast_range((uint32_t)(r >> 32), n_bits - 1u);
                if (b2 >= b1) b2 += 1u;
                cand = old_w ^ (1u << b1) ^ (1u << b2);
            } else if (lane < 31u) {
                // 3-way XOR coset proposal
                uint64_t r = sm64_next(lane_rng);
                uint32_t ia = fast_range((uint32_t)r, M);
                uint32_t ib = fast_range((uint32_t)(r >> 32), M);
                uint32_t ic = fast_range((uint32_t)sm64_next(lane_rng), M);
                cand = (g_lds.code[ia] ^ g_lds.code[ib] ^ g_lds.code[ic]) & mask_n;
            } else {
                // Fresh random word
                cand = (uint32_t)sm64_next(lane_rng) & mask_n;
            }
        } else {
            // Constant-weight: lanes 0..23 = 1-swap, lanes 24..30 = 2-swap, lane 31 = 3-swap
            uint32_t sw = (lane < 24u) ? 1u : ((lane < 31u) ? 2u : 3u);
            cand = mutate_cw(old_w, lane_rng, n_bits, weight_w, mask_n, sw);
        }

        // Evaluate exact new penalty & raw conflicts of `cand`
        uint32_t new_raw = 0u;
        uint32_t new_pen = 0u;
        uint32_t dup = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < M; ++j) {
            if (j == idx) continue;
            uint32_t cj = g_lds.code[j];
            if (cand == cj) dup = 1u;
            uint32_t dist = (uint32_t)__builtin_popcount(cand ^ cj);
            if (dist < d_min) {
                new_raw += 1u;
                uint32_t g = d_min - dist;
                new_pen += g * g;
            }
        }

        int32_t d_pen = (int32_t)new_pen - (int32_t)old_pen;
        int32_t d_raw = (int32_t)new_raw - (int32_t)old_raw;

        // Tabu check (with aspiration if it strictly lowers best_raw_E!)
        uint32_t is_tabu = 0u;
        if (cand == old_w || dup != 0u) {
            is_tabu = 1u;
        } else if ((int32_t)cur_raw_E + d_raw >= (int32_t)best_raw_E) {
            #pragma clang loop unroll(disable)
            for (uint32_t t = 0u; t < TABU_LEN; ++t) {
                if (g_lds.tabu_word[t] == cand) {
                    is_tabu = 1u;
                    break;
                }
            }
        }

        // Priority key: minimize (d_pen + 4*d_raw) so both smooth gradient and raw pairs drop!
        uint32_t tie = (uint32_t)sm64_next(lane_rng) & 0xFFFFu;
        int32_t score = d_pen + (d_raw * 4);
        uint32_t biased = is_tabu ? 0xFFFF00u : (uint32_t)(score + 65536);
        // Probabilistic noise escape on lane 30/31 when stalled
        if (!is_tabu && (lane == 30u || lane == 31u) && (tie & noise_mask) == 0u && score <= 12 && stall > 32u) {
            biased = 65536u;
        }
        uint64_t key = ((uint64_t)biased << 24) | ((uint64_t)tie << 8) | (uint64_t)lane;

        uint64_t win_key = 0ULL;
        uint32_t win_lane = 0u;
        w32_argmin_u64(key, lane, win_key, win_lane);

        uint32_t win_cand = w32_bcast_u32(cand, win_lane);
        uint32_t win_new_raw = w32_bcast_u32(new_raw, win_lane);
        int32_t  win_d_raw = (int32_t)w32_bcast_u32((uint32_t)d_raw, win_lane);
        int32_t  win_d_pen = (int32_t)w32_bcast_u32((uint32_t)d_pen, win_lane);
        uint32_t win_ok = ((win_key >> 24) < 0xFF0000ULL) ? 1u : 0u;

        if (win_ok != 0u) {
            // Update conf[j] for all j != idx in 32-lane parallel!
            #pragma clang loop unroll(disable)
            for (uint32_t j = lane; j < M; j += 32u) {
                if (j == idx) continue;
                uint32_t cj = g_lds.code[j];
                uint32_t was_c = ((uint32_t)__builtin_popcount(old_w ^ cj) < d_min) ? 1u : 0u;
                uint32_t now_c = ((uint32_t)__builtin_popcount(win_cand ^ cj) < d_min) ? 1u : 0u;
                if (was_c != now_c) {
                    g_lds.conf[j] = (uint16_t)((int32_t)g_lds.conf[j] + (int32_t)now_c - (int32_t)was_c);
                }
            }
            if (lane == 0u) {
                g_lds.code[idx] = win_cand;
                g_lds.conf[idx] = (uint16_t)win_new_raw;
                uint32_t tp = g_lds.tabu_pos;
                g_lds.tabu_word[tp & (TABU_LEN - 1u)] = old_w;
                g_lds.tabu_pos = tp + 1u;
            }
            cur_raw_E = (uint32_t)((int32_t)cur_raw_E + win_d_raw);
            cur_pen_E = (uint32_t)((int32_t)cur_pen_E + win_d_pen);
            __builtin_amdgcn_s_barrier();

            if (cur_raw_E < best_raw_E) {
                best_raw_E = cur_raw_E;
                stall = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t i = lane; i < M; i += 32u) {
                    d_best_codes[base + i] = g_lds.code[i];
                }
            } else {
                stall += 1u;
            }
        } else {
            stall += 1u;
        }

        // Elite-clone + multi-word perturbation kick on stagnation
        if (stall >= kick_thresh && cur_raw_E > 0u) {
            uint64_t kr = sm64_next(warp_rng);
            uint32_t kr_lo = u32_uniform((uint32_t)kr);
            if ((kr_lo & 1u) == 0u && elite_raw_E < 1000000u) {
                #pragma clang loop unroll(disable)
                for (uint32_t i = lane; i < M; i += 32u) {
                    g_lds.code[i] = d_elite[i];
                }
            } else {
                #pragma clang loop unroll(disable)
                for (uint32_t i = lane; i < M; i += 32u) {
                    g_lds.code[i] = d_best_codes[base + i];
                }
            }
            __builtin_amdgcn_s_barrier();
            if (lane == 0u) {
                uint32_t start_i = (weight_w == 0u) ? 1u : 0u;
                uint32_t n_kick = 3u + (kr_lo & 7u);
                #pragma clang loop unroll(disable)
                for (uint32_t kk = 0u; kk < n_kick; ++kk) {
                    uint64_t rr = sm64_next(warp_rng);
                    uint32_t ki = start_i + fast_range((uint32_t)rr, M - start_i);
                    if (weight_w == 0u) {
                        uint32_t b1 = fast_range((uint32_t)(rr >> 32), n_bits);
                        uint32_t b2 = fast_range((uint32_t)sm64_next(warp_rng), n_bits);
                        g_lds.code[ki] ^= (1u << b1) ^ (1u << b2);
                    } else {
                        g_lds.code[ki] = mutate_cw(g_lds.code[ki], warp_rng, n_bits, weight_w, mask_n, 2u);
                    }
                }
            }
            g_lds.tabu_word[lane] = 0xFFFFFFFFu;
            stall = 0u;
            __builtin_amdgcn_s_barrier();
            recompute_energy(M, d_min, lane, cur_raw_E, cur_pen_E);
        }
    }

    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < M; i += 32u) {
        d_cur_codes[base + i] = g_lds.code[i];
    }
    if (lane == 0u) {
        d_cur_raw_E[wid]  = cur_raw_E;
        d_best_raw_E[wid] = best_raw_E;
        d_stalls[wid]     = stall;
        d_rng_states[wid] = warp_rng;
    }
}
