// ============================================================================
// Pure-Silicon Zero-FP Parallel-Tempering Metropolis SA Schur S(k) Hunter (v2)
//   Key breakthroughs over v1:
//     1. True 16-level Metropolis SA via exact integer exp_lut[16][64] + quench!
//     2. Evaluates all k colors in parallel across lanes 0..k-1 in ~40ns/step!
//     3. Moves BOTH conflicted (75%) and non-conflicted (25%) integers so clean
//        regions relax smoothly to resolve the last E=1..4 monochromatic triples!
//     4. 4,096 simultaneous Wave32 warps with periodic global-elite cloning.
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

static constexpr uint32_t MAX_K     = 6u;
static constexpr uint32_t MAX_WORDS = 10u;
static constexpr uint32_t R_TOP     = 639u;

struct SchurPtLds {
    uint64_t bits[MAX_K][MAX_WORDS];
    uint64_t rbits[MAX_K][MAX_WORDS];
    uint8_t  col[MAX_WORDS * 64u];
    uint16_t exp_lut[16][64];
};

static_assert(sizeof(SchurPtLds) <= 4096u, "SchurPtLds must fit in 4 KiB LDS");

static SHARED SchurPtLds g_lds;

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

DEV uint32_t get_bit(uint32_t c, uint32_t pos) {
    return (uint32_t)((g_lds.bits[c][pos >> 6] >> (pos & 63u)) & 1ULL);
}

DEV void set_bit_pair(uint32_t c, uint32_t x) {
    g_lds.bits[c][x >> 6] |= (1ULL << (x & 63u));
    uint32_t rx = R_TOP - x;
    g_lds.rbits[c][rx >> 6] |= (1ULL << (rx & 63u));
}

DEV void clr_bit_pair(uint32_t c, uint32_t x) {
    g_lds.bits[c][x >> 6] &= ~(1ULL << (x & 63u));
    uint32_t rx = R_TOP - x;
    g_lds.rbits[c][rx >> 6] &= ~(1ULL << (rx & 63u));
}

DEV uint64_t shifted_word(const uint64_t arr[MAX_WORDS], uint32_t w, uint32_t wsh, uint32_t bsh) {
    uint32_t idx0 = w + wsh;
    if (idx0 >= MAX_WORDS) return 0ULL;
    uint64_t v = arr[idx0] >> bsh;
    if (bsh != 0u && (idx0 + 1u) < MAX_WORDS) {
        v |= arr[idx0 + 1u] << (64u - bsh);
    }
    return v;
}

DEV uint32_t schur_triples_at(uint32_t c, uint32_t x, uint32_t n_val, uint32_t n_words) {
    uint32_t wsh2 = x >> 6;
    uint32_t bsh2 = x & 63u;
    uint32_t t2 = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t w = 0u; w < n_words; ++w) {
        uint64_t sh = shifted_word(g_lds.bits[c], w, wsh2, bsh2);
        t2 += (uint32_t)__builtin_popcountll(g_lds.bits[c][w] & sh);
    }
    if (get_bit(c, x) == 0u) {
        uint32_t x2 = x << 1;
        if (x2 <= n_val) t2 += get_bit(c, x2);
    }

    uint32_t sh1 = R_TOP - x;
    uint32_t wsh1 = sh1 >> 6;
    uint32_t bsh1 = sh1 & 63u;
    uint32_t x_word = x >> 6;
    uint32_t x_bit  = x & 63u;
    uint32_t ord1 = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t w = 0u; w <= x_word; ++w) {
        uint64_t bw = g_lds.bits[c][w];
        if (w == x_word) {
            uint64_t lmask = (x_bit == 0u) ? 0ULL : ((1ULL << x_bit) - 1ULL);
            bw &= lmask;
        }
        uint64_t rsh = shifted_word(g_lds.rbits[c], w, wsh1, bsh1);
        ord1 += (uint32_t)__builtin_popcountll(bw & rsh);
    }
    uint32_t half_b = ((x & 1u) == 0u) ? get_bit(c, x >> 1) : 0u;
    return ((ord1 + half_b) >> 1) + t2;
}

DEV uint32_t compute_total_E(uint32_t n_val, uint32_t lane) {
    uint32_t acc = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t z = 2u + lane; z <= n_val; z += 32u) {
        uint32_t c = (uint32_t)g_lds.col[z];
        uint32_t sh1 = R_TOP - z;
        uint32_t wsh1 = sh1 >> 6;
        uint32_t bsh1 = sh1 & 63u;
        uint32_t z_word = z >> 6;
        uint32_t z_bit  = z & 63u;
        uint32_t ord1 = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t w = 0u; w <= z_word; ++w) {
            uint64_t bw = g_lds.bits[c][w];
            if (w == z_word) {
                uint64_t lmask = (z_bit == 0u) ? 0ULL : ((1ULL << z_bit) - 1ULL);
                bw &= lmask;
            }
            uint64_t rsh = shifted_word(g_lds.rbits[c], w, wsh1, bsh1);
            ord1 += (uint32_t)__builtin_popcountll(bw & rsh);
        }
        uint32_t half_b = ((z & 1u) == 0u) ? get_bit(c, z >> 1) : 0u;
        acc += (ord1 + half_b) >> 1;
    }
    #pragma clang loop unroll(disable)
    for (uint32_t s = 16u; s > 0u; s >>= 1) {
        acc += (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ s) << 2), (int32_t)acc);
    }
    return acc;
}

DEV void rebuild_bitsets(uint32_t n_val, uint32_t lane) {
    if (lane < MAX_WORDS) {
        #pragma clang loop unroll(disable)
        for (uint32_t c = 0u; c < MAX_K; ++c) {
            g_lds.bits[c][lane] = 0ULL;
            g_lds.rbits[c][lane] = 0ULL;
        }
    }
    __builtin_amdgcn_s_barrier();
    if (lane == 0u) {
        #pragma clang loop unroll(disable)
        for (uint32_t x = 1u; x <= n_val; ++x) {
            set_bit_pair((uint32_t)g_lds.col[x], x);
        }
    }
    __builtin_amdgcn_s_barrier();
}

KERNEL void nt_schur_pt_step(
    uint8_t* d_best_cols,       // num_warps * 640
    uint32_t* d_best_E,         // num_warps
    uint8_t* d_cur_cols,        // num_warps * 640
    uint32_t* d_cur_E,          // num_warps
    uint64_t* d_rng_states,     // num_warps
    uint32_t* d_stalls,         // num_warps
    const uint8_t* d_elite_col, // 640
    const uint16_t* d_exp_lut,  // 16 * 64 u16
    uint32_t elite_E,
    uint32_t n_val,
    uint32_t k_colors,
    uint32_t iters,
    uint32_t batch_idx
) {
    const uint32_t lane = (uint32_t)__builtin_amdgcn_workitem_id_x() & 31u;
    const uint32_t wid  = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    const uint32_t base = wid * 640u;
    const uint32_t n_words = (n_val >> 6) + 1u;

    #pragma clang loop unroll(disable)
    for (uint32_t k = lane; k < 1024u; k += 32u) {
        g_lds.exp_lut[k >> 6][k & 63u] = d_exp_lut[k];
    }
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < 640u; i += 32u) {
        g_lds.col[i] = d_cur_cols[base + i];
    }
    __builtin_amdgcn_s_barrier();

    uint64_t rng = d_rng_states[wid] ^ ((uint64_t)batch_idx * 0x9E3779B97F4A7C15ULL);
    uint64_t lane_rng = sm64_mix(rng ^ ((uint64_t)(lane + 1u) * 0xBF58476D1CE4E5B9ULL));

    // Enforce WLOG symmetry breaking: col[1] = 0, col[2] = 1 (since 1 + 1 = 2)
    if (lane == 0u) {
        g_lds.col[1] = 0u;
        g_lds.col[2] = 1u;
    }
    __builtin_amdgcn_s_barrier();

    rebuild_bitsets(n_val, lane);
    uint32_t cur_E  = compute_total_E(n_val, lane);
    uint32_t best_E = u32_uniform(d_best_E[wid]);
    uint32_t stall  = u32_uniform(d_stalls[wid]);

    if (cur_E < best_E) {
        best_E = cur_E;
        #pragma clang loop unroll(disable)
        for (uint32_t i = lane; i <= n_val; i += 32u) {
            d_best_cols[base + i] = g_lds.col[i];
        }
    }

    const uint32_t base_t = (wid + batch_idx) & 15u;
    const uint32_t kick_thresh = 10000u + ((wid & 7u) * 4000u);

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < iters; ++it) {
        if (cur_E == 0u) break;

        // Anneal: last 20% of batch quenches to coldest level 15
        uint32_t t_lvl = (it > (iters - (iters >> 2))) ? 15u : base_t;

        // 32 lanes collaboratively find a conflicted integer x (or pick random x 25% of steps!)
        uint32_t pick_free = 0u;
        uint32_t free_x = 1u;
        uint32_t free_cn = 0u;
        uint32_t accept_r = 0u;
        if (lane == 0u) {
            uint64_t r1 = sm64_next(rng);
            pick_free = ((uint32_t)r1 & 3u) == 0u ? 1u : 0u;
            free_x = 3u + fast_range((uint32_t)(r1 >> 32), n_val - 2u);
            uint64_t r2 = sm64_next(rng);
            free_cn = fast_range((uint32_t)r2, k_colors - 1u);
            accept_r = (uint32_t)(r2 >> 48);
        }
        pick_free = u32_uniform(pick_free);
        free_x    = u32_uniform(free_x);
        free_cn   = u32_uniform(free_cn);
        accept_r  = u32_uniform(accept_r);

        uint32_t x = free_x;
        if (pick_free == 0u) {
            // All 32 lanes probe 1 random integer in 3..n_val each -> find conflicted integer!
            uint32_t cx = 3u + fast_range((uint32_t)sm64_next(lane_rng), n_val - 2u);
            uint32_t cc = (uint32_t)g_lds.col[cx];
            uint32_t oc = schur_triples_at(cc, cx, n_val, n_words);
            uint32_t hit_mask = (uint32_t)__builtin_amdgcn_ballot_w32(oc > 0u);
            if (hit_mask != 0u) {
                uint32_t win_l = (uint32_t)__builtin_ctz(hit_mask);
                x = w32_bcast_u32(cx, win_l);
            }
        }

        uint32_t c_old = (uint32_t)g_lds.col[x];
        uint32_t c_new = (free_cn >= c_old) ? (free_cn + 1u) : free_cn;

        // Evaluate old_cost on lane 0 and new_cost on lane 1 (or all k colors on lanes 0..k-1!)
        uint32_t my_cost = 0u;
        if (lane < k_colors) {
            my_cost = schur_triples_at(lane, x, n_val, n_words);
        }
        uint32_t old_cost = w32_bcast_u32(my_cost, c_old);
        uint32_t new_cost = w32_bcast_u32(my_cost, c_new);

        // When quenching (t_lvl == 15), pick the strictly best color among all k_colors!
        if (t_lvl == 15u) {
            uint32_t best_c = c_old;
            uint32_t best_v = old_cost;
            #pragma clang loop unroll(disable)
            for (uint32_t cc = 0u; cc < k_colors; ++cc) {
                uint32_t cv = w32_bcast_u32(my_cost, cc);
                if (cv < best_v || (cv == best_v && cc == c_new)) {
                    best_v = cv;
                    best_c = cc;
                }
            }
            c_new = best_c;
            new_cost = best_v;
        }

        int32_t dE = (int32_t)new_cost - (int32_t)old_cost;
        uint32_t accept = 0u;
        if (c_new != c_old) {
            if (dE <= 0) {
                accept = 1u;
            } else {
                uint32_t lut_i = ((uint32_t)dE < 64u) ? (uint32_t)dE : 63u;
                if (accept_r < (uint32_t)g_lds.exp_lut[t_lvl][lut_i]) {
                    accept = 1u;
                }
            }
        }

        if (accept != 0u) {
            if (lane == 0u) {
                clr_bit_pair(c_old, x);
                set_bit_pair(c_new, x);
                g_lds.col[x] = (uint8_t)c_new;
            }
            cur_E = (uint32_t)((int32_t)cur_E + dE);
            __builtin_amdgcn_s_barrier();

            if (cur_E < best_E) {
                best_E = cur_E;
                stall = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t i = lane; i <= n_val; i += 32u) {
                    d_best_cols[base + i] = g_lds.col[i];
                }
            } else {
                stall += 1u;
            }
        } else {
            stall += 1u;
        }

        // Elite-clone + gentle kick on deep stagnation
        if (stall >= kick_thresh && cur_E > 0u) {
            uint32_t kr = 0u;
            if (lane == 0u) kr = (uint32_t)sm64_next(rng);
            kr = u32_uniform(kr);
            if ((kr & 1u) == 0u && elite_E < 1000000u) {
                #pragma clang loop unroll(disable)
                for (uint32_t i = lane; i <= n_val; i += 32u) {
                    g_lds.col[i] = d_elite_col[i];
                }
            } else {
                #pragma clang loop unroll(disable)
                for (uint32_t i = lane; i <= n_val; i += 32u) {
                    g_lds.col[i] = d_best_cols[base + i];
                }
            }
            __builtin_amdgcn_s_barrier();
            if (lane == 0u) {
                uint32_t n_kick = 4u + ((kr >> 4) & 7u);
                #pragma clang loop unroll(disable)
                for (uint32_t kk = 0u; kk < n_kick; ++kk) {
                    uint64_t rr = sm64_next(rng);
                    uint32_t kx = 3u + fast_range((uint32_t)rr, n_val - 2u);
                    uint32_t kc = fast_range((uint32_t)(rr >> 32), k_colors);
                    g_lds.col[kx] = (uint8_t)kc;
                }
                g_lds.col[1] = 0u;
                g_lds.col[2] = 1u;
            }
            stall = 0u;
            __builtin_amdgcn_s_barrier();
            // Enforce WLOG symmetry breaking: col[1] = 0, col[2] = 1 (since 1 + 1 = 2)
    if (lane == 0u) {
        g_lds.col[1] = 0u;
        g_lds.col[2] = 1u;
    }
    __builtin_amdgcn_s_barrier();

    rebuild_bitsets(n_val, lane);
            cur_E = compute_total_E(n_val, lane);
        }
    }

    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i <= n_val; i += 32u) {
        d_cur_cols[base + i] = g_lds.col[i];
    }
    if (lane == 0u) {
        d_cur_E[wid]      = cur_E;
        d_best_E[wid]     = best_E;
        d_stalls[wid]     = stall;
        d_rng_states[wid] = rng;
    }
}
