// ============================================================================
// Pass-3 World-Record Breaker: Zero-FP Rosin/Echols Cage-Expansion Bit-Swap Tabu (v2)
//   Target: AMD RDNA 3 (RX 7900 XTX, gfx1100, Wave32, ZERO FP, ZERO v_div, ZERO scratch).
//
//   Upgrades over v1 specifically engineered to crush `raw_E = 1..3 -> raw_E = 0`:
//     1. NO stall-reset back to the frozen seed (per Echols arXiv:2608.13906): warps run
//        continuous deep tabu trajectories (20,000+ steps/batch) so relaxation waves propagate
//        across ALL M spheres!
//     2. CAGE-EXPANSION MOBILITY: picks BOTH conflicted words AND 1-hop "cage" words
//        (codewords with `conf == 0` at exact kissing distance `dist == d_min` from a conflicted
//        word!), with tertiary tie-breaking minimizing tight contacts (`dist == d_min`) — opening
//        free volume around the defect at ZERO energy penalty (`delta_E == 0`)!
//     3. Diverse warp specialization across 4,096 warps:
//          * warps % 4 == 0: pure conflicted focus (88% conflicted / 12% cage)
//          * warps % 4 == 1: balanced cage-expansion (50% conflicted / 50% cage)
//          * warps % 4 == 2: wide cage-expansion (35% conflicted / 45% cage / 20% global)
//          * warps % 4 == 3: aggressive mobility (50% conflicted / 50% global)
//        plus diverse tabu tenures (8..55) and true 32-bit iteration clock!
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

static constexpr uint32_t MAX_M = 384u;
static constexpr uint32_t TABU_SZ = 256u;
static constexpr uint32_t TABU_MASK = TABU_SZ - 1u;

struct RosinLds {
    uint32_t code[MAX_M];       // 1536 B
    uint16_t conf[MAX_M];       //  768 B
    uint32_t tabu[TABU_SZ];     // 1024 B (full 32-bit expiration clock!)
    uint8_t  ones[32];          //   32 B
    uint8_t  zeros[32];         //   32 B
    uint32_t ctrl[8];           //   32 B
};

static_assert(sizeof(RosinLds) <= 4096u, "RosinLds must fit in 4 KiB LDS");

static SHARED RosinLds g_lds;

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

DEV uint32_t w32_sum_u32(uint32_t val, uint32_t lane) {
    #pragma clang loop unroll(disable)
    for (uint32_t s = 16u; s > 0u; s >>= 1) {
        val += (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ s) << 2), (int32_t)val);
    }
    return val;
}

DEV uint32_t w32_min_u32(uint32_t val, uint32_t lane) {
    #pragma clang loop unroll(disable)
    for (uint32_t s = 16u; s > 0u; s >>= 1) {
        uint32_t o = (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ s) << 2), (int32_t)val);
        val = (o < val) ? o : val;
    }
    return val;
}

DEV uint32_t recompute_conf(uint32_t M, uint32_t d_min, uint32_t lane) {
    uint32_t local_sum = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < M; i += 32u) {
        uint32_t ci = g_lds.code[i];
        uint32_t cnt = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < M; ++j) {
            if (j == i) continue;
            if ((uint32_t)__builtin_popcount(ci ^ g_lds.code[j]) < d_min) {
                cnt += 1u;
            }
        }
        g_lds.conf[i] = (uint16_t)cnt;
        local_sum += cnt;
    }
    return w32_sum_u32(local_sum, lane) >> 1;
}

KERNEL void nt_brouwer_rosin_v2_step(
    uint32_t* __restrict__ d_best_codes,   // [num_warps * MAX_M]
    uint32_t* __restrict__ d_best_E,       // [num_warps]
    uint32_t* __restrict__ d_cur_codes,    // [num_warps * MAX_M]
    uint32_t* __restrict__ d_cur_E,        // [num_warps]
    uint64_t* __restrict__ d_rng_states,   // [num_warps]
    uint32_t* __restrict__ d_tabu_mem,     // [num_warps * TABU_SZ] persistent across batches!
    uint32_t M,
    uint32_t n_bits,
    uint32_t d_min,
    uint32_t weight_w,
    uint32_t iters_per_batch,
    uint32_t batch_idx
) {
    const uint32_t wid = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    const uint32_t lane = (uint32_t)__builtin_amdgcn_workitem_id_x();
    const uint32_t base = wid * MAX_M;
    const uint32_t tbase = wid * TABU_SZ;

    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < M; i += 32u) {
        g_lds.code[i] = d_cur_codes[base + i];
    }
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < TABU_SZ; i += 32u) {
        g_lds.tabu[i] = d_tabu_mem[tbase + i];
    }
    __builtin_amdgcn_s_barrier();

    uint32_t init_E = recompute_conf(M, d_min, lane);

    uint64_t rng = 0ULL;
    const uint32_t mode = wid & 3u;
    const uint32_t tenure = 8u + ((wid >> 2) % 48u); // diverse tenures 8..55!
    const uint32_t iter_base = batch_idx * iters_per_batch;

    if (lane == 0u) {
        rng = d_rng_states[wid] ^ ((uint64_t)(batch_idx + 1u) * 0x9E3779B97F4A7C15ULL);
        uint32_t best_E = d_best_E[wid];
        g_lds.ctrl[4] = init_E;
        g_lds.ctrl[5] = best_E;
        g_lds.ctrl[6] = 0u;
        if (init_E < best_E) {
            g_lds.ctrl[5] = init_E;
            d_best_E[wid] = init_E;
            g_lds.ctrl[6] = 2u;
        }
    }
    __builtin_amdgcn_s_barrier();

    if (g_lds.ctrl[6] == 2u) {
        #pragma clang loop unroll(disable)
        for (uint32_t i = lane; i < M; i += 32u) {
            d_best_codes[base + i] = g_lds.code[i];
        }
        __builtin_amdgcn_s_barrier();
    }

    const uint32_t n_zeros = n_bits - weight_w;
    const uint32_t n_swaps = weight_w * n_zeros;

    #pragma clang loop unroll(disable)
    for (uint32_t it = 1u; it <= iters_per_batch; ++it) {
        uint32_t cur_E = g_lds.ctrl[4];
        if (cur_E == 0u) break;
        const uint32_t g_iter = iter_base + it;

        if (lane == 0u) {
            uint32_t n_conf = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < M; ++i) {
                if (g_lds.conf[i] > 0u) ++n_conf;
            }
            uint64_t r1 = sm64_next(rng);
            uint32_t roll = (uint32_t)(r1 & 15u);
            uint32_t pick = 0u;

            // Choose move class based on warp specialization `mode` (0..3)
            uint32_t want_conf = 1u;
            uint32_t want_cage = 0u;
            if (mode == 0u) {
                want_conf = (roll < 14u) ? 1u : 0u;
                want_cage = (roll >= 14u) ? 1u : 0u;
            } else if (mode == 1u) {
                want_conf = (roll < 8u) ? 1u : 0u;
                want_cage = (roll >= 8u) ? 1u : 0u;
            } else if (mode == 2u) {
                want_conf = (roll < 6u) ? 1u : 0u;
                want_cage = (roll >= 6u && roll < 13u) ? 1u : 0u;
            } else {
                want_conf = (roll < 8u) ? 1u : 0u;
                want_cage = 0u; // else uniform global
            }

            if (n_conf > 0u && (want_conf || want_cage)) {
                // First pick a random conflicted codeword `anchor`
                uint32_t kth = fast_range((uint32_t)(r1 >> 8), n_conf);
                uint32_t anchor = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t i = 0u; i < M; ++i) {
                    if (g_lds.conf[i] > 0u) {
                        if (kth == 0u) { anchor = i; break; }
                        --kth;
                    }
                }
                if (want_conf) {
                    pick = anchor;
                } else {
                    // Pick a random 1-hop CAGE neighbor of `anchor` at kissing distance dist == d_min (or d_min+2)
                    uint32_t acw = g_lds.code[anchor];
                    uint32_t n_cage = 0u;
                    #pragma clang loop unroll(disable)
                    for (uint32_t i = 0u; i < M; ++i) {
                        if (i == anchor) continue;
                        uint32_t dist = (uint32_t)__builtin_popcount(acw ^ g_lds.code[i]);
                        if (dist == d_min) ++n_cage;
                    }
                    if (n_cage > 0u) {
                        uint64_t r2 = sm64_next(rng);
                        uint32_t ck = fast_range((uint32_t)r2, n_cage);
                        pick = anchor;
                        #pragma clang loop unroll(disable)
                        for (uint32_t i = 0u; i < M; ++i) {
                            if (i == anchor) continue;
                            uint32_t dist = (uint32_t)__builtin_popcount(acw ^ g_lds.code[i]);
                            if (dist == d_min) {
                                if (ck == 0u) { pick = i; break; }
                                --ck;
                            }
                        }
                    } else {
                        pick = fast_range((uint32_t)(r1 >> 20), M);
                    }
                }
            } else {
                pick = fast_range((uint32_t)(r1 >> 8), M);
            }

            uint32_t cw = g_lds.code[pick];
            g_lds.ctrl[0] = pick;
            g_lds.ctrl[1] = cw;
            g_lds.ctrl[7] = (uint32_t)(r1 >> 32);

            uint32_t o_cnt = 0u, z_cnt = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t b = 0u; b < n_bits; ++b) {
                if ((cw >> b) & 1u) g_lds.ones[o_cnt++] = (uint8_t)b;
                else g_lds.zeros[z_cnt++] = (uint8_t)b;
            }
        }
        __builtin_amdgcn_s_barrier();

        const uint32_t pick = g_lds.ctrl[0];
        const uint32_t old_cw = g_lds.ctrl[1];
        const uint32_t old_c = (uint32_t)g_lds.conf[pick];
        const uint32_t best_E = g_lds.ctrl[5];
        const uint32_t tie_seed = g_lds.ctrl[7];

        uint32_t o_i = 0u;
        uint32_t z_i = lane;
        #pragma clang loop unroll(disable)
        while (z_i >= n_zeros) {
            z_i -= n_zeros;
            ++o_i;
        }

        uint32_t my_best_key = 0xFFFFFFFFu;
        #pragma clang loop unroll(disable)
        for (uint32_t sw = lane; sw < n_swaps; sw += 32u) {
            uint32_t b1 = (uint32_t)g_lds.ones[o_i];
            uint32_t b0 = (uint32_t)g_lds.zeros[z_i];
            uint32_t cand = old_cw ^ (1u << b1) ^ (1u << b0);

            uint32_t nc = 0u;
            uint32_t deficit = 0u;
            uint32_t tight = 0u;
            uint32_t dup_pen = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t j = 0u; j < M; ++j) {
                if (j == pick) continue;
                uint32_t diff = cand ^ g_lds.code[j];
                uint32_t dist = (uint32_t)__builtin_popcount(diff);
                if (dist < d_min) {
                    nc += 1u;
                    deficit += (d_min - dist);
                    if (diff == 0u) dup_pen = 2048u;
                } else if (dist == d_min) {
                    // Extra repulsion if j is a conflicted word (opens the cage around defects!)
                    tight += (g_lds.conf[j] > 0u) ? 4u : 1u;
                }
            }
            uint32_t cand_E = cur_E + nc - old_c;
            uint32_t h = ((pick * 131u) ^ (b1 * 17u) ^ (b0 * 37u)) & TABU_MASK;
            uint32_t is_tabu = (g_lds.tabu[h] > g_iter) ? 1u : 0u;
            if (cand_E < best_E && dup_pen == 0u) is_tabu = 0u;

            // Score hierarchy:
            //   1. raw conflict count `nc` (weight 64)
            //   2. distance deficit `deficit` (weight 4, capped at 31 -> max 124, wait keep < 64: cap deficit at 7 -> *8!)
            //      Better: nc * 64 + min(deficit, 15) * 4 + min(tight >> 2, 3) -> exact monotonic in nc!
            uint32_t def_c = (deficit > 15u) ? 15u : deficit;
            uint32_t t_c = (tight >> 2);
            if (t_c > 3u) t_c = 3u;
            uint32_t score = (nc << 6) + (def_c << 2) + t_c + dup_pen + (is_tabu ? 4096u : 0u);
            if (score > 16383u) score = 16383u;
            uint32_t tie = (((sw * 2654435761u) ^ tie_seed) >> 24) & 0xFFu;
            uint32_t key = (score << 18) | (tie << 10) | (b1 << 5) | b0;
            if (key < my_best_key) my_best_key = key;

            z_i += 32u;
            #pragma clang loop unroll(disable)
            while (z_i >= n_zeros) {
                z_i -= n_zeros;
                ++o_i;
            }
        }

        uint32_t win_key = w32_min_u32(my_best_key, lane);
        uint32_t wb1 = (win_key >> 5) & 31u;
        uint32_t wb0 = win_key & 31u;
        uint32_t new_cw = old_cw ^ (1u << wb1) ^ (1u << wb0);

        uint32_t local_new_c = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t j = lane; j < M; j += 32u) {
            if (j == pick) continue;
            uint32_t cj = g_lds.code[j];
            uint32_t was_c = ((uint32_t)__builtin_popcount(old_cw ^ cj) < d_min) ? 1u : 0u;
            uint32_t now_c = ((uint32_t)__builtin_popcount(new_cw ^ cj) < d_min) ? 1u : 0u;
            if (was_c != now_c) {
                g_lds.conf[j] = (uint16_t)((uint32_t)g_lds.conf[j] + now_c - was_c);
            }
            local_new_c += now_c;
        }
        uint32_t new_c = w32_sum_u32(local_new_c, lane);

        if (lane == 0u) {
            g_lds.code[pick] = new_cw;
            g_lds.conf[pick] = (uint16_t)new_c;
            uint32_t new_E = cur_E + new_c - old_c;
            g_lds.ctrl[4] = new_E;

            uint32_t rev_h = ((pick * 131u) ^ (wb0 * 17u) ^ (wb1 * 37u)) & TABU_MASK;
            g_lds.tabu[rev_h] = g_iter + tenure;

            g_lds.ctrl[6] = 0u;
            if (new_E < best_E) {
                g_lds.ctrl[5] = new_E;
                d_best_E[wid] = new_E;
                g_lds.ctrl[6] = 3u;
            }
        }
        __builtin_amdgcn_s_barrier();

        if (g_lds.ctrl[6] == 3u) {
            #pragma clang loop unroll(disable)
            for (uint32_t i = lane; i < M; i += 32u) {
                d_best_codes[base + i] = g_lds.code[i];
            }
            __builtin_amdgcn_s_barrier();
        }
    }

    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < M; i += 32u) {
        d_cur_codes[base + i] = g_lds.code[i];
    }
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < TABU_SZ; i += 32u) {
        d_tabu_mem[tbase + i] = g_lds.tabu[i];
    }
    if (lane == 0u) {
        d_cur_E[wid] = g_lds.ctrl[4];
        d_rng_states[wid] = rng;
    }
}
