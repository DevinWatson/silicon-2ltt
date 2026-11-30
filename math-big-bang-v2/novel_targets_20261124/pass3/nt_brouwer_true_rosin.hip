// ============================================================================
// Pass-3 TRUE GLOBAL-BEST ROSIN (2019) / ECHOLS (Aug 2026) GPU Bit-Swap Tabu Kernel
//   Target: AMD RDNA 3 (RX 7900 XTX, gfx1100, Wave32, ZERO FP, ZERO v_div, ZERO scratch).
//
//   Mathematical breakthrough (`d_new = d_old + 2*(C[j]_{b1} - C[j]_{b0})`):
//     * For EVERY codeword i in 0..M-1, ONLY neighbors j with `d_old <= d_min` can change
//       the distance-deficit penalty `P = sum_{u<v} max(0, d_min - d_H(u, v))` under a
//       single 1<->0 bit-swap of C[i]!
//     * Each Wave32 warp cooperatively gathers the short `d_old <= d_min` neighbor list
//       for each codeword i, evaluates ALL `w*(n-w)` swaps against ONLY those near neighbors,
//       and selects the **TRUE GLOBAL-BEST NON-TABU BIT-SWAP ACROSS ALL M CODEWORDS**!
//     * Zero restarts (per Echols arXiv:2608.13906), persistent per-codeword + per-move
//       tabu clock across batches, exact distance-deficit objective `P` + aspiration!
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
static constexpr uint32_t TABU_SZ = 512u;
static constexpr uint32_t TABU_MASK = TABU_SZ - 1u;

struct GlobalRosinLds {
    uint32_t code[MAX_M];       // 1536 B
    uint32_t near_cw[MAX_M];    // 1536 B (worst-case all M neighbors!)
    uint8_t  near_d[MAX_M];     //  384 B
    uint32_t tabu[TABU_SZ];     // 2048 B (persistent hashed reverse-move tabu clock)
    uint8_t  ones[32];          //   32 B
    uint8_t  zeros[32];         //   32 B
    uint32_t ctrl[12];          //   48 B
};

static_assert(sizeof(GlobalRosinLds) <= 8192u, "GlobalRosinLds fits cleanly in 8 KiB LDS");

static SHARED GlobalRosinLds g_lds;

DEV uint64_t sm64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

DEV uint64_t sm64_next(uint64_t& st) {
    st += 0x9E3779B97F4A7C15ULL;
    return sm64_mix(st);
}

DEV uint32_t w32_sum_u32(uint32_t val, uint32_t lane) {
    #pragma clang loop unroll(disable)
    for (uint32_t s = 16u; s > 0u; s >>= 1) {
        val += (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ s) << 2), (int32_t)val);
    }
    return val;
}

DEV uint64_t w32_min_u64(uint64_t val, uint32_t lane) {
    #pragma clang loop unroll(disable)
    for (uint32_t s = 16u; s > 0u; s >>= 1) {
        uint32_t lo = (uint32_t)val;
        uint32_t hi = (uint32_t)(val >> 32);
        uint32_t olo = (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ s) << 2), (int32_t)lo);
        uint32_t ohi = (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ s) << 2), (int32_t)hi);
        uint64_t o = ((uint64_t)ohi << 32) | (uint64_t)olo;
        if (o < val) val = o;
    }
    return val;
}

DEV void recompute_exact_energy(uint32_t M, uint32_t d_min, uint32_t lane, uint32_t& out_raw, uint32_t& out_pen) {
    uint32_t r_acc = 0u;
    uint32_t p_acc = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < M; i += 32u) {
        uint32_t ci = g_lds.code[i];
        #pragma clang loop unroll(disable)
        for (uint32_t j = i + 1u; j < M; ++j) {
            uint32_t dist = (uint32_t)__builtin_popcount(ci ^ g_lds.code[j]);
            if (dist < d_min) {
                r_acc += 1u;
                p_acc += (d_min - dist);
            }
        }
    }
    out_raw = w32_sum_u32(r_acc, lane);
    out_pen = w32_sum_u32(p_acc, lane);
}

KERNEL void nt_brouwer_true_rosin_step(
    uint32_t* __restrict__ d_best_codes,   // [num_warps * MAX_M]
    uint32_t* __restrict__ d_best_E,       // [num_warps] (exact raw_E!)
    uint32_t* __restrict__ d_cur_codes,    // [num_warps * MAX_M]
    uint32_t* __restrict__ d_cur_E,        // [num_warps]
    uint64_t* __restrict__ d_rng_states,   // [num_warps]
    uint32_t* __restrict__ d_tabu_mem,     // [num_warps * TABU_SZ]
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

    uint32_t init_raw = 0u, init_pen = 0u;
    recompute_exact_energy(M, d_min, lane, init_raw, init_pen);

    uint64_t rng = 0ULL;
    // Diverse Rosin tabu tenures across warps: 10..73 (matches Rosin 2019 ~ 10..60!)
    const uint32_t tenure = 10u + (wid & 63u);
    const uint32_t iter_base = batch_idx * iters_per_batch;

    if (lane == 0u) {
        rng = d_rng_states[wid] ^ ((uint64_t)(batch_idx + 1u) * 0x9E3779B97F4A7C15ULL);
        uint32_t best_E = d_best_E[wid];
        g_lds.ctrl[0] = init_raw;
        g_lds.ctrl[1] = init_pen;
        g_lds.ctrl[2] = best_E;
        g_lds.ctrl[3] = init_pen; // best_pen seen in this trajectory
        g_lds.ctrl[4] = 0u;
        if (init_raw < best_E) {
            g_lds.ctrl[2] = init_raw;
            d_best_E[wid] = init_raw;
            g_lds.ctrl[4] = 2u;
        }
    }
    __builtin_amdgcn_s_barrier();

    if (g_lds.ctrl[4] == 2u) {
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
        uint32_t cur_raw = g_lds.ctrl[0];
        if (cur_raw == 0u) break;
        const uint32_t cur_pen = g_lds.ctrl[1];
        const uint32_t best_pen = g_lds.ctrl[3];
        const uint32_t g_iter = iter_base + it;

        uint32_t tie_seed = 0u;
        if (lane == 0u) {
            tie_seed = (uint32_t)(sm64_next(rng) >> 32);
            g_lds.ctrl[5] = tie_seed;
        }
        __builtin_amdgcn_s_barrier();
        tie_seed = g_lds.ctrl[5];

        // TRUE GLOBAL-BEST ROSIN SCAN OVER ALL M CODEWORDS!
        // Pack 64-bit key:
        //   [63:48] = biased_delta_pen (u16, bias 32768, +16384 if tabu, +8192 if dup)
        //   [47:32] = tie_breaker (u16, randomized per (i, sw)!)
        //   [31:16] = i (u16)
        //   [15:8]  = b1 (u8)
        //   [7:0]   = b0 (u8)
        uint64_t my_best_key = 0xFFFFFFFFFFFFFFFFULL;

        #pragma clang loop unroll(disable)
        for (uint32_t i = 0u; i < M; ++i) {
            const uint32_t ci = g_lds.code[i];

            // Gather ALL neighbors j != i with d_old <= d_min into LDS!
            if (lane == 0u) {
                g_lds.ctrl[6] = 0u; // n_near
                uint32_t oc = 0u, zc = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t b = 0u; b < n_bits; ++b) {
                    if ((ci >> b) & 1u) g_lds.ones[oc++] = (uint8_t)b;
                    else g_lds.zeros[zc++] = (uint8_t)b;
                }
            }
            __builtin_amdgcn_s_barrier();

            // Cooperative gather via wave ballot (ZERO atomics needed!)
            #pragma clang loop unroll(disable)
            for (uint32_t jbase = 0u; jbase < M; jbase += 32u) {
                uint32_t j = jbase + lane;
                uint32_t is_near = 0u;
                uint32_t cj = 0u;
                uint32_t dj = 255u;
                if (j < M && j != i) {
                    cj = g_lds.code[j];
                    dj = (uint32_t)__builtin_popcount(ci ^ cj);
                    if (dj <= d_min) is_near = 1u;
                }
                uint32_t mask = (uint32_t)__builtin_amdgcn_ballot_w32(is_near != 0u);
                if (mask != 0u) {
                    uint32_t base_off = g_lds.ctrl[6];
                    if (is_near) {
                        uint32_t prefix = (uint32_t)__builtin_popcount(mask & ((1u << lane) - 1u));
                        uint32_t pos = base_off + prefix;
                        g_lds.near_cw[pos] = cj;
                        g_lds.near_d[pos] = (uint8_t)dj;
                    }
                    if (lane == 0u) {
                        g_lds.ctrl[6] = base_off + (uint32_t)__builtin_popcount(mask);
                    }
                }
                __builtin_amdgcn_s_barrier();
            }

            const uint32_t n_near = g_lds.ctrl[6];

            // Evaluate ALL `n_swaps = weight_w * (n_bits - weight_w)` bit-swaps of C[i] against ONLY `n_near`!
            uint32_t o_i = 0u;
            uint32_t z_i = lane;
            #pragma clang loop unroll(disable)
            while (z_i >= n_zeros) {
                z_i -= n_zeros;
                ++o_i;
            }

            #pragma clang loop unroll(disable)
            for (uint32_t sw = lane; sw < n_swaps; sw += 32u) {
                uint32_t b1 = (uint32_t)g_lds.ones[o_i];
                uint32_t b0 = (uint32_t)g_lds.zeros[z_i];

                int32_t d_pen = 0;
                uint32_t dup_flag = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t k = 0u; k < n_near; ++k) {
                    uint32_t cj = g_lds.near_cw[k];
                    uint32_t dj = (uint32_t)g_lds.near_d[k];
                    uint32_t c_b1 = (cj >> b1) & 1u;
                    uint32_t c_b0 = (cj >> b0) & 1u;
                    if (c_b1 == c_b0) continue; // d_new == dj -> zero change!
                    if (c_b0 == 1u) {
                        // c_b1 == 0, c_b0 == 1 => d_new = dj - 2!
                        d_pen += 2;
                        if (dj <= 2u) dup_flag = 1u;
                    } else {
                        // c_b1 == 1, c_b0 == 0 => d_new = dj + 2!
                        if (dj < d_min) d_pen -= 2;
                    }
                }

                uint32_t h = ((i * 257u) ^ (b1 * 31u) ^ (b0 * 67u)) & TABU_MASK;
                uint32_t is_tabu = (g_lds.tabu[h] > g_iter) ? 1u : 0u;
                // Aspiration: override tabu if strictly improves best_pen seen so far!
                int32_t cand_pen = (int32_t)cur_pen + d_pen;
                if (dup_flag == 0u && cand_pen < (int32_t)best_pen) is_tabu = 0u;

                uint32_t score = (uint32_t)(d_pen + 1024) + (is_tabu ? 16384u : 0u) + (dup_flag ? 8192u : 0u);
                uint32_t tie = (((i * 2654435761u) ^ (sw * 2246822519u) ^ tie_seed) >> 16) & 0xFFFFu;
                uint64_t key = ((uint64_t)score << 48) | ((uint64_t)tie << 32) | ((uint64_t)i << 16) | ((uint64_t)b1 << 8) | (uint64_t)b0;
                if (key < my_best_key) my_best_key = key;

                z_i += 32u;
                #pragma clang loop unroll(disable)
                while (z_i >= n_zeros) {
                    z_i -= n_zeros;
                    ++o_i;
                }
            }
            __builtin_amdgcn_s_barrier();
        }

        // Global Wave32 reduction to find the single winning swap (win_i, wb1, wb0) across ALL M codewords!
        uint64_t win_key = w32_min_u64(my_best_key, lane);
        uint32_t win_i = (uint32_t)((win_key >> 16) & 0xFFFFu);
        uint32_t wb1   = (uint32_t)((win_key >> 8) & 0xFFu);
        uint32_t wb0   = (uint32_t)(win_key & 0xFFu);

        uint32_t old_cw = g_lds.code[win_i];
        uint32_t new_cw = old_cw ^ (1u << wb1) ^ (1u << wb0);

        // Cooperatively compute EXACT delta_raw and delta_pen of applying (win_i, old_cw -> new_cw)!
        int32_t loc_dr = 0;
        int32_t loc_dp = 0;
        #pragma clang loop unroll(disable)
        for (uint32_t j = lane; j < M; j += 32u) {
            if (j == win_i) continue;
            uint32_t cj = g_lds.code[j];
            uint32_t d_old = (uint32_t)__builtin_popcount(old_cw ^ cj);
            uint32_t d_new = (uint32_t)__builtin_popcount(new_cw ^ cj);
            int32_t r_old = (d_old < d_min) ? 1 : 0;
            int32_t r_new = (d_new < d_min) ? 1 : 0;
            int32_t p_old = (d_old < d_min) ? (int32_t)(d_min - d_old) : 0;
            int32_t p_new = (d_new < d_min) ? (int32_t)(d_min - d_new) : 0;
            loc_dr += (r_new - r_old);
            loc_dp += (p_new - p_old);
        }
        int32_t dr = (int32_t)w32_sum_u32((uint32_t)loc_dr, lane);
        int32_t dp = (int32_t)w32_sum_u32((uint32_t)loc_dp, lane);

        if (lane == 0u) {
            g_lds.code[win_i] = new_cw;
            uint32_t new_raw = (uint32_t)((int32_t)cur_raw + dr);
            uint32_t new_pen = (uint32_t)((int32_t)cur_pen + dp);
            g_lds.ctrl[0] = new_raw;
            g_lds.ctrl[1] = new_pen;

            // Mark reverse swap (win_i, wb0, wb1) tabu!
            uint32_t rev_h = ((win_i * 257u) ^ (wb0 * 31u) ^ (wb1 * 67u)) & TABU_MASK;
            g_lds.tabu[rev_h] = g_iter + tenure;

            if (new_pen < g_lds.ctrl[3]) g_lds.ctrl[3] = new_pen;
            g_lds.ctrl[4] = 0u;
            if (new_raw < g_lds.ctrl[2]) {
                g_lds.ctrl[2] = new_raw;
                d_best_E[wid] = new_raw;
                g_lds.ctrl[4] = 3u;
            }
        }
        __builtin_amdgcn_s_barrier();

        if (g_lds.ctrl[4] == 3u) {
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
        d_cur_E[wid] = g_lds.ctrl[0];
        d_rng_states[wid] = rng;
    }
}
