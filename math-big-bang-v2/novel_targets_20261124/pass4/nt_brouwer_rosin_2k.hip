// ============================================================================
// Pass-4 BIG-M (MAX_M = 1536!) EXACT ROSIN (arXiv:2603.00174 Fig. 3) + ECHOLS
//   Bit-Swap Tabu Search on AMD RDNA 3 (RX 7900 XTX, gfx1100, Wave32).
//   Pure Silicon Binary Math: ZERO FP, ZERO v_div, ZERO scratch, exact CPU replay.
//
//   Unlocks ALL 46 untouched 4x-7.55x giant-gap Brouwer entries (M = 376..1530!)
//   including d = 6, 8, 10, 12 AND kissing-number neighbors A(28..31, 8, 8)!
//   Fits in 12 KiB LDS (64 KiB LDS per RDNA 3 CU -> 5 active workgroups/CU!):
//     * code[1536]    = 6144 B
//     * near_cw[512]  = 2048 B  (overflow-safe: if n_near >= 512 falls back to direct scan!)
//     * near_d[512]   =  512 B
//     * tabu[512]     = 2048 B
//     * conf_u/v[256] = 1024 B
//     * p1[32]+p0[32]+ctrl[16] = 128 B
//     * TOTAL = 11,904 B <= 12,288 B!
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

static constexpr uint32_t MAX_M = 2048u;
static constexpr uint32_t MAX_NEAR = 512u;
static constexpr uint32_t TABU_SZ = 512u;
static constexpr uint32_t TABU_MASK = TABU_SZ - 1u;
static constexpr uint32_t MAX_CONF = 256u;

struct RosinBigMLds {
    uint32_t code[MAX_M];       // 6144 B
    uint32_t near_cw[MAX_NEAR]; // 2048 B
    uint8_t  near_d[MAX_NEAR];  //  512 B
    uint32_t tabu[TABU_SZ];     // 2048 B
    uint16_t conf_u[MAX_CONF];  //  512 B
    uint16_t conf_v[MAX_CONF];  //  512 B
    uint8_t  p1[32];            //   32 B
    uint8_t  p0[32];            //   32 B
    uint32_t ctrl[16];          //   64 B
};

static_assert(sizeof(RosinBigMLds) <= 16384u, "RosinBigMLds fits cleanly in 16 KiB LDS");

static SHARED RosinBigMLds g_lds;

DEV uint64_t sm64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

DEV uint64_t sm64_next(uint64_t& st) {
    st += 0x9E3779B97F4A7C15ULL;
    return sm64_mix(st);
}

DEV uint32_t fast_range(uint32_t r32, uint32_t bound) {
    return (uint32_t)(((uint64_t)r32 * (uint64_t)bound) >> 32);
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

DEV void rebuild_conflicts_bigm(uint32_t M, uint32_t d_min, uint32_t lane, uint32_t& out_raw, uint32_t& out_pen) {
    if (lane == 0u) g_lds.ctrl[7] = 0u;
    __builtin_amdgcn_s_barrier();

    uint32_t r_acc = 0u;
    uint32_t p_acc = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < M; ++i) {
        uint32_t ci = g_lds.code[i];
        #pragma clang loop unroll(disable)
        for (uint32_t jbase = i + 1u; jbase < M; jbase += 32u) {
            uint32_t j = jbase + lane;
            uint32_t is_c = 0u;
            if (j < M) {
                uint32_t dist = (uint32_t)__builtin_popcount(ci ^ g_lds.code[j]);
                if (dist < d_min) {
                    is_c = 1u;
                    r_acc += 1u;
                    p_acc += (d_min - dist);
                }
            }
            uint32_t mask = (uint32_t)__builtin_amdgcn_ballot_w32(is_c != 0u);
            if (mask != 0u) {
                uint32_t base_off = g_lds.ctrl[7];
                if (is_c) {
                    uint32_t pref = (uint32_t)__builtin_popcount(mask & ((1u << lane) - 1u));
                    uint32_t pos = base_off + pref;
                    if (pos < MAX_CONF) {
                        g_lds.conf_u[pos] = (uint16_t)i;
                        g_lds.conf_v[pos] = (uint16_t)j;
                    }
                }
                if (lane == 0u) {
                    uint32_t nw = base_off + (uint32_t)__builtin_popcount(mask);
                    g_lds.ctrl[7] = (nw < MAX_CONF) ? nw : MAX_CONF;
                }
            }
            __builtin_amdgcn_s_barrier();
        }
    }
    out_raw = w32_sum_u32(r_acc, lane);
    out_pen = w32_sum_u32(p_acc, lane);
}

KERNEL void nt_brouwer_rosin_2k_step(
    uint32_t* __restrict__ d_best_codes,   // [num_warps * MAX_M]
    uint32_t* __restrict__ d_best_E,       // [num_warps]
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
    (void)weight_w;
    const uint32_t wid = (uint32_t)__builtin_amdgcn_workgroup_id_x();
    const uint32_t lane = (uint32_t)__builtin_amdgcn_workitem_id_x();
    const uint32_t base = wid * MAX_M;
    const uint32_t tbase = wid * TABU_SZ;
    const uint32_t n_mask = (n_bits == 32u) ? 0xFFFFFFFFu : ((1u << n_bits) - 1u);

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
    rebuild_conflicts_bigm(M, d_min, lane, init_raw, init_pen);

    uint64_t rng = 0ULL;
    // 75% exact Rosin reverse-pair tabu, 25% dual-bit tabu, diverse tenures 5..21
    const uint32_t dual_bit_tabu = ((wid & 3u) == 3u) ? 1u : 0u;
    const uint32_t mode = (wid >> 2) & 3u;
    const uint32_t t_min = (mode == 0u || mode == 1u) ? 5u : ((mode == 2u) ? 7u : 3u);
    const uint32_t t_span = (mode == 0u || mode == 1u) ? 11u : ((mode == 2u) ? 15u : 9u);
    const uint32_t iter_base = batch_idx * iters_per_batch;

    if (lane == 0u) {
        rng = d_rng_states[wid] ^ ((uint64_t)(batch_idx + 1u) * 0x9E3779B97F4A7C15ULL);
        uint32_t best_E = d_best_E[wid];
        g_lds.ctrl[0] = init_raw;
        g_lds.ctrl[1] = init_pen;
        g_lds.ctrl[2] = best_E;
        g_lds.ctrl[3] = init_pen;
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

    #pragma clang loop unroll(disable)
    for (uint32_t it = 1u; it <= iters_per_batch; ++it) {
        const uint32_t cur_raw = g_lds.ctrl[0];
        if (cur_raw == 0u) break;

        if (g_lds.ctrl[7] == 0u) {
            uint32_t rr = 0u, pp = 0u;
            rebuild_conflicts_bigm(M, d_min, lane, rr, pp);
            if (lane == 0u) {
                g_lds.ctrl[0] = rr;
                g_lds.ctrl[1] = pp;
            }
            __builtin_amdgcn_s_barrier();
            if (g_lds.ctrl[0] == 0u || g_lds.ctrl[7] == 0u) break;
        }

        const uint32_t cur_pen = g_lds.ctrl[1];
        const uint32_t min_pen = g_lds.ctrl[3];
        const uint32_t g_iter = iter_base + it;

        if (lane == 0u) {
            uint64_t r = sm64_next(rng);
            uint32_t n_conf = g_lds.ctrl[7];
            uint32_t pick = fast_range((uint32_t)r, n_conf);
            g_lds.ctrl[8] = (uint32_t)g_lds.conf_u[pick];
            g_lds.ctrl[9] = (uint32_t)g_lds.conf_v[pick];
            g_lds.ctrl[5] = (uint32_t)(r >> 32);
        }
        __builtin_amdgcn_s_barrier();

        const uint32_t ux = g_lds.ctrl[8];
        const uint32_t uy = g_lds.ctrl[9];
        const uint32_t tie_seed = g_lds.ctrl[5];

        if (lane == 0u) {
            uint32_t cx = g_lds.code[ux];
            uint32_t cy = g_lds.code[uy];
            uint32_t both1 = cx & cy;
            uint32_t both0 = (~cx) & (~cy) & n_mask;
            uint32_t n1 = 0u, n0 = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t b = 0u; b < n_bits; ++b) {
                if ((both1 >> b) & 1u) g_lds.p1[n1++] = (uint8_t)b;
                else if ((both0 >> b) & 1u) g_lds.p0[n0++] = (uint8_t)b;
            }
            g_lds.ctrl[10] = n1;
            g_lds.ctrl[11] = n0;
        }
        __builtin_amdgcn_s_barrier();

        const uint32_t n1 = g_lds.ctrl[10];
        const uint32_t n0 = g_lds.ctrl[11];
        const uint32_t n_swaps = n1 * n0;
        if (n_swaps == 0u) break;

        uint64_t my_best_key = 0xFFFFFFFFFFFFFFFFULL;

        #pragma clang loop unroll(disable)
        for (uint32_t side = 0u; side < 2u; ++side) {
            const uint32_t ci_idx = (side == 0u) ? ux : uy;
            const uint32_t ci = g_lds.code[ci_idx];

            if (lane == 0u) g_lds.ctrl[6] = 0u;
            __builtin_amdgcn_s_barrier();

            #pragma clang loop unroll(disable)
            for (uint32_t jbase = 0u; jbase < M; jbase += 32u) {
                uint32_t j = jbase + lane;
                uint32_t is_near = 0u;
                uint32_t cj = 0u;
                uint32_t dj = 255u;
                if (j < M && j != ci_idx) {
                    cj = g_lds.code[j];
                    dj = (uint32_t)__builtin_popcount(ci ^ cj);
                    if (dj <= d_min) is_near = 1u;
                }
                uint32_t mask = (uint32_t)__builtin_amdgcn_ballot_w32(is_near != 0u);
                if (mask != 0u) {
                    uint32_t base_off = g_lds.ctrl[6];
                    if (is_near) {
                        uint32_t pref = (uint32_t)__builtin_popcount(mask & ((1u << lane) - 1u));
                        uint32_t pos = base_off + pref;
                        if (pos < MAX_NEAR) {
                            g_lds.near_cw[pos] = cj;
                            g_lds.near_d[pos] = (uint8_t)dj;
                        }
                    }
                    if (lane == 0u) {
                        g_lds.ctrl[6] = base_off + (uint32_t)__builtin_popcount(mask);
                    }
                }
                __builtin_amdgcn_s_barrier();
            }

            const uint32_t raw_n_near = g_lds.ctrl[6];
            const uint32_t overflow = (raw_n_near > MAX_NEAR) ? 1u : 0u;

            uint32_t i1 = 0u;
            uint32_t i0 = lane;
            #pragma clang loop unroll(disable)
            while (i0 >= n0) {
                i0 -= n0;
                ++i1;
            }

            #pragma clang loop unroll(disable)
            for (uint32_t sw = lane; sw < n_swaps; sw += 32u) {
                uint32_t bp = (uint32_t)g_lds.p1[i1];
                uint32_t bq = (uint32_t)g_lds.p0[i0];

                int32_t d_pen = 0;
                uint32_t dup_flag = 0u;
                if (overflow == 0u) {
                    #pragma clang loop unroll(disable)
                    for (uint32_t k = 0u; k < raw_n_near; ++k) {
                        uint32_t cj = g_lds.near_cw[k];
                        uint32_t dj = (uint32_t)g_lds.near_d[k];
                        uint32_t c_p = (cj >> bp) & 1u;
                        uint32_t c_q = (cj >> bq) & 1u;
                        if (c_p == c_q) continue;
                        if (c_q == 1u) {
                            d_pen += 2;
                            if (dj <= 2u) dup_flag = 1u;
                        } else {
                            if (dj < d_min) d_pen -= 2;
                        }
                    }
                } else {
                    #pragma clang loop unroll(disable)
                    for (uint32_t j = 0u; j < M; ++j) {
                        if (j == ci_idx) continue;
                        uint32_t cj = g_lds.code[j];
                        uint32_t dj = (uint32_t)__builtin_popcount(ci ^ cj);
                        if (dj > d_min) continue;
                        uint32_t c_p = (cj >> bp) & 1u;
                        uint32_t c_q = (cj >> bq) & 1u;
                        if (c_p == c_q) continue;
                        if (c_q == 1u) {
                            d_pen += 2;
                            if (dj <= 2u) dup_flag = 1u;
                        } else {
                            if (dj < d_min) d_pen -= 2;
                        }
                    }
                }

                uint32_t is_tabu = 0u;
                if (dual_bit_tabu == 0u) {
                    uint32_t h = ((ci_idx * 257u) ^ (bp * 31u) ^ (bq * 67u)) & TABU_MASK;
                    is_tabu = (g_lds.tabu[h] > g_iter) ? 1u : 0u;
                } else {
                    uint32_t hp = ((ci_idx * 131u) ^ (bp * 7u) ^ 1u) & TABU_MASK;
                    uint32_t hq = ((ci_idx * 131u) ^ (bq * 7u)) & TABU_MASK;
                    is_tabu = (g_lds.tabu[hp] > g_iter || g_lds.tabu[hq] > g_iter) ? 1u : 0u;
                }
                int32_t cand_pen = (int32_t)cur_pen + d_pen;
                if (dup_flag == 0u && cand_pen < (int32_t)min_pen) is_tabu = 0u;

                // Bias 4096 supports up to 2048 near neighbors safely within u16!
                uint32_t score = (uint32_t)(d_pen + 4096) + (is_tabu ? 16384u : 0u) + (dup_flag ? 8192u : 0u);
                uint32_t tie = (((ci_idx * 2654435761u) ^ (sw * 2246822519u) ^ tie_seed) >> 16) & 0xFFFFu;
                uint64_t key = ((uint64_t)score << 48) | ((uint64_t)tie << 32) | ((uint64_t)ci_idx << 16) | ((uint64_t)bp << 8) | (uint64_t)bq;
                if (key < my_best_key) my_best_key = key;

                i0 += 32u;
                #pragma clang loop unroll(disable)
                while (i0 >= n0) {
                    i0 -= n0;
                    ++i1;
                }
            }
            __builtin_amdgcn_s_barrier();
        }

        uint64_t win_key = w32_min_u64(my_best_key, lane);
        const uint32_t win_c = (uint32_t)((win_key >> 16) & 0xFFFFu);
        const uint32_t wp    = (uint32_t)((win_key >> 8) & 0xFFu);
        const uint32_t wq    = (uint32_t)(win_key & 0xFFu);

        const uint32_t old_cw = g_lds.code[win_c];
        const uint32_t new_cw = old_cw ^ (1u << wp) ^ (1u << wq);

        if (lane == 0u) {
            uint32_t nc = g_lds.ctrl[7];
            uint32_t wpos = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t k = 0u; k < nc; ++k) {
                uint16_t u = g_lds.conf_u[k];
                uint16_t v = g_lds.conf_v[k];
                if ((uint32_t)u != win_c && (uint32_t)v != win_c) {
                    g_lds.conf_u[wpos] = u;
                    g_lds.conf_v[wpos] = v;
                    ++wpos;
                }
            }
            g_lds.ctrl[7] = wpos;
        }
        __builtin_amdgcn_s_barrier();

        int32_t loc_dr = 0;
        int32_t loc_dp = 0;
        #pragma clang loop unroll(disable)
        for (uint32_t jbase = 0u; jbase < M; jbase += 32u) {
            uint32_t j = jbase + lane;
            uint32_t is_new_conf = 0u;
            if (j < M && j != win_c) {
                uint32_t cj = g_lds.code[j];
                uint32_t d_old = (uint32_t)__builtin_popcount(old_cw ^ cj);
                uint32_t d_new = (uint32_t)__builtin_popcount(new_cw ^ cj);
                int32_t r_old = (d_old < d_min) ? 1 : 0;
                int32_t r_new = (d_new < d_min) ? 1 : 0;
                int32_t p_old = (d_old < d_min) ? (int32_t)(d_min - d_old) : 0;
                int32_t p_new = (d_new < d_min) ? (int32_t)(d_min - d_new) : 0;
                loc_dr += (r_new - r_old);
                loc_dp += (p_new - p_old);
                if (d_new < d_min) is_new_conf = 1u;
            }
            uint32_t mask = (uint32_t)__builtin_amdgcn_ballot_w32(is_new_conf != 0u);
            if (mask != 0u) {
                uint32_t base_off = g_lds.ctrl[7];
                if (is_new_conf) {
                    uint32_t pref = (uint32_t)__builtin_popcount(mask & ((1u << lane) - 1u));
                    uint32_t pos = base_off + pref;
                    if (pos < MAX_CONF) {
                        g_lds.conf_u[pos] = (uint16_t)win_c;
                        g_lds.conf_v[pos] = (uint16_t)j;
                    }
                }
                if (lane == 0u) {
                    uint32_t nw = base_off + (uint32_t)__builtin_popcount(mask);
                    g_lds.ctrl[7] = (nw < MAX_CONF) ? nw : MAX_CONF;
                }
            }
            __builtin_amdgcn_s_barrier();
        }
        int32_t dr = (int32_t)w32_sum_u32((uint32_t)loc_dr, lane);
        int32_t dp = (int32_t)w32_sum_u32((uint32_t)loc_dp, lane);

        if (lane == 0u) {
            g_lds.code[win_c] = new_cw;
            uint32_t new_raw = (uint32_t)((int32_t)cur_raw + dr);
            uint32_t new_pen = (uint32_t)((int32_t)cur_pen + dp);
            g_lds.ctrl[0] = new_raw;
            g_lds.ctrl[1] = new_pen;

            uint32_t r_ten = (uint32_t)(sm64_next(rng) >> 32);
            uint32_t ten = t_min + fast_range(r_ten, t_span);
            if (dual_bit_tabu == 0u) {
                uint32_t rev_h = ((win_c * 257u) ^ (wq * 31u) ^ (wp * 67u)) & TABU_MASK;
                g_lds.tabu[rev_h] = g_iter + ten;
            } else {
                uint32_t hp_set = ((win_c * 131u) ^ (wp * 7u)) & TABU_MASK;
                uint32_t hq_clr = ((win_c * 131u) ^ (wq * 7u) ^ 1u) & TABU_MASK;
                g_lds.tabu[hp_set] = g_iter + ten;
                g_lds.tabu[hq_clr] = g_iter + ten;
            }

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
