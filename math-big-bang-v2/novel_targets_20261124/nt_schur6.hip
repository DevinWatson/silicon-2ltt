// ============================================================================
// Pure-Silicon Zero-FP Schur Number S(k) Bitmask Hunter (`gfx1100` Wave32)
//   Target: S(6) >= 538+ (beating Chen-Zhu-Long Oct 2026 S(6) >= 537),
//           with S(5) = 160 exact calibration.
//   Math:   64-bit forward + bit-reversed bitsets in 1.6 KiB LDS!
//           Exact Schur triple delta(c, x) in 18 shift-AND-popcnt ops:
//             Type 2 (x + a = b): popcnt(S_c & (S_c >> x)) [+ get(2x) if x not in S_c]
//             Type 1 (a + b = x): (popcnt(S_c[<x] & (R_c >> (R_TOP - x))) + half) >> 1
//           Supports BOTH asymmetric (free) and palindromic (col[x]==col[N+1-x]) warps,
//           defect-targeted WalkSAT/Metropolis + short tabu + periodic elite-clone kick!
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
static constexpr uint32_t MAX_WORDS = 10u;       // 640 bits -> supports N up to 638
static constexpr uint32_t R_TOP     = 639u;      // bit (R_TOP - x) in rbits corresponds to x
static constexpr uint32_t TABU_LEN  = 32u;

struct SchurBlockLds {
    uint64_t bits[MAX_K][MAX_WORDS];
    uint64_t rbits[MAX_K][MAX_WORDS];
    uint8_t  col[MAX_WORDS * 64u];
    uint16_t tabu[TABU_LEN];
    uint32_t tabu_pos;
    uint32_t cur_E;
    uint32_t best_E;
    uint32_t stall;
};

static_assert(sizeof(SchurBlockLds) <= 4096u, "SchurBlockLds must fit in 4 KiB LDS");

static SHARED SchurBlockLds g_lds;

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

// Extract word `w` of `(arr >> sh)` where `arr` has `MAX_WORDS` u64 words.
DEV uint64_t shifted_word(const uint64_t arr[MAX_WORDS], uint32_t w, uint32_t wsh, uint32_t bsh) {
    uint32_t idx0 = w + wsh;
    if (idx0 >= MAX_WORDS) return 0ULL;
    uint64_t v = arr[idx0] >> bsh;
    if (bsh != 0u && (idx0 + 1u) < MAX_WORDS) {
        v |= arr[idx0 + 1u] << (64u - bsh);
    }
    return v;
}

// Exact count of unordered monochromatic Schur triples in color `c` involving `x`
// (works identically whether `x` is currently in S_c or not!).
DEV uint32_t schur_triples_at(uint32_t c, uint32_t x, uint32_t n_val, uint32_t n_words) {
    // 1) Type 2: x + a = b (1 <= a <= n_val - x), counted via S_c & (S_c >> x)
    uint32_t wsh2 = x >> 6;
    uint32_t bsh2 = x & 63u;
    uint32_t t2 = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t w = 0u; w < n_words; ++w) {
        uint64_t sh = shifted_word(g_lds.bits[c], w, wsh2, bsh2);
        t2 += (uint32_t)__builtin_popcountll(g_lds.bits[c][w] & sh);
    }
    // If x is NOT in S_c right now, S_c & (S_c >> x) misses {x, x, 2x}; add it if 2x in S_c.
    if (get_bit(c, x) == 0u) {
        uint32_t x2 = x << 1;
        if (x2 <= n_val) {
            t2 += get_bit(c, x2);
        }
    }

    // 2) Type 1: a + b = x (1 <= a <= b < x), counted via S_c[<x] & (R_c >> (R_TOP - x))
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
    uint32_t t1 = (ord1 + half_b) >> 1;
    return t1 + t2;
}

// Exact total monochromatic Schur triples in entire coloring (executed collaboratively by 32 lanes)
DEV uint32_t compute_total_E(uint32_t n_val, uint32_t n_words, uint32_t lane) {
    // Count every triple {a, b, a+b} (a <= b) EXACTLY ONCE at z = a + b via Type-1 count at z!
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
    (void)n_words;
    #pragma clang loop unroll(disable)
    for (uint32_t d = 16u; d > 0u; d >>= 1) {
        acc += (uint32_t)__builtin_amdgcn_ds_bpermute((int32_t)((lane ^ d) << 2), (int32_t)acc);
    }
    return acc;
}

DEV void rebuild_bitsets_from_col(uint32_t n_val, uint32_t lane) {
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
            uint32_t c = (uint32_t)g_lds.col[x];
            set_bit_pair(c, x);
        }
    }
    __builtin_amdgcn_s_barrier();
}

KERNEL void nt_schur_step(
    uint8_t* d_best_cols,      // num_warps * 640
    uint32_t* d_best_E,        // num_warps
    uint8_t* d_cur_cols,       // num_warps * 640
    uint32_t* d_cur_E,         // num_warps
    uint64_t* d_rng_states,    // num_warps
    uint32_t* d_stalls,        // num_warps
    const uint8_t* d_elite_col,// 640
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
    // 25% of warps enforce palindromic symmetry col[x] == col[n_val + 1 - x]
    const uint32_t sym_mode = ((wid & 3u) == 0u) ? 1u : 0u;

    uint64_t warp_rng = d_rng_states[wid];
    uint64_t lane_rng = sm64_mix(warp_rng ^ ((uint64_t)(lane + 1u) * 0x9E3779B97F4A7C15ULL) ^ ((uint64_t)batch_idx << 32));

    // Load current coloring into LDS
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < 640u; i += 32u) {
        g_lds.col[i] = d_cur_cols[base + i];
    }
    g_lds.tabu[lane] = 0u;
    if (lane == 0u) {
        g_lds.tabu_pos = 0u;
    }
    __builtin_amdgcn_s_barrier();

    rebuild_bitsets_from_col(n_val, lane);
    uint32_t cur_E  = compute_total_E(n_val, n_words, lane);
    uint32_t best_E = u32_uniform(d_best_E[wid]);
    uint32_t stall  = u32_uniform(d_stalls[wid]);

    if (cur_E < best_E) {
        best_E = cur_E;
        #pragma clang loop unroll(disable)
        for (uint32_t i = lane; i <= n_val; i += 32u) {
            d_best_cols[base + i] = g_lds.col[i];
        }
    }

    // Per-warp noise probability (WalkSAT/Tabu temperature diversity) & kick patience
    const uint32_t noise_mask = ((wid & 7u) == 0u) ? 31u : (((wid & 7u) <= 3u) ? 15u : 7u);
    const uint32_t kick_thresh = 1500u + ((wid & 7u) * 600u);

    #pragma clang loop unroll(disable)
    for (uint32_t it = 0u; it < iters; ++it) {
        if (cur_E == 0u) break;

        // Each lane picks a candidate integer x (first searching for conflicted x)
        uint32_t x = 1u;
        uint32_t old_cost = 0u;
        uint32_t y = 0u;
        uint32_t c_old = 0u;

        // Probe up to 6 random integers per lane to find one currently in a conflict!
        uint32_t max_x = sym_mode ? ((n_val + 1u) >> 1) : n_val;
        #pragma clang loop unroll(disable)
        for (uint32_t p = 0u; p < 6u; ++p) {
            uint32_t cand_x = 1u + fast_range((uint32_t)sm64_next(lane_rng), max_x);
            uint32_t co = (uint32_t)g_lds.col[cand_x];
            uint32_t oc = schur_triples_at(co, cand_x, n_val, n_words);
            if (sym_mode) {
                uint32_t cand_y = n_val + 1u - cand_x;
                if (cand_y != cand_x) {
                    oc += schur_triples_at(co, cand_y, n_val, n_words);
                    if (cand_y == (cand_x << 1)) {
                        oc -= 1u;
                    } else {
                        oc -= get_bit(co, cand_y - cand_x);
                    }
                }
            }
            x = cand_x;
            c_old = co;
            old_cost = oc;
            if (oc > 0u) break;
        }

        y = sym_mode ? (n_val + 1u - x) : x;

        // Evaluate ALL alternative colors c_new != c_old and pick best for this lane's x!
        uint32_t best_c = c_old;
        int32_t best_delta = 1000000;
        uint32_t tie_r = (uint32_t)sm64_next(lane_rng);

        // Check if x is tabu
        uint32_t is_tabu = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t t = 0u; t < TABU_LEN; ++t) {
            if ((uint32_t)g_lds.tabu[t] == x) {
                is_tabu = 1u;
                break;
            }
        }

        #pragma clang loop unroll(disable)
        for (uint32_t cn = 0u; cn < k_colors; ++cn) {
            if (cn == c_old) continue;
            uint32_t nc = schur_triples_at(cn, x, n_val, n_words);
            if (sym_mode && y != x) {
                nc += schur_triples_at(cn, y, n_val, n_words);
                if (y == (x << 1)) {
                    nc += 1u;
                } else {
                    nc += get_bit(cn, y - x);
                }
            }
            int32_t dE = (int32_t)nc - (int32_t)old_cost;
            // Aspiration: allow tabu move if it strictly beats best_E!
            if (is_tabu != 0u && ((int32_t)cur_E + dE >= (int32_t)best_E)) {
                continue;
            }
            if (dE < best_delta || (dE == best_delta && ((tie_r >> cn) & 1u) != 0u)) {
                best_delta = dE;
                best_c = cn;
            }
        }

        // Pack priority key for warp-wide selection (bias delta by +65536 so unsigned min works)
        uint32_t biased = (best_c == c_old) ? 0xFFFF00u : (uint32_t)(best_delta + 65536);
        // Occasional controlled uphill noise on lane 31 to escape steep local minima
        uint64_t key = ((uint64_t)biased << 24) | ((uint64_t)(tie_r & 0xFFFFu) << 8) | (uint64_t)lane;
        if (lane == 31u && old_cost > 0u && best_c != c_old && (tie_r & noise_mask) == 0u && best_delta <= 3) {
            // Promote slight uphill move with small probability when stuck
            if (stall > 64u) {
                key = ((uint64_t)(65536u) << 24) | (uint64_t)lane;
            }
        }

        uint64_t win_key = 0ULL;
        uint32_t win_lane = 0u;
        w32_argmin_u64(key, lane, win_key, win_lane);

        uint32_t wx  = w32_bcast_u32(x, win_lane);
        uint32_t wy  = w32_bcast_u32(y, win_lane);
        uint32_t wco = w32_bcast_u32(c_old, win_lane);
        uint32_t wcn = w32_bcast_u32(best_c, win_lane);
        int32_t  wdE = (int32_t)w32_bcast_u32((uint32_t)best_delta, win_lane);

        if (wcn != wco && wdE < 100000) {
            if (lane == 0u) {
                clr_bit_pair(wco, wx);
                set_bit_pair(wcn, wx);
                g_lds.col[wx] = (uint8_t)wcn;
                if (sym_mode && wy != wx) {
                    clr_bit_pair(wco, wy);
                    set_bit_pair(wcn, wy);
                    g_lds.col[wy] = (uint8_t)wcn;
                }
                uint32_t tp = g_lds.tabu_pos;
                g_lds.tabu[tp & (TABU_LEN - 1u)] = (uint16_t)wx;
                g_lds.tabu_pos = tp + 1u;
            }
            cur_E = (uint32_t)((int32_t)cur_E + wdE);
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

        // Ruin-and-recreate / global-elite kick on stagnation
        if (stall >= kick_thresh && cur_E > 0u) {
            uint64_t kr = sm64_next(warp_rng);
            uint32_t kr_lo = u32_uniform((uint32_t)kr);
            if (!sym_mode && (kr_lo & 1u) == 0u && elite_E < 1000000u) {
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

            // Randomly recolor 6..18 integers (respecting symmetry if sym_mode)
            if (lane == 0u) {
                uint32_t n_kick = 6u + (kr_lo & 15u);
                #pragma clang loop unroll(disable)
                for (uint32_t kk = 0u; kk < n_kick; ++kk) {
                    uint64_t rr = sm64_next(warp_rng);
                    uint32_t kx = 1u + fast_range((uint32_t)rr, max_x);
                    uint32_t kc = fast_range((uint32_t)(rr >> 32), k_colors);
                    g_lds.col[kx] = (uint8_t)kc;
                    if (sym_mode) {
                        g_lds.col[n_val + 1u - kx] = (uint8_t)kc;
                    }
                }
            }
            g_lds.tabu[lane] = 0u;
            stall = 0u;
            __builtin_amdgcn_s_barrier();
            rebuild_bitsets_from_col(n_val, lane);
            cur_E = compute_total_E(n_val, n_words, lane);
        }
    }

    // Persist state back to VRAM
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i <= n_val; i += 32u) {
        d_cur_cols[base + i] = g_lds.col[i];
    }
    if (lane == 0u) {
        d_cur_E[wid]      = cur_E;
        d_best_E[wid]     = best_E;
        d_stalls[wid]     = stall;
        d_rng_states[wid] = warp_rng;
    }
}
