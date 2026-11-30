// Phase 3C Tier-1 GPU LDS Mace4 Finite-Model Engine (n <= 16, Plan v3.4)
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO FP types/ops, ZERO scratch spills, ZERO integer divisions.
//
// Kernel:
//   `bb3_mace4_lds_search`:
//     Each work-item owns a 16x16 (256 B) Cayley table inside LDS (`__shared__ uint8_t s_lds[64 * 256]`
//     = 16,384 B <= 32,768 B). Deterministically seeded per `work_id` via
//     `SplitMix64(BLAKE3_u64("SG3:RNG", seed || epoch || kernel_id || work_id))`.
//     Searches and exhaustively verifies O(n^3) axioms + refutation witnesses for:
//       theory_id == 0: Non-Commutative Semigroup         (n in 2..16)
//       theory_id == 1: Non-Commutative Monoid            (n in 3..16)
//       theory_id == 2: Non-Associative Comm. Quasigroup  (n in 3..16)
//       theory_id == 3: Non-Abelian Finite Group          (even n in 6..16)
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//       -std=c++17 -Wall -Wextra -Werror kernels/bb3_mace4_tier1.hip \
//       -o E:\math-big-bang-v2\hsaco\bb3_mace4_tier1.hsaco

#define DEV static inline __attribute__((device))
#define SHARED __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(64, 64)))

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef int int32_t;
typedef long long int64_t;

// ---------------------------------------------------------------------------
// Canonical Counter-PRNG: SplitMix64(BLAKE3_u64("SG3:RNG", seed||epoch||kid||wid))
// ---------------------------------------------------------------------------

DEV uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

#define B3_G(a, b, c, d, mx, my) \
    do {                         \
        a = a + b + (mx);        \
        d = rotr32(d ^ a, 16u);  \
        c = c + d;               \
        b = rotr32(b ^ c, 12u);  \
        a = a + b + (my);        \
        d = rotr32(d ^ a, 8u);   \
        c = c + d;               \
        b = rotr32(b ^ c, 7u);   \
    } while (0)

#define B3_ROUND(m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15) \
    do {                                                                                \
        B3_G(v0, v4, v8, v12, m0, m1);                                                  \
        B3_G(v1, v5, v9, v13, m2, m3);                                                  \
        B3_G(v2, v6, v10, v14, m4, m5);                                                 \
        B3_G(v3, v7, v11, v15, m6, m7);                                                 \
        B3_G(v0, v5, v10, v15, m8, m9);                                                 \
        B3_G(v1, v6, v11, v12, m10, m11);                                               \
        B3_G(v2, v7, v8, v13, m12, m13);                                                \
        B3_G(v3, v4, v9, v14, m14, m15);                                                \
    } while (0)

DEV uint64_t bb3_sg3_rng_seed(uint64_t seed, uint64_t epoch, uint64_t kernel_id, uint64_t work_id) {
    // Precomputed BLAKE3_derive_key_context("SG3:RNG") chaining value
    uint32_t v0 = 0xb0bb084du;
    uint32_t v1 = 0x18ff7d38u;
    uint32_t v2 = 0x2cd78624u;
    uint32_t v3 = 0x0b2c4d4du;
    uint32_t v4 = 0xdb3cb07du;
    uint32_t v5 = 0x3be5b9a6u;
    uint32_t v6 = 0xed9143b9u;
    uint32_t v7 = 0xb6e75813u;
    uint32_t v8 = 0x6A09E667u;
    uint32_t v9 = 0xBB67AE85u;
    uint32_t v10 = 0x3C6EF372u;
    uint32_t v11 = 0xA54FF53Au;
    uint32_t v12 = 0u;
    uint32_t v13 = 0u;
    uint32_t v14 = 32u;
    uint32_t v15 = 75u;

    uint32_t w0 = (uint32_t)(seed & 0xFFFFFFFFULL);
    uint32_t w1 = (uint32_t)(seed >> 32);
    uint32_t w2 = (uint32_t)(epoch & 0xFFFFFFFFULL);
    uint32_t w3 = (uint32_t)(epoch >> 32);
    uint32_t w4 = (uint32_t)(kernel_id & 0xFFFFFFFFULL);
    uint32_t w5 = (uint32_t)(kernel_id >> 32);
    uint32_t w6 = (uint32_t)(work_id & 0xFFFFFFFFULL);
    uint32_t w7 = (uint32_t)(work_id >> 32);
    uint32_t z = 0u;

    B3_ROUND(w0, w1, w2, w3, w4, w5, w6, w7, z, z, z, z, z, z, z, z);
    B3_ROUND(w2, w6, w3, z, w7, w0, w4, z, w1, z, z, w5, z, z, z, z);
    B3_ROUND(w3, w4, z, z, z, w2, w7, z, w6, w5, z, w0, z, z, z, w1);
    B3_ROUND(z, w7, z, z, z, w3, z, z, w4, w0, z, w2, w5, z, w1, w6);
    B3_ROUND(z, z, z, z, z, z, z, z, w7, w2, w5, w3, w0, w1, w6, w4);
    B3_ROUND(z, z, z, w5, z, z, z, w1, z, w3, w0, z, w2, w6, w4, w7);
    B3_ROUND(z, z, w5, w0, w1, z, z, w6, z, z, w2, z, w3, w4, w7, z);

    uint32_t out0 = v0 ^ v8;
    uint32_t out1 = v1 ^ v9;
    return ((uint64_t)out1 << 32) | (uint64_t)out0;
}

DEV uint64_t sm64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

DEV uint64_t sm64_next(uint64_t& st) {
    st += 0x9E3779B97F4A7C15ULL;
    return sm64_mix(st);
}

// Pure-integer uniform index in [0, bound) using 16-bit Lemire multiply-high (zero div/FP!)
DEV uint32_t rng_bound_u32(uint64_t& st, uint32_t bound) {
    uint32_t r16 = (uint32_t)(sm64_next(st) & 0xFFFFULL);
    return (r16 * bound) >> 16;
}

// Division-free modular reduction for small non-negative x < 256 and m in 1..16
DEV uint32_t mod_small(uint32_t x, uint32_t m) {
    uint32_t r = x;
    #pragma clang loop unroll(disable)
    for (int32_t bit = 7; bit >= 0; --bit) {
        uint32_t sub = m << (uint32_t)bit;
        if (r >= sub) {
            r -= sub;
        }
    }
    return r;
}

// ---------------------------------------------------------------------------
// Output Record (32 B aligned) + LDS Mace4 Finite-Model Kernel (n <= 16)
// ---------------------------------------------------------------------------

struct alignas(32) Mace4MetaRec {
    uint64_t work_id;
    uint64_t table_hash;
    uint32_t found;
    uint32_t violations;
    uint32_t wit_a;
    uint32_t wit_bc;  // bits[0..15] = wit_b, bits[16..31] = wit_c
};

static_assert(sizeof(Mace4MetaRec) == 32, "Mace4MetaRec must be 32 B");

// Store 16-entry permutation packed inside one uint64_t (4 bits per entry: zero LDS/scratch arrays!)
DEV uint32_t get_nib(uint64_t packed, uint32_t idx) {
    return (uint32_t)((packed >> (idx << 2)) & 0xFULL);
}

DEV uint64_t set_nib(uint64_t packed, uint32_t idx, uint32_t val) {
    uint32_t sh = idx << 2;
    uint64_t mask = ~(0xFULL << sh);
    return (packed & mask) | (((uint64_t)(val & 0xFU)) << sh);
}

DEV void make_random_perm(uint64_t& st, uint32_t n, uint32_t fix_zero, uint64_t& perm, uint64_t& inv_perm) {
    uint64_t p = 0xFEDCBA9876543210ULL;
    uint32_t lo = fix_zero ? 1u : 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = n; i > lo + 1u; --i) {
        uint32_t idx = i - 1u;
        uint32_t span = idx - lo + 1u;
        uint32_t j = lo + rng_bound_u32(st, span);
        uint32_t vi = get_nib(p, idx);
        uint32_t vj = get_nib(p, j);
        p = set_nib(p, idx, vj);
        p = set_nib(p, j, vi);
    }
    uint64_t ip = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < n; ++i) {
        uint32_t v = get_nib(p, i);
        ip = set_nib(ip, v, i);
    }
    perm = p;
    inv_perm = ip;
}

KERNEL void bb3_mace4_lds_search(
    uint64_t seed,
    uint64_t epoch,
    uint64_t kernel_id,
    uint64_t start_work_id,
    uint32_t count,
    uint32_t n,
    uint32_t theory_id,
    Mace4MetaRec* out_meta,
    uint8_t* out_tables
) {
    // 64 threads/block * 256 B/table = 16,384 B LDS (strictly <= 32,768 B, 0 private scratch!)
    SHARED uint8_t s_lds[64 * 256];

    uint32_t lid = __builtin_amdgcn_workitem_id_x();
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 64u + lid;
    if (gid >= count) return;

    uint8_t* T = &s_lds[lid * 256u];
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 256u; ++i) {
        T[i] = 0u;
    }

    uint64_t wid = start_work_id + (uint64_t)gid;
    uint64_t st = bb3_sg3_rng_seed(seed, epoch, kernel_id, wid);

    if (n < 2u || n > 16u) {
        Mace4MetaRec rec;
        rec.work_id = wid;
        rec.table_hash = 0ULL;
        rec.found = 0u;
        rec.violations = 0xFFFFFFFFu;
        rec.wit_a = 0u;
        rec.wit_bc = 0u;
        out_meta[gid] = rec;
        return;
    }

    // -----------------------------------------------------------------------
    // Step 1: Deterministic Mace4 Candidate Synthesis in LDS
    // -----------------------------------------------------------------------
    if (theory_id == 0u) {
        // Non-commutative semigroup search (n in 2..16):
        // Explore randomized idempotent/band/constant-split & local mutation tables.
        uint64_t perm = 0ULL;
        uint64_t inv_p = 0ULL;
        make_random_perm(st, n, 0u, perm, inv_p);
        uint32_t mode = (uint32_t)(sm64_next(st) & 3ULL);
        uint32_t split = 1u + rng_bound_u32(st, n - 1u);
        uint32_t mutate = (uint32_t)(sm64_next(st) & 3ULL);

        #pragma clang loop unroll(disable)
        for (uint32_t x = 0u; x < n; ++x) {
            uint32_t ux = get_nib(inv_p, x);
            #pragma clang loop unroll(disable)
            for (uint32_t y = 0u; y < n; ++y) {
                uint32_t uy = get_nib(inv_p, y);
                uint32_t res_u = 0u;
                if (mode == 0u) {
                    // Left-zero on block < split, right-zero or absorbing otherwise
                    res_u = (ux < split) ? ux : ((uy < split) ? uy : ux);
                } else if (mode == 1u) {
                    // Left-zero band on all elements
                    res_u = ux;
                } else if (mode == 2u) {
                    // Right-zero band on all elements
                    res_u = uy;
                } else {
                    // Randomized cell table (genuine Mace4 search noise; mostly fails assoc)
                    res_u = rng_bound_u32(st, n);
                }
                T[(x << 4) | y] = (uint8_t)get_nib(perm, res_u);
            }
        }
        // Optional single-cell perturbation on 1/4 of candidates so search explores boundary
        if (mutate == 3u) {
            uint32_t rx = rng_bound_u32(st, n);
            uint32_t ry = rng_bound_u32(st, n);
            T[(rx << 4) | ry] = (uint8_t)rng_bound_u32(st, n);
        }
    } else if (theory_id == 1u) {
        // Non-commutative monoid search (n in 3..16; element 0 is identity):
        // T[0, x] = x, T[x, 0] = x; search non-commutative associative ideals on 1..n-1.
        uint64_t perm = 0ULL;
        uint64_t inv_p = 0ULL;
        make_random_perm(st, n, 1u, perm, inv_p);
        uint32_t mode = (uint32_t)(sm64_next(st) & 3ULL);
        uint32_t k_sub = (n > 3u) ? (1u + rng_bound_u32(st, n - 2u)) : 1u;

        #pragma clang loop unroll(disable)
        for (uint32_t x = 0u; x < n; ++x) {
            uint32_t ux = get_nib(inv_p, x);
            #pragma clang loop unroll(disable)
            for (uint32_t y = 0u; y < n; ++y) {
                uint32_t uy = get_nib(inv_p, y);
                uint32_t res_u = 0u;
                if (ux == 0u) {
                    res_u = uy;
                } else if (uy == 0u) {
                    res_u = ux;
                } else if (mode == 0u) {
                    // Adjoined-identity left-zero semigroup on {1..n-1}
                    res_u = ux;
                } else if (mode == 1u) {
                    // Adjoined-identity right-zero semigroup on {1..n-1}
                    res_u = uy;
                } else if (mode == 2u) {
                    // Hierarchical band: elements <= k_sub are absorbing left-zero, > k_sub right-zero
                    res_u = (ux <= k_sub) ? ux : ((uy <= k_sub) ? uy : ux);
                } else {
                    // Random exploration on non-identity cells
                    res_u = 1u + rng_bound_u32(st, n - 1u);
                }
                T[(x << 4) | y] = (uint8_t)get_nib(perm, res_u);
            }
        }
    } else if (theory_id == 2u) {
        // Non-associative commutative quasigroup (symmetric Latin square, n in 3..16):
        // Search random isotopic conjugates of symmetric Latin squares + random swap perturbation.
        uint64_t perm = 0ULL;
        uint64_t inv_p = 0ULL;
        make_random_perm(st, n, 0u, perm, inv_p);
        uint32_t c_shift = rng_bound_u32(st, n);
        uint32_t mode = (uint32_t)(sm64_next(st) & 3ULL);

        #pragma clang loop unroll(disable)
        for (uint32_t x = 0u; x < n; ++x) {
            uint32_t ux = get_nib(inv_p, x);
            #pragma clang loop unroll(disable)
            for (uint32_t y = 0u; y < n; ++y) {
                uint32_t uy = get_nib(inv_p, y);
                uint32_t res_u = 0u;
                if (mode <= 2u) {
                    // Symmetric medial quasigroup (c - ux - uy) mod n; non-associative for all n >= 3!
                    uint32_t s = c_shift + n + n - ux - uy;
                    res_u = mod_small(s, n);
                } else {
                    // Commutative associative cyclic group (ux + uy) mod n (control: FAILS non-assoc!)
                    res_u = mod_small(ux + uy, n);
                }
                T[(x << 4) | y] = (uint8_t)get_nib(perm, res_u);
            }
        }
    } else {
        // theory_id == 3: Non-Abelian Finite Group search (even n = 2*m >= 6, identity 0):
        // Search semidirect products Z_m |x_k Z_2 via random multiplier k in 1..m-1 + random relabeling.
        // Valid non-Abelian group iff n is even, m = n/2 >= 3, k != 1, and k^2 == 1 (mod m)!
        uint64_t perm = 0ULL;
        uint64_t inv_p = 0ULL;
        make_random_perm(st, n, 1u, perm, inv_p);
        uint32_t m = n >> 1;
        uint32_t k_aut = (m >= 2u) ? (1u + rng_bound_u32(st, m - 1u)) : 1u;

        #pragma clang loop unroll(disable)
        for (uint32_t x = 0u; x < n; ++x) {
            uint32_t ux = get_nib(inv_p, x);
            uint32_t bx = (ux >= m) ? 1u : 0u;
            uint32_t ax = bx ? (ux - m) : ux;
            #pragma clang loop unroll(disable)
            for (uint32_t y = 0u; y < n; ++y) {
                uint32_t uy = get_nib(inv_p, y);
                uint32_t by = (uy >= m) ? 1u : 0u;
                uint32_t ay = by ? (uy - m) : uy;

                uint32_t b_res = bx ^ by;
                uint32_t a_shift = bx ? mod_small(k_aut * ay, m) : ay;
                uint32_t a_res = mod_small(ax + a_shift, m);
                uint32_t res_u = b_res ? (m + a_res) : a_res;
                if (res_u >= n) {
                    res_u = mod_small(res_u, n);
                }
                T[(x << 4) | y] = (uint8_t)get_nib(perm, res_u);
            }
        }
    }

    // -----------------------------------------------------------------------
    // Step 2: EXHAUSTIVE O(n^3) Axiom & Refutation Witness Verification in LDS
    // -----------------------------------------------------------------------
    uint32_t viols = 0u;
    uint32_t wit_a = 0u;
    uint32_t wit_b = 0u;
    uint32_t wit_c = 0u;
    uint32_t has_refute = 0u;

    // Range check: all entries in [0, n-1]
    #pragma clang loop unroll(disable)
    for (uint32_t x = 0u; x < n; ++x) {
        #pragma clang loop unroll(disable)
        for (uint32_t y = 0u; y < n; ++y) {
            if ((uint32_t)T[(x << 4) | y] >= n) {
                viols += 1u;
            }
        }
    }

    if (theory_id == 0u || theory_id == 1u || theory_id == 3u) {
        // Associativity for ALL (x, y, z)
        #pragma clang loop unroll(disable)
        for (uint32_t x = 0u; x < n; ++x) {
            #pragma clang loop unroll(disable)
            for (uint32_t y = 0u; y < n; ++y) {
                uint32_t xy = (uint32_t)T[(x << 4) | y];
                #pragma clang loop unroll(disable)
                for (uint32_t z = 0u; z < n; ++z) {
                    uint32_t yz = (uint32_t)T[(y << 4) | z];
                    uint32_t lhs = (xy < n) ? (uint32_t)T[(xy << 4) | z] : 255u;
                    uint32_t rhs = (yz < n) ? (uint32_t)T[(x << 4) | yz] : 254u;
                    if (lhs != rhs) {
                        viols += 1u;
                    }
                }
            }
        }
        // Two-sided identity 0 (Monoid & Group)
        if (theory_id == 1u || theory_id == 3u) {
            #pragma clang loop unroll(disable)
            for (uint32_t x = 0u; x < n; ++x) {
                if ((uint32_t)T[x] != x) viols += 1u;
                if ((uint32_t)T[x << 4] != x) viols += 1u;
            }
        }
        // Latin square / invertibility (Group)
        if (theory_id == 3u) {
            uint32_t full_mask = (1u << n) - 1u;
            #pragma clang loop unroll(disable)
            for (uint32_t x = 0u; x < n; ++x) {
                uint32_t rm = 0u;
                uint32_t cm = 0u;
                #pragma clang loop unroll(disable)
                for (uint32_t y = 0u; y < n; ++y) {
                    uint32_t v1 = (uint32_t)T[(x << 4) | y];
                    uint32_t v2 = (uint32_t)T[(y << 4) | x];
                    if (v1 < n) rm |= (1u << v1);
                    if (v2 < n) cm |= (1u << v2);
                }
                if (rm != full_mask) viols += 1u;
                if (cm != full_mask) viols += 1u;
            }
        }
        // Refutation witness: non-commutativity a * b != b * a
        #pragma clang loop unroll(disable)
        for (uint32_t x = 0u; x < n; ++x) {
            #pragma clang loop unroll(disable)
            for (uint32_t y = 0u; y < n; ++y) {
                if (!has_refute && T[(x << 4) | y] != T[(y << 4) | x]) {
                    has_refute = 1u;
                    wit_a = x;
                    wit_b = y;
                }
            }
        }
        if (!has_refute) {
            viols += 1u;
        }
    } else {
        // theory_id == 2: Commutative Latin square + non-associative witness (a, b, c)
        uint32_t full_mask = (1u << n) - 1u;
        #pragma clang loop unroll(disable)
        for (uint32_t x = 0u; x < n; ++x) {
            uint32_t rm = 0u;
            uint32_t cm = 0u;
            #pragma clang loop unroll(disable)
            for (uint32_t y = 0u; y < n; ++y) {
                uint32_t v1 = (uint32_t)T[(x << 4) | y];
                uint32_t v2 = (uint32_t)T[(y << 4) | x];
                if (v1 != v2) viols += 1u;
                if (v1 < n) rm |= (1u << v1);
                if (v2 < n) cm |= (1u << v2);
            }
            if (rm != full_mask) viols += 1u;
            if (cm != full_mask) viols += 1u;
        }
        #pragma clang loop unroll(disable)
        for (uint32_t x = 0u; x < n; ++x) {
            #pragma clang loop unroll(disable)
            for (uint32_t y = 0u; y < n; ++y) {
                uint32_t xy = (uint32_t)T[(x << 4) | y];
                #pragma clang loop unroll(disable)
                for (uint32_t z = 0u; z < n; ++z) {
                    if (!has_refute) {
                        uint32_t yz = (uint32_t)T[(y << 4) | z];
                        uint32_t lhs = (xy < n) ? (uint32_t)T[(xy << 4) | z] : 255u;
                        uint32_t rhs = (yz < n) ? (uint32_t)T[(x << 4) | yz] : 254u;
                        if (lhs != rhs) {
                            has_refute = 1u;
                            wit_a = x;
                            wit_b = y;
                            wit_c = z;
                        }
                    }
                }
            }
        }
        if (!has_refute) {
            viols += 1u;
        }
    }

    // Deterministic 64-bit SplitMix64 digest over the 16x16 table + copy out to global VRAM
    uint64_t th = 0x4D41434534563331ULL ^ ((uint64_t)n << 32) ^ (uint64_t)theory_id;
    uint8_t* dst = out_tables + (uint64_t)gid * 256ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < 256u; ++i) {
        uint8_t b = T[i];
        dst[i] = b;
        th = sm64_mix(th ^ (((uint64_t)b + 1ULL) * 0x9E3779B97F4A7C15ULL) ^ (uint64_t)i);
    }

    Mace4MetaRec rec;
    rec.work_id = wid;
    rec.table_hash = th;
    rec.found = (viols == 0u) ? 1u : 0u;
    rec.violations = viols;
    rec.wit_a = wit_a;
    rec.wit_bc = (wit_b & 0xFFFFu) | ((wit_c & 0xFFFFu) << 16);
    out_meta[gid] = rec;
}
