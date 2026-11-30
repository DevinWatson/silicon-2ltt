// Pure-Silicon Mathematical "Big Bang" — Wave 4 (Epochs 19..20) Kernel Suite
// (`wave4_theories_homology.hip`: Continent III — Formal Concept Theory Lattice
// `TAG_TYPE_SIG` & Simplicial Chain-Complex Homology `TAG_CHAIN_HOM`).
//
// Zero non-integer types (`0` IEEE-754 types or instructions) and zero hardcoded
// human theory names or Betti formulas:
//   - Kernel W4a (`k_w4a_fca_theories`, `TAG_TYPE_SIG`):
//     Tests all `65,536` (`2^16`) candidate axiom bitmasks against the condensed
//     Epoch 0..18 model bank, computing exact Galois Extent `Ext(A)` and Intent
//     closure `Int(Ext(A))` to condense closed mathematical theories (`A == Int(Ext(A))`).
//   - Kernel W4b (`k_w4b_chain_complex_search`, `TAG_CHAIN_HOM`):
//     Exhaustively scans all `1,048,576` (`2^20`) subsets of 3-edge candidate 2-cells
//     on `K_4`, filtering purely by the homological boundary law `d_1 o d_2 == 0 (mod 2)`
//     and computing exact GF(2) ranks `ker(d_1)`, `im(d_2)`, and `H_1, H_2`.
//   - Kernel W4c (`k_w4c_smith_homology`):
//     Computes exact unimodular integer Smith Normal Form (`SNF`) and GF(2) rank
//     reduction on oriented integer boundary matrix pairs `(d_1, d_2)` (`V <= 12`,
//     `E <= 32`, `F <= 24`), verifying `d_1 * d_2 == 0`, extracting exact Betti ranks
//     `beta_0, beta_1, beta_2` over both `Z` and `F_2`, extracting exact `Z/dZ` torsion
//     invariant factors (catching `Z/2Z` torsion on `RP^2` and `K^2`!), and testing
//     Euler-Poincare `V - E + F == beta_0 - beta_1 + beta_2`.
//
// Finite and fixed-width results say nothing about the zeros.

#if defined(W4_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define W4_GID() (0ULL)
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
typedef unsigned char uint8_t;
typedef signed char int8_t;
typedef unsigned short uint16_t;
typedef short int16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#define W4_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

DEV uint32_t popcnt32_w4(uint32_t x) {
    uint32_t c = 0u;
    while (x != 0u) {
        x &= (x - 1u);
        c++;
    }
    return c;
}

// ===========================================================================
// Kernel W4a: Formal Concept Analysis / Galois Theory Closure (`65,536` masks)
// ===========================================================================
struct W4AFcaOut {
    uint32_t axiom_mask;
    uint32_t extent_mask;
    uint32_t closed_intent;
    uint8_t  is_closed;
    uint8_t  model_count;
    uint8_t  axiom_count;
    uint8_t  pad;
};

struct ParamsW4AFca {
    const uint32_t* model_laws; // n_models <= 32
    W4AFcaOut*      out;
    uint32_t        n_models;
    uint32_t        count;
};

DEV void run_w4a_fca_one(uint32_t gid, const ParamsW4AFca& p) {
    uint32_t A = gid;
    uint32_t ext = 0u;
    uint32_t intent = 0xFFFFu;
    uint32_t mcnt = 0u;

    for (uint32_t i = 0u; i < p.n_models; ++i) {
        uint32_t L = p.model_laws[i];
        if ((L & A) == A) {
            ext |= (1u << i);
            intent &= L;
            mcnt++;
        }
    }

    W4AFcaOut o{};
    o.axiom_mask = A;
    o.extent_mask = ext;
    o.closed_intent = (mcnt > 0u) ? intent : 0xFFFFu;
    o.is_closed = (mcnt > 0u && intent == A) ? 1u : 0u;
    o.model_count = (uint8_t)mcnt;
    o.axiom_count = (uint8_t)popcnt32_w4(A);
    p.out[gid] = o;
}

KERNEL void k_w4a_fca_theories(ParamsW4AFca p) {
    uint64_t tid = W4_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w4a_fca_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W4b: Exhaustive `1,048,576` (`2^20`) 2-Cell Complex Search on `K_4`
// ===========================================================================
// `K_4` has `V = 4` vertices (`0..3`), `E = 6` edges:
//   e0=(0,1), e1=(0,2), e2=(0,3), e3=(1,2), e4=(1,3), e5=(2,3)
// There are `C(6, 3) = 20` 3-edge candidate 2-cells `c_0 .. c_19`.
// Each thread `gid in 0 .. 2^20 - 1` selects a subset `F` of those 20 candidate 2-cells,
// takes `E_used = union_{f in F} edges(f)` (or full `K_4` 1-skeleton), tests the pure
// chain-complex axiom `d_1 o d_2 == 0 (mod 2)`, and computes GF(2) Betti numbers!
struct W4BChainOut {
    uint32_t mask20;
    uint8_t  chain_valid; // `1` iff `d_1(d_2(f)) == 0` for all `f in F`!
    uint8_t  n_faces;
    uint8_t  beta0;
    uint8_t  beta1;
    uint8_t  beta2;
    int8_t   euler_char;
    uint16_t pad;
};

struct ParamsW4BChain {
    const uint8_t* cells20; // 20 edge-bitmasks in `0..63` (each popcnt == 3)
    W4BChainOut*   out;
    uint32_t       start_idx;
    uint32_t       count;
};

DEV uint32_t gf2_rank_u32(uint32_t cols[20], uint32_t ncols, uint32_t nrows) {
    uint32_t mat[6] = {0, 0, 0, 0, 0, 0};
    for (uint32_t r = 0u; r < nrows; ++r) {
        uint32_t row_mask = 0u;
        for (uint32_t c = 0u; c < ncols; ++c) {
            if ((cols[c] >> r) & 1u) row_mask |= (1u << c);
        }
        mat[r] = row_mask;
    }
    uint32_t rank = 0u;
    for (uint32_t c = 0u; c < ncols && rank < nrows; ++c) {
        uint32_t piv = nrows;
        for (uint32_t r = rank; r < nrows; ++r) {
            if ((mat[r] >> c) & 1u) { piv = r; break; }
        }
        if (piv == nrows) continue;
        uint32_t tmp = mat[rank]; mat[rank] = mat[piv]; mat[piv] = tmp;
        for (uint32_t r = 0u; r < nrows; ++r) {
            if (r != rank && ((mat[r] >> c) & 1u)) {
                mat[r] ^= mat[rank];
            }
        }
        rank++;
    }
    return rank;
}

DEV void run_w4b_chain_one(uint32_t local_id, const ParamsW4BChain& p) {
    uint32_t mask = p.start_idx + local_id;
    // Boundary `d_1` of the 6 edges of `K_4` in `F_2^4` (4-bit vertex masks):
    // e0=(0,1)->0x3, e1=(0,2)->0x5, e2=(0,3)->0x9, e3=(1,2)->0x6, e4=(1,3)->0xA, e5=(2,3)->0xC
    const uint32_t d1_cols[6] = {0x3u, 0x5u, 0x9u, 0x6u, 0xAu, 0xCu};

    uint32_t d2_cols[20];
    uint32_t nf = 0u;
    bool valid = true;
    for (uint32_t i = 0u; i < 20u; ++i) {
        if ((mask >> i) & 1u) {
            uint32_t em = (uint32_t)p.cells20[i];
            d2_cols[nf++] = em;
            // Compute `d_1(d_2(f))` in `F_2^4`
            uint32_t v_bd = 0u;
            for (uint32_t e = 0u; e < 6u; ++e) {
                if ((em >> e) & 1u) v_bd ^= d1_cols[e];
            }
            if (v_bd != 0u) valid = false;
        }
    }

    W4BChainOut o{};
    o.mask20 = mask;
    o.n_faces = (uint8_t)nf;
    if (!valid) {
        p.out[local_id] = o;
        return;
    }

    o.chain_valid = 1u;
    uint32_t rk_d1 = 3u; // K_4 is connected on 4 vertices -> rank(d_1) = 4 - 1 = 3, ker(d_1) = 6 - 3 = 3!
    uint32_t rk_d2 = (nf > 0u) ? gf2_rank_u32(d2_cols, nf, 6u) : 0u;
    uint32_t b0 = 4u - rk_d1;
    uint32_t b1 = (6u - rk_d1) - rk_d2;
    uint32_t b2 = nf - rk_d2;
    o.beta0 = (uint8_t)b0;
    o.beta1 = (uint8_t)b1;
    o.beta2 = (uint8_t)b2;
    o.euler_char = (int8_t)((int32_t)4 - (int32_t)6 + (int32_t)nf);
    p.out[local_id] = o;
}

KERNEL void k_w4b_chain_complex_search(ParamsW4BChain p) {
    uint64_t tid = W4_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w4b_chain_one((uint32_t)tid, p);
}

// ===========================================================================
// Kernel W4c: Exact Integer Smith Normal Form & Homology (`Z` vs `F_2`)
// ===========================================================================
// Max dimensions: `V <= 12`, `E <= 32`, `F <= 24`.
struct W4CComplexIn {
    uint32_t nV;
    uint32_t nE;
    uint32_t nF;
    uint32_t pad;
    int8_t   d1[12 * 32]; // `nV x nE`
    int8_t   d2[32 * 24]; // `nE x nF`
};

struct W4CHomologyOut {
    uint32_t complex_idx;
    uint8_t  chain_zero_ok;     // `d_1 * d_2 == 0` over `Z`!
    uint8_t  euler_poincare_ok; // `V - E + F == b0_Z - b1_Z + b2_Z == b0_F2 - b1_F2 + b2_F2`!
    uint8_t  beta0_z;
    uint8_t  beta1_z;
    uint8_t  beta2_z;
    uint8_t  beta0_f2;
    uint8_t  beta1_f2;
    uint8_t  beta2_f2;
    int16_t  euler_char;
    uint16_t torsion_h1_count;  // number of `d_i > 1` in `SNF(d_2)`
    uint16_t torsion_h1_first;  // e.g. `2` for `RP^2` and `K^2` (`Z / 2Z` torsion!), `0` if torsion-free!
    uint16_t rank_d1_z;
    uint16_t rank_d2_z;
    uint16_t pad;
};

struct ParamsW4CSmith {
    const W4CComplexIn* complexes;
    W4CHomologyOut*     out;
    uint32_t            count;
    uint32_t            pad;
};

DEV int64_t iabs_w4(int64_t x) { return (x < 0LL) ? -x : x; }

// Exact Unimodular Integer Smith Reduction of an `R x C` (`R <= 32, C <= 32`) matrix!
// Uses ONLY unimodular row/column swaps, sign flips, and integer Euclidean row/col subtractions
// (`0` rational divisions, `0` non-integer types!), returning `(rank, torsion_cnt, first_torsion_gt1)`.
DEV void exact_smith_reduce(
    int64_t M[32][32],
    uint32_t R,
    uint32_t C,
    uint32_t& out_rank,
    uint32_t& out_tors_cnt,
    uint32_t& out_tors_first
) {
    uint32_t k = 0u;
    while (k < R && k < C) {
        // Find smallest non-zero `|M[r][c]|` in submatrix `[k..R-1] x [k..C-1]`
        uint32_t br = R, bc = C;
        int64_t best = 0LL;
        for (uint32_t r = k; r < R; ++r) {
            for (uint32_t c = k; c < C; ++c) {
                int64_t av = iabs_w4(M[r][c]);
                if (av > 0LL && (best == 0LL || av < best)) {
                    best = av; br = r; bc = c;
                }
            }
        }
        if (best == 0LL) break; // remaining submatrix is identically zero!

        // Swap pivot to `(k, k)`
        if (br != k) {
            for (uint32_t c = 0u; c < C; ++c) { int64_t t = M[k][c]; M[k][c] = M[br][c]; M[br][c] = t; }
        }
        if (bc != k) {
            for (uint32_t r = 0u; r < R; ++r) { int64_t t = M[r][k]; M[r][k] = M[r][bc]; M[r][bc] = t; }
        }

        // Euclidean row & column reduction loop until `(k, k)` divides all of row `k`, col `k`, and submatrix!
        for (uint32_t iter = 0u; iter < 64u; ++iter) {
            if (M[k][k] < 0LL) {
                for (uint32_t c = k; c < C; ++c) M[k][c] = -M[k][c];
            }
            bool changed = false;
            int64_t piv = M[k][k];
            for (uint32_t r = k + 1u; r < R; ++r) {
                if (M[r][k] != 0LL) {
                    int64_t q = M[r][k] / piv;
                    for (uint32_t c = k; c < C; ++c) M[r][c] -= q * M[k][c];
                    if (M[r][k] != 0LL) {
                        for (uint32_t c = k; c < C; ++c) { int64_t t = M[k][c]; M[k][c] = M[r][c]; M[r][c] = t; }
                        piv = iabs_w4(M[k][k]);
                        changed = true;
                    }
                }
            }
            if (M[k][k] < 0LL) {
                for (uint32_t c = k; c < C; ++c) M[k][c] = -M[k][c];
            }
            piv = M[k][k];
            for (uint32_t c = k + 1u; c < C; ++c) {
                if (M[k][c] != 0LL) {
                    int64_t q = M[k][c] / piv;
                    for (uint32_t r = k; r < R; ++r) M[r][c] -= q * M[r][k];
                    if (M[k][c] != 0LL) {
                        for (uint32_t r = k; r < R; ++r) { int64_t t = M[r][k]; M[r][k] = M[r][c]; M[r][c] = t; }
                        piv = iabs_w4(M[k][k]);
                        changed = true;
                    }
                }
            }
            if (changed) continue;

            // Ensure `M[k][k]` divides every entry in `[k+1..R-1] x [k+1..C-1]` (Smith divisibility invariant!)
            bool non_div = false;
            for (uint32_t r = k + 1u; r < R && !non_div; ++r) {
                for (uint32_t c = k + 1u; c < C; ++c) {
                    if (M[r][c] % M[k][k] != 0LL) {
                        // Add row `r` into row `k` and repeat Euclidean reduction!
                        for (uint32_t cc = k; cc < C; ++cc) M[k][cc] += M[r][cc];
                        non_div = true;
                        break;
                    }
                }
            }
            if (!non_div) break;
        }
        if (M[k][k] < 0LL) M[k][k] = -M[k][k];
        k++;
    }

    out_rank = k;
    out_tors_cnt = 0u;
    out_tors_first = 0u;
    for (uint32_t i = 0u; i < k; ++i) {
        if (M[i][i] > 1LL) {
            if (out_tors_cnt == 0u) out_tors_first = (uint32_t)M[i][i];
            out_tors_cnt++;
        }
    }
}

DEV uint32_t gf2_rank_mat(const int8_t* src, uint32_t R, uint32_t stride_C, uint32_t C) {
    uint32_t rows[32];
    for (uint32_t r = 0u; r < R; ++r) {
        uint32_t m = 0u;
        for (uint32_t c = 0u; c < C; ++c) {
            if ((src[r * stride_C + c] & 1) != 0) m |= (1u << c);
        }
        rows[r] = m;
    }
    uint32_t rank = 0u;
    for (uint32_t c = 0u; c < C && rank < R; ++c) {
        uint32_t piv = R;
        for (uint32_t r = rank; r < R; ++r) {
            if ((rows[r] >> c) & 1u) { piv = r; break; }
        }
        if (piv == R) continue;
        uint32_t t = rows[rank]; rows[rank] = rows[piv]; rows[piv] = t;
        for (uint32_t r = 0u; r < R; ++r) {
            if (r != rank && ((rows[r] >> c) & 1u)) rows[r] ^= rows[rank];
        }
        rank++;
    }
    return rank;
}

DEV void run_w4c_smith_one(uint32_t gid, const ParamsW4CSmith& p) {
    const W4CComplexIn& cx = p.complexes[gid];
    uint32_t nV = cx.nV, nE = cx.nE, nF = cx.nF;

    // 1. Check `d_1 * d_2 == 0` over `Z`!
    bool zero_ok = true;
    for (uint32_t v = 0u; v < nV && zero_ok; ++v) {
        for (uint32_t f = 0u; f < nF; ++f) {
            int32_t s = 0;
            for (uint32_t e = 0u; e < nE; ++e) {
                s += (int32_t)cx.d1[v * 32u + e] * (int32_t)cx.d2[e * 24u + f];
            }
            if (s != 0) { zero_ok = false; break; }
        }
    }

    // 2. Exact integer Smith Normal Form of `d_1` and `d_2`
    int64_t M1[32][32], M2[32][32];
    for (uint32_t r = 0u; r < 32u; ++r) {
        for (uint32_t c = 0u; c < 32u; ++c) {
            M1[r][c] = (r < nV && c < nE) ? (int64_t)cx.d1[r * 32u + c] : 0LL;
            M2[r][c] = (r < nE && c < nF) ? (int64_t)cx.d2[r * 24u + c] : 0LL;
        }
    }
    uint32_t rk1_z = 0u, tc1 = 0u, tf1 = 0u;
    uint32_t rk2_z = 0u, tc2 = 0u, tf2 = 0u;
    exact_smith_reduce(M1, nV, nE, rk1_z, tc1, tf1);
    if (nF > 0u) exact_smith_reduce(M2, nE, nF, rk2_z, tc2, tf2);

    uint32_t b0_z = nV - rk1_z;
    uint32_t b1_z = (nE - rk1_z) - rk2_z;
    uint32_t b2_z = nF - rk2_z;

    // 3. Exact GF(2) ranks of `d_1` and `d_2`
    uint32_t rk1_f2 = gf2_rank_mat(cx.d1, nV, 32u, nE);
    uint32_t rk2_f2 = (nF > 0u) ? gf2_rank_mat(cx.d2, nE, 24u, nF) : 0u;
    uint32_t b0_f2 = nV - rk1_f2;
    uint32_t b1_f2 = (nE - rk1_f2) - rk2_f2;
    uint32_t b2_f2 = nF - rk2_f2;

    int32_t chi_geom = (int32_t)nV - (int32_t)nE + (int32_t)nF;
    int32_t chi_z    = (int32_t)b0_z - (int32_t)b1_z + (int32_t)b2_z;
    int32_t chi_f2   = (int32_t)b0_f2 - (int32_t)b1_f2 + (int32_t)b2_f2;

    W4CHomologyOut o{};
    o.complex_idx = gid;
    o.chain_zero_ok = zero_ok ? 1u : 0u;
    o.euler_poincare_ok = (zero_ok && chi_geom == chi_z && chi_geom == chi_f2) ? 1u : 0u;
    o.beta0_z = (uint8_t)b0_z;
    o.beta1_z = (uint8_t)b1_z;
    o.beta2_z = (uint8_t)b2_z;
    o.beta0_f2 = (uint8_t)b0_f2;
    o.beta1_f2 = (uint8_t)b1_f2;
    o.beta2_f2 = (uint8_t)b2_f2;
    o.euler_char = (int16_t)chi_geom;
    o.torsion_h1_count = (uint16_t)tc2;
    o.torsion_h1_first = (uint16_t)tf2;
    o.rank_d1_z = (uint16_t)rk1_z;
    o.rank_d2_z = (uint16_t)rk2_z;
    p.out[gid] = o;
}

KERNEL void k_w4c_smith_homology(ParamsW4CSmith p) {
    uint64_t tid = W4_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w4c_smith_one((uint32_t)tid, p);
}

#if defined(W4_HOST_MAIN)
int main(int argc, char** argv) {
    if (argc < 4) return 2;
    std::string mode = argv[1];
    FILE* fi = std::fopen(argv[2], "rb");
    if (!fi) return 3;
    std::fseek(fi, 0, SEEK_END);
    size_t sz = (size_t)std::ftell(fi);
    std::fseek(fi, 0, SEEK_SET);
    std::vector<uint8_t> buf(sz);
    if (sz > 0 && std::fread(buf.data(), 1, sz, fi) != sz) { std::fclose(fi); return 4; }
    std::fclose(fi);

    FILE* fo = std::fopen(argv[3], "wb");
    if (!fo) return 5;

    if (mode == "w4a_fca") {
        uint32_t hdr[2]; std::memcpy(hdr, buf.data(), 8);
        uint32_t n_models = hdr[0], count = hdr[1];
        const uint32_t* laws = reinterpret_cast<const uint32_t*>(buf.data() + 8);
        std::vector<W4AFcaOut> out(count);
        ParamsW4AFca p{laws, out.data(), n_models, count};
        for (uint32_t i = 0u; i < count; ++i) run_w4a_fca_one(i, p);
        std::fwrite(out.data(), sizeof(W4AFcaOut), count, fo);
    } else if (mode == "w4b_chain") {
        uint32_t hdr[2]; std::memcpy(hdr, buf.data(), 8);
        uint32_t start_idx = hdr[0], count = hdr[1];
        const uint8_t* cells20 = buf.data() + 8;
        std::vector<W4BChainOut> out(count);
        ParamsW4BChain p{cells20, out.data(), start_idx, count};
        for (uint32_t i = 0u; i < count; ++i) run_w4b_chain_one(i, p);
        std::fwrite(out.data(), sizeof(W4BChainOut), count, fo);
    } else if (mode == "w4c_smith") {
        uint32_t hdr[2]; std::memcpy(hdr, buf.data(), 8);
        uint32_t count = hdr[0];
        const W4CComplexIn* cxs = reinterpret_cast<const W4CComplexIn*>(buf.data() + 8);
        std::vector<W4CHomologyOut> out(count);
        ParamsW4CSmith p{cxs, out.data(), count, 0u};
        for (uint32_t i = 0u; i < count; ++i) run_w4c_smith_one(i, p);
        std::fwrite(out.data(), sizeof(W4CHomologyOut), count, fo);
    } else {
        std::fclose(fo);
        return 6;
    }

    std::fclose(fo);
    return 0;
}
#endif
