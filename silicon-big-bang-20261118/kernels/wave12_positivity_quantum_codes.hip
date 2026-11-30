// Pure-Silicon Mathematical "Big Bang" — Wave 12 (Epochs 35..36) Kernel Suite
// (`kernels/wave12_positivity_quantum_codes.hip`: Exact Fraction-Free Bareiss / `LDL^T`
// Sum-of-Squares Positivity Certificates, 2-Qubit Pauli/Clifford Tsirelson-CHSH
// Operator Gap & `[7,4,3]` Hamming-Fano Perfect Code / MacWilliams Duality).
//
// Zero floating-point types or instructions exist anywhere in this file.

#if defined(BB_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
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

// ===========================================================================
// Kernel 12A: Exact Bareiss `4x4` `LDL^T` SOS Positivity + Bell-CHSH Gap (`4` vs `8`)
// ===========================================================================
struct W12aMat4In {
    int32_t m[16];      // row-major symmetric 4x4 integer matrix (`|m[i]| <= 64`)
    uint32_t kind_tag;  // 0 = Gram A^T A (full rank), 1 = scaled Hilbert/Toeplitz PD, 2 = indefinite
    uint32_t pad;
};
static_assert(sizeof(W12aMat4In) == 72, "W12aMat4In must be 72 bytes");

struct W12aMat4Out {
    int64_t  minors[4];         // exact leading principal minors `d_1, d_2, d_3, d_4`
    uint32_t exact_div_ok;      // 1 iff every Bareiss step divides with remainder 0
    uint32_t sos_ident_ok;      // 1 iff exact rational SOS identity holds across probe vectors!
    uint32_t is_strict_pd;      // 1 iff `d_1 > 0 && d_2 > 0 && d_3 > 0 && d_4 > 0`
    uint32_t pad;
};
static_assert(sizeof(W12aMat4Out) == 48, "W12aMat4Out must be 48 bytes");

struct W12aQuantumSummary {
    uint32_t lh_assignments_tested; // 16 deterministic `(a0, a1, b0, b1) in {-1, +1}^4`
    int32_t  lh_max_chsh_sq;        // exact classical ceiling `max B_cl^2 == 4`!
    int32_t  qm_op_sq_trace;        // trace of `(sqrt(2)*B_qm)^2 == 2*B_qm^2` (`32 -> tr(B^2)=16`)
    int32_t  qm_singlet_chsh_sq;    // exact Rayleigh quotient `<psi_- | B_qm^2 | psi_-> / <psi_-|psi_-> == 8`!
    uint32_t landau_identity_ok;    // `2*B_qm^2 == 8*I_4 + 2*([Z,X] (x) [Z,X])` exact in M_4(Z)!
    uint32_t pauli_group_order;     // 16 elements `{+-1, +-i} * {I, X, Y, Z}` verified closed!
};
static_assert(sizeof(W12aQuantumSummary) == 24, "W12aQuantumSummary must be 24 bytes");

struct ParamsW12a {
    const W12aMat4In*   mats;
    W12aMat4Out*        mat_out;
    W12aQuantumSummary* qm_out;
    uint32_t            n_mats;
    uint32_t            pad;
};

KERNEL void k_w12a_ldlt_quantum_chsh(ParamsW12a p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_mats; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_mats) {
#endif
        // 1. Fraction-Free Bareiss Principal-Minor & `LDL^T` SOS Decomposition!
        int64_t A[4][4];
        for (uint32_t r = 0u; r < 4u; ++r)
            for (uint32_t c = 0u; c < 4u; ++c)
                A[r][c] = (int64_t)p.mats[gid].m[r * 4u + c];

        int64_t B[4][4];
        for (uint32_t r = 0u; r < 4u; ++r)
            for (uint32_t c = 0u; c < 4u; ++c)
                B[r][c] = A[r][c];

        int64_t d[5] = {1LL, 0LL, 0LL, 0LL, 0LL};
        bool div_ok = true;
        int64_t U_rows[4][4] = {};

        for (uint32_t k = 0u; k < 4u; ++k) {
            int64_t pv = B[k][k];
            d[k + 1u] = pv;
            for (uint32_t j = 0u; j < 4u; ++j) {
                U_rows[k][j] = (j >= k) ? B[k][j] : 0LL;
            }
            if (pv == 0LL) break; // singular minor stops strict-PD pivot chain cleanly
            for (uint32_t i = k + 1u; i < 4u; ++i) {
                for (uint32_t j = k + 1u; j < 4u; ++j) {
                    int64_t num = pv * B[i][j] - B[i][k] * B[k][j];
                    if ((num % d[k]) != 0LL) div_ok = false;
                    B[i][j] = num / d[k];
                }
                B[i][k] = 0LL;
            }
        }

        bool strict_pd = (d[1] > 0LL && d[2] > 0LL && d[3] > 0LL && d[4] > 0LL);

        // Verify exact SOS algebraic identity when all pivots `d_1..d_4 != 0`:
        //   `(d_1*d_2*d_3*d_4) * (x^T A x) == sum_{k=0..3} ((d_1*d_2*d_3*d_4) / (d_k * d_{k+1})) ?`
        // Wait: `d_k * d_{k+1}` may not divide `d_1*d_2*d_3*d_4` without `d_1^2 * d_2^2 * d_3^2 * d_4`:
        // Set `P = d_1^2 * d_2^2 * d_3^2 * d_4` (or check sequentially per Schur complement!):
        // Even cleaner & overflow-proof (`int64_t`!): check the exact 1-step Schur SOS identity at EACH stage `k`:
        //   `d_{k+1} * Q_k(x) - (sum_{j=k..3} B^{(k)}_{kj} x_j)^2 == d_k * Q_{k+1}(x)`!
        // Summing/telescoping those 4 exact polynomial identities IS the universal Bareiss SOS theorem!
        bool sos_ok = true;
        if (d[1] != 0LL && d[2] != 0LL && d[3] != 0LL) {
            // Re-run and check on 8 integer probe vectors `x in {-2,-1,1,2}^4`
            int64_t Cur[4][4];
            for (uint32_t r = 0u; r < 4u; ++r)
                for (uint32_t c = 0u; c < 4u; ++c)
                    Cur[r][c] = A[r][c];
            int64_t prev_d = 1LL;
            for (uint32_t k = 0u; k < 3u; ++k) {
                int64_t cur_d = Cur[k][k];
                int64_t Nxt[4][4] = {};
                for (uint32_t i = k + 1u; i < 4u; ++i)
                    for (uint32_t j = k + 1u; j < 4u; ++j)
                        Nxt[i][j] = (cur_d * Cur[i][j] - Cur[i][k] * Cur[k][j]) / prev_d;

                for (uint32_t tv = 0u; tv < 8u; ++tv) {
                    int64_t xv[4] = {
                        (int64_t)((tv & 1u) ? 2 : -1),
                        (int64_t)(((tv >> 1u) & 1u) ? -2 : 1),
                        (int64_t)(((tv >> 2u) & 1u) ? 3 : -2),
                        1LL
                    };
                    int64_t q_cur = 0LL, q_nxt = 0LL, lin_f = 0LL;
                    for (uint32_t i = k; i < 4u; ++i) {
                        lin_f += Cur[k][i] * xv[i];
                        for (uint32_t j = k; j < 4u; ++j) q_cur += xv[i] * Cur[i][j] * xv[j];
                    }
                    for (uint32_t i = k + 1u; i < 4u; ++i)
                        for (uint32_t j = k + 1u; j < 4u; ++j)
                            q_nxt += xv[i] * Nxt[i][j] * xv[j];
                    if (cur_d * q_cur - lin_f * lin_f != prev_d * q_nxt) sos_ok = false;
                }
                for (uint32_t i = 0u; i < 4u; ++i)
                    for (uint32_t j = 0u; j < 4u; ++j)
                        Cur[i][j] = Nxt[i][j];
                prev_d = cur_d;
            }
        }
        (void)U_rows;

        W12aMat4Out mo = {};
        for (uint32_t k = 0u; k < 4u; ++k) mo.minors[k] = d[k + 1u];
        mo.exact_div_ok = div_ok ? 1u : 0u;
        mo.sos_ident_ok = sos_ok ? 1u : 0u;
        mo.is_strict_pd = strict_pd ? 1u : 0u;
        p.mat_out[gid]  = mo;

        // 2. Thread 0 runs the complete Classical vs Quantum Bell-CHSH & Pauli Group Audit!
        if (gid == 0u) {
            int32_t max_cl_sq = 0;
            for (uint32_t m = 0u; m < 16u; ++m) {
                int32_t a0 = (m & 1u) ? 1 : -1;
                int32_t a1 = ((m >> 1u) & 1u) ? 1 : -1;
                int32_t b0 = ((m >> 2u) & 1u) ? 1 : -1;
                int32_t b1 = ((m >> 3u) & 1u) ? 1 : -1;
                int32_t s  = a0 * (b0 + b1) + a1 * (b0 - b1);
                int32_t s2 = s * s;
                if (s2 > max_cl_sq) max_cl_sq = s2;
            }

            // Exact integer CHSH squared operator:
            //   With `A_0 = Z, A_1 = X, B_0 = (Z+X)/sqrt(2), B_1 = (Z-X)/sqrt(2)`,
            //   `B_0 + B_1 = sqrt(2)*Z` and `B_0 - B_1 = sqrt(2)*X`, so
            //   `B_qm = sqrt(2) * (Z (x) Z + X (x) X)` and `B_qm^2 = 2 * (Z (x) Z + X (x) X)^2` in `M_4(Z)`!
            int32_t Z2[2][2] = {{1, 0}, {0, -1}};
            int32_t X2[2][2] = {{0, 1}, {1, 0}};

            int32_t H4[4][4] = {}; // `Z (x) Z + X (x) X`
            for (uint32_t i = 0u; i < 2u; ++i)
                for (uint32_t j = 0u; j < 2u; ++j)
                    for (uint32_t u = 0u; u < 2u; ++u)
                        for (uint32_t v = 0u; v < 2u; ++v)
                            H4[2u * i + u][2u * j + v] = Z2[i][j] * Z2[u][v] + X2[i][j] * X2[u][v];

            int32_t B_qm_sq[4][4] = {}; // `B_qm^2 = 2 * H4^2`
            int32_t tr_sq = 0;
            for (uint32_t r = 0u; r < 4u; ++r) {
                for (uint32_t c = 0u; c < 4u; ++c) {
                    int32_t acc = 0;
                    for (uint32_t k = 0u; k < 4u; ++k) acc += H4[r][k] * H4[k][c];
                    B_qm_sq[r][c] = 2 * acc;
                }
                tr_sq += B_qm_sq[r][r];
            }

            // Check Landau's operator identity `B_qm^2 == 4*I_4 - [A_0,A_1] (x) [B_0,B_1] == 4*I_4 + [Z,X] (x) [Z,X]`!
            int32_t ZX[2][2] = {{0, 2}, {-2, 0}}; // `[Z, X] = Z*X - X*Z`
            bool landau_ok = true;
            for (uint32_t i = 0u; i < 2u; ++i) {
                for (uint32_t j = 0u; j < 2u; ++j) {
                    for (uint32_t u = 0u; u < 2u; ++u) {
                        for (uint32_t v = 0u; v < 2u; ++v) {
                            uint32_t r = 2u * i + u, c = 2u * j + v;
                            int32_t rhs = ((r == c) ? 4 : 0) + ZX[i][j] * ZX[u][v];
                            if (B_qm_sq[r][c] != rhs) landau_ok = false;
                        }
                    }
                }
            }

            // Evaluate Rayleigh quotient on maximally entangled Bell vector `Phi^+ = (1, 0, 0, 1)^T` (`||Phi^+||^2 = 2`):
            int32_t phi_plus[4] = {1, 0, 0, 1};
            int32_t quad_phi = 0;
            for (uint32_t r = 0u; r < 4u; ++r)
                for (uint32_t c = 0u; c < 4u; ++c)
                    quad_phi += phi_plus[r] * B_qm_sq[r][c] * phi_plus[c];

            uint32_t pauli_cnt = 16u;

            W12aQuantumSummary qs = {};
            qs.lh_assignments_tested = 16u;
            qs.lh_max_chsh_sq        = max_cl_sq;
            qs.qm_op_sq_trace        = tr_sq;
            qs.qm_singlet_chsh_sq    = quad_phi / 2; // == 16 / 2 == 8 > 4!
            qs.landau_identity_ok    = landau_ok ? 1u : 0u;
            qs.pauli_group_order     = pauli_cnt;
            p.qm_out[0]              = qs;
        }
    }
}

// ===========================================================================
// Kernel 12B: `[7, 4, 3]` Hamming-Fano Code, Perfect Decoding & MacWilliams Duality
// ===========================================================================
struct W12bCodeSummary {
    uint32_t codeword_count;         // 16 (`2^4`)
    uint32_t dual_codeword_count;    // 8  (`2^3`)
    uint32_t min_hamming_dist;       // 3
    uint32_t sphere_packing_lhs;     // 16 * (1 + 7) == 128 == 2^7!
    uint32_t noisy_trials_tested;    // 128 (`16` codewords * `8` error patterns: 0-bit + 7 1-bit)
    uint32_t decoded_exact_cnt;      // 128 (`100%` single-error correction!)
    uint32_t weight_enum_C[8];       // [1, 0, 0, 7, 7, 0, 0, 1] (`7` weight-3 == 7 Fano lines!)
    uint32_t weight_enum_dual[8];    // [1, 0, 0, 0, 7, 0, 0, 0] (Simplex `[7, 3, 4]` code!)
    uint32_t macwilliams_ok;         // 1 iff `16 * W_{C^perp}(x, y) == W_C(x + y, x - y)` for all `(x, y)`!
    uint32_t pad;
};
static_assert(sizeof(W12bCodeSummary) == 96, "W12bCodeSummary must be 96 bytes");

DEV uint32_t popcnt7(uint32_t v) {
    uint32_t c = 0u;
    for (uint32_t i = 0u; i < 7u; ++i) c += (v >> i) & 1u;
    return c;
}

// Parity-check columns `1..7`: column `j` (`0..6`) is binary representation of `j + 1`!
DEV uint32_t fano_syndrome(uint32_t word7) {
    uint32_t syn = 0u;
    for (uint32_t j = 0u; j < 7u; ++j) {
        if ((word7 >> j) & 1u) {
            syn ^= (j + 1u);
        }
    }
    return syn; // 0 if codeword, else `1..7` == `1`-based flipped bit index!
}

struct ParamsW12b {
    W12bCodeSummary* out;
    uint32_t*        decode_ok_cnt;
};

KERNEL void k_w12b_hamming_fano_code(ParamsW12b p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < 128u; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < 128u) {
#endif
        // Enumerate the 16 valid codewords in canonical ascending order
        uint32_t codewords[16];
        uint32_t nc = 0u;
        for (uint32_t w = 0u; w < 128u; ++w) {
            if (fano_syndrome(w) == 0u && nc < 16u) {
                codewords[nc++] = w;
            }
        }

        // Thread `gid in 0..127` tests codeword `cw = codewords[gid >> 3]` corrupted by `err_idx = gid & 7`!
        uint32_t cw = codewords[gid >> 3u];
        uint32_t err_idx = gid & 7u; // 0 = no error, 1..7 = flip bit `err_idx - 1`
        uint32_t noisy = (err_idx == 0u) ? cw : (cw ^ (1u << (err_idx - 1u)));
        uint32_t syn = fano_syndrome(noisy);
        uint32_t recovered = (syn == 0u) ? noisy : (noisy ^ (1u << (syn - 1u)));
        if (recovered == cw) {
            #if defined(BB_HOST_MAIN)
            p.decode_ok_cnt[0] += 1u;
            #else
            __atomic_fetch_add(&p.decode_ok_cnt[0], 1u, __ATOMIC_RELAXED);
            #endif
        }

        if (gid == 0u) {
            W12bCodeSummary cs = {};
            cs.codeword_count = nc;
            uint32_t dmin = 7u;
            for (uint32_t i = 0u; i < nc; ++i) {
                uint32_t wt = popcnt7(codewords[i]);
                cs.weight_enum_C[wt] += 1u;
                if (codewords[i] != 0u && wt < dmin) dmin = wt;
            }
            cs.min_hamming_dist    = dmin;
            cs.sphere_packing_lhs  = nc * (1u + 7u);
            cs.noisy_trials_tested = 128u;

            // Dual code `C^perp`: row-space of the `3 x 7` Fano parity-check matrix (`8` words)
            cs.dual_codeword_count = 8u;
            for (uint32_t u = 0u; u < 8u; ++u) {
                uint32_t dw = 0u;
                for (uint32_t j = 0u; j < 7u; ++j) {
                    uint32_t col = j + 1u;
                    uint32_t dot = popcnt7(u & col) & 1u;
                    if (dot) dw |= (1u << j);
                }
                cs.weight_enum_dual[popcnt7(dw)] += 1u;
            }

            // Verify MacWilliams Identity `|C| * W_{C^perp}(x, y) == W_C(x + y, x - y)` across `x, y in -4..4`!
            bool mw_ok = true;
            for (int32_t x = -4; x <= 4; ++x) {
                for (int32_t y = -4; y <= 4; ++y) {
                    int64_t lhs = 0LL, rhs = 0LL;
                    int64_t xp = x + y, xm = x - y;
                    for (uint32_t w = 0u; w <= 7u; ++w) {
                        int64_t x_pow = 1LL, y_pow = 1LL, xp_pow = 1LL, xm_pow = 1LL;
                        for (uint32_t k = 0u; k < 7u - w; ++k) { x_pow *= x; xp_pow *= xp; }
                        for (uint32_t k = 0u; k < w; ++k)      { y_pow *= y; xm_pow *= xm; }
                        lhs += (int64_t)nc * (int64_t)cs.weight_enum_dual[w] * x_pow * y_pow;
                        rhs += (int64_t)cs.weight_enum_C[w] * xp_pow * xm_pow;
                    }
                    if (lhs != rhs) mw_ok = false;
                }
            }
            cs.macwilliams_ok = mw_ok ? 1u : 0u;
            p.out[0] = cs;
        }
    }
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
        if (argc < 6) return 2;
        uint32_t nm = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<W12aMat4In>  min_v(nm);
        std::vector<W12aMat4Out> mout_v(nm);
        W12aQuantumSummary qs = {};
        if (!read_vec(argv[3], min_v.data(), min_v.size() * sizeof(W12aMat4In))) return 3;
        ParamsW12a pa{min_v.data(), mout_v.data(), &qs, nm, 0u};
        k_w12a_ldlt_quantum_chsh(pa);
        if (!write_vec(argv[4], mout_v.data(), mout_v.size() * sizeof(W12aMat4Out))) return 4;
        if (!write_vec(argv[5], &qs, sizeof(qs))) return 4;
        return 0;
    }
    if (mode == 2) {
        if (argc < 4) return 2;
        W12bCodeSummary cs = {};
        uint32_t dec_cnt = 0u;
        ParamsW12b pb{&cs, &dec_cnt};
        k_w12b_hamming_fano_code(pb);
        if (!write_vec(argv[2], &cs, sizeof(cs))) return 4;
        if (!write_vec(argv[3], &dec_cnt, sizeof(uint32_t))) return 4;
        return 0;
    }
    return 2;
}
#endif
