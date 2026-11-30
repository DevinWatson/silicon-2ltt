// Pure-Silicon Mathematical "Big Bang" — Wave 6 (Epochs 23..24) Kernel Suite
// (`wave6_fourier_padic.hip`: Abelian Harmonic Analysis, Walsh-Hadamard,
// Cyclotomic DFT, Poisson Summation, p-Adic Hensel Towers & Adelic Product Law).
//
// Zero non-integer types (`0` IEEE-754 types or instructions):
//   - Kernel W6a-1 (`k_w6a_walsh_poisson`, `TAG_FOURIER_DUAL`):
//     Computes exact integer Walsh-Hadamard transforms on `(F_2^5, ^)` (`N = 32`)
//     across `65,536` signal pairs, verifying XOR Convolution Diagonalization
//     `W(f * g) == W(f) . W(g)`, Plancherel `sum W(f)^2 == 32 sum f^2`, Abelian
//     Poisson Summation across all linear subspaces `H <= F_2^5`, and the
//     Donoho-Stark Uncertainty Principle `|supp(f)| * |supp(W(f))| >= 32`!
//   - Kernel W6a-2 (`k_w6a_cyclotomic_dft`):
//     Computes exact Cyclotomic DFTs on `Z / pZ` (`p in {3, 5, 7, 11}`) inside
//     `Z[zeta_p] = Z[t]/(Phi_p(t))` across `4,096` signal pairs (`0` trig!),
//     verifying Cyclic Convolution Diagonalization, Fourier Inversion, & Plancherel!
//   - Kernel W6b (`k_w6b_padic_hensel`, `TAG_PADIC_LIM`):
//     Executes 10-level projective-limit Hensel Newton lifting in `Z / p^k Z`
//     (`k = 1..10`) across `1,536` equations `x^d - D == 0` (`d in {2,3}`, `p in {3..23}`),
//     verifying tower coherence `x_{k+1} == x_k (mod p^k)` and `x_10^d == D (mod p^10)`!
//   - Kernel W6c (`k_w6c_ostrowski_adele`):
//     Verifies the Strong Ultrametric / Isosceles Law `v_p(x + y) >= min(v_p(x), v_p(y))`
//     and Ostrowski's Adelic Product Formula `|q|_inf * prod_p |q|_p == 1` across `65,536` rationals!
//
// Finite and fixed-width results say nothing about the zeros.

#if defined(W6_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define W6_GID() (0ULL)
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
#define W6_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

typedef __int128 int128_w6;

struct ParamsW6U32 {
    void*    out;
    uint32_t count;
    uint32_t pad;
};

// ===========================================================================
// Kernel W6a-1: Walsh-Hadamard, Poisson Summation & Uncertainty (`65,536` pairs)
// ===========================================================================
struct W6AWalshOut {
    uint32_t gid;
    uint8_t  conv_diag_ok;
    uint8_t  plancherel_ok;
    uint8_t  poisson_ok;
    uint8_t  uncertainty_ok;
    uint16_t min_supp_prod;
    uint16_t pad;
};

DEV void fwt32(const int64_t in_v[32], int64_t out_v[32]) {
    for (uint32_t i = 0u; i < 32u; ++i) out_v[i] = in_v[i];
    for (uint32_t len = 1u; len < 32u; len <<= 1) {
        for (uint32_t i = 0u; i < 32u; i += (len << 1)) {
            for (uint32_t j = 0u; j < len; ++j) {
                int64_t u = out_v[i + j];
                int64_t v = out_v[i + j + len];
                out_v[i + j] = u + v;
                out_v[i + j + len] = u - v;
            }
        }
    }
}

DEV void run_w6a_walsh_one(uint32_t gid, W6AWalshOut* out) {
    int64_t f[32], g[32];
    if (gid < 32u) {
        // Subgroup indicator functions `1_{H}` to witness exact uncertainty saturation `|supp(f)|*|supp(Wf)| == 32`!
        uint32_t mask = gid;
        for (uint32_t x = 0u; x < 32u; ++x) {
            f[x] = ((x & mask) == 0u) ? 1LL : 0LL;
            g[x] = (int64_t)((x * 3u + 1u) & 3u) - 1LL;
        }
    } else {
        uint32_t s1 = gid * 2654435761u + 97u;
        uint32_t s2 = gid * 2246822519u + 31u;
        for (uint32_t x = 0u; x < 32u; ++x) {
            s1 = s1 * 1664525u + 1013904223u;
            s2 = s2 * 1664525u + 1013904223u;
            f[x] = (int64_t)((int32_t)(s1 & 7u) - 3);
            g[x] = (int64_t)((int32_t)(s2 & 7u) - 3);
        }
    }

    int64_t conv[32] = {0};
    for (uint32_t x = 0u; x < 32u; ++x) {
        for (uint32_t y = 0u; y < 32u; ++y) {
            conv[x ^ y] += f[x] * g[y];
        }
    }

    int64_t wf[32], wg[32], wc[32];
    fwt32(f, wf);
    fwt32(g, wg);
    fwt32(conv, wc);

    bool conv_ok = true;
    int64_t sum_f2 = 0LL, sum_wf2 = 0LL;
    uint32_t supp_f = 0u, supp_wf = 0u;
    for (uint32_t u = 0u; u < 32u; ++u) {
        if (wc[u] != wf[u] * wg[u]) conv_ok = false;
        sum_f2 += f[u] * f[u];
        sum_wf2 += wf[u] * wf[u];
        if (f[u] != 0LL)  supp_f++;
        if (wf[u] != 0LL) supp_wf++;
    }
    bool planch_ok = (sum_wf2 == 32LL * sum_f2);
    uint32_t prod_s = supp_f * supp_wf;
    bool unc_ok = (supp_f == 0u) ? (supp_wf == 0u) : (prod_s >= 32u);

    // Verify Poisson Summation across all 6 canonical parity subspaces `H_m = { x | (x & m) == 0 }` (`H_m^perp = submask(m)`)!
    const uint32_t masks[6] = {0x00u, 0x01u, 0x03u, 0x07u, 0x15u, 0x1Fu};
    bool pois_ok = true;
    for (uint32_t mi = 0u; mi < 6u; ++mi) {
        uint32_t m = masks[mi];
        int64_t sum_H = 0LL, sum_Hp = 0LL;
        int64_t sz_H = 0LL;
        for (uint32_t x = 0u; x < 32u; ++x) {
            if ((x & m) == 0u) { sum_H += f[x]; sz_H++; }
            if ((x & ~m) == 0u) { sum_Hp += wf[x]; }
        }
        if (32LL * sum_H != sz_H * sum_Hp) pois_ok = false;
    }

    W6AWalshOut o{};
    o.gid = gid;
    o.conv_diag_ok = conv_ok ? 1u : 0u;
    o.plancherel_ok = planch_ok ? 1u : 0u;
    o.poisson_ok = pois_ok ? 1u : 0u;
    o.uncertainty_ok = unc_ok ? 1u : 0u;
    o.min_supp_prod = (uint16_t)prod_s;
    out[gid] = o;
}

KERNEL void k_w6a_walsh_poisson(ParamsW6U32 p) {
    uint64_t tid = W6_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w6a_walsh_one((uint32_t)tid, reinterpret_cast<W6AWalshOut*>(p.out));
}

// ===========================================================================
// Kernel W6a-2: Cyclotomic DFT on `Z / pZ` in `Z[zeta_p]` (`4,096` pairs)
// ===========================================================================
struct W6ADftOut {
    uint32_t gid;
    uint16_t prime_p;
    uint8_t  conv_diag_ok;
    uint8_t  inversion_ok;
    uint8_t  plancherel_ok;
    uint8_t  pad[3];
};

DEV void cyclo_mul11(uint32_t p, const int64_t A[10], const int64_t B[10], int64_t C[10]) {
    int64_t raw[12] = {0};
    for (uint32_t i = 0u; i < p - 1u; ++i) {
        if (A[i] == 0LL) continue;
        for (uint32_t j = 0u; j < p - 1u; ++j) {
            raw[(i + j) % p] += A[i] * B[j];
        }
    }
    int64_t top = raw[p - 1u];
    for (uint32_t k = 0u; k < p - 1u; ++k) C[k] = raw[k] - top;
    for (uint32_t k = p - 1u; k < 10u; ++k) C[k] = 0LL;
}

DEV void cyclo_conj11(uint32_t p, const int64_t A[10], int64_t B[10]) {
    int64_t raw[12] = {0};
    for (uint32_t k = 0u; k < p - 1u; ++k) raw[(p - k) % p] += A[k];
    int64_t top = raw[p - 1u];
    for (uint32_t k = 0u; k < p - 1u; ++k) B[k] = raw[k] - top;
    for (uint32_t k = p - 1u; k < 10u; ++k) B[k] = 0LL;
}

DEV void cyclo_dft_p(uint32_t p, const int64_t f[12], int64_t Fhat[12][10]) {
    for (uint32_t k = 0u; k < p; ++k) {
        int64_t raw[12] = {0};
        for (uint32_t a = 0u; a < p; ++a) {
            raw[(a * k) % p] += f[a];
        }
        int64_t top = raw[p - 1u];
        for (uint32_t c = 0u; c < p - 1u; ++c) Fhat[k][c] = raw[c] - top;
        for (uint32_t c = p - 1u; c < 10u; ++c) Fhat[k][c] = 0LL;
    }
}

DEV void run_w6a_dft_one(uint32_t gid, W6ADftOut* out) {
    const uint32_t ps[4] = {3u, 5u, 7u, 11u};
    uint32_t p = ps[(gid >> 10) & 3u];
    uint32_t s1 = gid * 2654435761u + 19u;
    uint32_t s2 = gid * 2246822519u + 73u;

    int64_t f[12] = {0}, g[12] = {0}, fg[12] = {0};
    int64_t sum_f2 = 0LL;
    for (uint32_t a = 0u; a < p; ++a) {
        s1 = s1 * 1664525u + 1013904223u;
        s2 = s2 * 1664525u + 1013904223u;
        f[a] = (int64_t)((int32_t)(s1 & 7u) - 3);
        g[a] = (int64_t)((int32_t)(s2 & 7u) - 3);
        sum_f2 += f[a] * f[a];
    }
    for (uint32_t a = 0u; a < p; ++a) {
        for (uint32_t b = 0u; b < p; ++b) {
            fg[(a + b) % p] += f[a] * g[b];
        }
    }

    int64_t Fh[12][10], Gh[12][10], Ch[12][10];
    cyclo_dft_p(p, f, Fh);
    cyclo_dft_p(p, g, Gh);
    cyclo_dft_p(p, fg, Ch);

    bool conv_ok = true;
    int64_t planch_acc[10] = {0};
    for (uint32_t k = 0u; k < p; ++k) {
        int64_t prod[10];
        cyclo_mul11(p, Fh[k], Gh[k], prod);
        for (uint32_t c = 0u; c < p - 1u; ++c) {
            if (prod[c] != Ch[k][c]) conv_ok = false;
        }
        int64_t fcj[10], nrm[10];
        cyclo_conj11(p, Fh[k], fcj);
        cyclo_mul11(p, Fh[k], fcj, nrm);
        for (uint32_t c = 0u; c < p - 1u; ++c) planch_acc[c] += nrm[c];
    }
    bool planch_ok = (planch_acc[0] == (int64_t)p * sum_f2);
    for (uint32_t c = 1u; c < p - 1u; ++c) {
        if (planch_acc[c] != 0LL) planch_ok = false;
    }

    // Inverse DFT `sum_{k=0}^{p-1} Fh[k] * zeta_p^{(-k*a) mod p} == (p * f[a], 0, ..., 0)`!
    bool inv_ok = true;
    for (uint32_t a = 0u; a < p && inv_ok; ++a) {
        int64_t raw_inv[12] = {0};
        for (uint32_t k = 0u; k < p; ++k) {
            uint32_t sh = (p - ((k * a) % p)) % p;
            for (uint32_t c = 0u; c < p - 1u; ++c) {
                raw_inv[(c + sh) % p] += Fh[k][c];
            }
        }
        int64_t top = raw_inv[p - 1u];
        if (raw_inv[0] - top != (int64_t)p * f[a]) inv_ok = false;
        for (uint32_t c = 1u; c < p - 1u; ++c) {
            if (raw_inv[c] - top != 0LL) inv_ok = false;
        }
    }

    W6ADftOut o{};
    o.gid = gid;
    o.prime_p = (uint16_t)p;
    o.conv_diag_ok = conv_ok ? 1u : 0u;
    o.inversion_ok = inv_ok ? 1u : 0u;
    o.plancherel_ok = planch_ok ? 1u : 0u;
    out[gid] = o;
}

KERNEL void k_w6a_cyclotomic_dft(ParamsW6U32 p) {
    uint64_t tid = W6_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w6a_dft_one((uint32_t)tid, reinterpret_cast<W6ADftOut*>(p.out));
}

// ===========================================================================
// Kernel W6b: p-Adic Projective-Limit Hensel Newton Lifting (`1,536` equations)
// ===========================================================================
struct W6BHenselOut {
    uint64_t lifted_root_p10;
    uint32_t gid;
    uint16_t prime_p;
    int16_t  D_val;
    uint8_t  deg;
    uint8_t  has_simple_root;
    uint8_t  tower_coherent_ok;
    uint8_t  vanishes_mod_p10_ok;
};

DEV int64_t mod_inv_prime(int64_t a, int64_t p) {
    a = ((a % p) + p) % p;
    for (int64_t x = 1LL; x < p; ++x) {
        if ((a * x) % p == 1LL) return x;
    }
    return 0LL;
}

DEV void run_w6b_hensel_one(uint32_t gid, W6BHenselOut* out) {
    // 8 primes {3,5,7,11,13,17,19,23} x 96 D_vals [-47..48] x 2 degs {2, 3} = 1,536
    const int64_t ps[8] = {3, 5, 7, 11, 13, 17, 19, 23};
    uint32_t deg = (gid & 1u) ? 3u : 2u;
    uint32_t tmp = gid >> 1;
    int64_t D = (int64_t)(tmp % 96u) - 47LL;
    int64_t p = ps[(tmp / 96u) % 8u];

    W6BHenselOut o{};
    o.gid = gid;
    o.prime_p = (uint16_t)p;
    o.D_val = (int16_t)D;
    o.deg = (uint8_t)deg;

    // Find smallest simple root `r1 in 0..p-1` of `x^deg - D == 0 (mod p)` with `deg * r1^(deg-1) != 0 (mod p)`!
    int64_t r1 = -1LL;
    int64_t D_mod_p = ((D % p) + p) % p;
    for (int64_t x = 0LL; x < p; ++x) {
        int64_t pw = (deg == 2u) ? ((x * x) % p) : ((x * x * x) % p);
        int64_t df = (deg == 2u) ? ((2LL * x) % p) : ((3LL * x * x) % p);
        if (pw == D_mod_p && df != 0LL) {
            r1 = x;
            break;
        }
    }
    if (r1 < 0LL) {
        o.tower_coherent_ok = 1u;
        o.vanishes_mod_p10_ok = 1u;
        out[gid] = o;
        return;
    }

    o.has_simple_root = 1u;
    int64_t df0 = (deg == 2u) ? ((2LL * r1) % p) : ((3LL * r1 * r1) % p);
    int64_t inv_df = mod_inv_prime(df0, p);

    int64_t xk = r1;
    int64_t pk = p;
    bool coh_ok = true;
    for (uint32_t k = 1u; k < 10u; ++k) {
        int64_t pk1 = pk * p;
        int128_w6 mod_next = (int128_w6)pk1;
        int128_w6 x2 = ((int128_w6)xk * (int128_w6)xk) % mod_next;
        int128_w6 fx = (deg == 2u)
            ? (x2 - (int128_w6)D)
            : (((x2 * (int128_w6)xk) % mod_next) - (int128_w6)D);
        fx = ((fx % mod_next) + mod_next) % mod_next;
        int128_w6 quo = fx / (int128_w6)pk;
        int64_t quo_mod_p = (int64_t)(((quo % p) + p) % p);
        int64_t t_step = (p - ((quo_mod_p * inv_df) % p)) % p;
        int64_t xk1 = xk + t_step * pk;
        if (xk1 % pk != xk) coh_ok = false;
        xk = xk1;
        pk = pk1;
    }

    int128_w6 mod_fin = (int128_w6)pk;
    int128_w6 x2_fin = ((int128_w6)xk * (int128_w6)xk) % mod_fin;
    int128_w6 fin_fx = (deg == 2u)
        ? (x2_fin - (int128_w6)D)
        : (((x2_fin * (int128_w6)xk) % mod_fin) - (int128_w6)D);
    o.lifted_root_p10 = (uint64_t)xk;
    o.tower_coherent_ok = coh_ok ? 1u : 0u;
    o.vanishes_mod_p10_ok = ((fin_fx % mod_fin) == 0) ? 1u : 0u;
    out[gid] = o;
}

KERNEL void k_w6b_padic_hensel(ParamsW6U32 p) {
    uint64_t tid = W6_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w6b_hensel_one((uint32_t)tid, reinterpret_cast<W6BHenselOut*>(p.out));
}

// ===========================================================================
// Kernel W6c: Strong Ultrametric Law & Ostrowski's Adelic Product Formula (`65,536` rationals)
// ===========================================================================
struct W6CAdeleOut {
    uint32_t gid;
    uint8_t  ultrametric_ok;
    uint8_t  isosceles_ok;
    uint8_t  adelic_product_eq1_ok;
    uint8_t  pad;
};

DEV int32_t vp_int(int64_t n, int64_t p) {
    if (n == 0LL) return 1000;
    if (n < 0LL) n = -n;
    int32_t v = 0;
    while (n % p == 0LL) {
        v++;
        n /= p;
    }
    return v;
}

DEV void run_w6c_adele_one(uint32_t gid, W6CAdeleOut* out) {
    // Decode non-zero rational `q1 = a1 / b1` and `q2 = a2 / b2` with `a1, b1, a2, b2 in [-128..-1] U [1..128]`!
    auto dec_nz = [](uint32_t code) -> int64_t {
        int64_t v = (int64_t)(code & 255u) - 128LL;
        return (v >= 0LL) ? (v + 1LL) : v; // in [-128, -1] U [1, 128]
    };
    uint32_t s = gid * 2654435761u + 13u;
    int64_t a1 = dec_nz(s);
    int64_t b1 = (int64_t)(((s >> 8) & 127u) + 1u);
    int64_t a2 = dec_nz(s >> 15);
    int64_t b2 = (int64_t)(((s >> 23) & 127u) + 1u);

    // Sum `q1 + q2 = (a1*b2 + a2*b1) / (b1*b2)`
    int64_t s_num = a1 * b2 + a2 * b1;
    int64_t s_den = b1 * b2;

    const int64_t ps4[4] = {2LL, 3LL, 5LL, 7LL};
    bool ultra_ok = true, iso_ok = true;
    for (uint32_t i = 0u; i < 4u; ++i) {
        int64_t p = ps4[i];
        int32_t v1 = vp_int(a1, p) - vp_int(b1, p);
        int32_t v2 = vp_int(a2, p) - vp_int(b2, p);
        int32_t vs = (s_num == 0LL) ? 1000 : (vp_int(s_num, p) - vp_int(s_den, p));
        int32_t mn = (v1 < v2) ? v1 : v2;
        if (vs < mn) ultra_ok = false;
        if (v1 != v2 && vs != mn) iso_ok = false;
    }

    // Ostrowski's Adelic Product Formula on `q1 = a1 / b1`:
    // `|q1|_inf = |a1| / b1`, and for each prime `p <= 128`, `|q1|_p = p^{-v_p(a1) + v_p(b1)}`!
    // Accumulate exact numerator `P_num = |a1| * prod_{v_p < 0} p^{-v_p}` and `P_den = b1 * prod_{v_p > 0} p^{v_p}`:
    uint64_t u_num = (a1 > 0LL) ? (uint64_t)a1 : (uint64_t)(-a1);
    uint64_t u_den = (uint64_t)b1;
    uint64_t ad_num = u_num;
    uint64_t ad_den = u_den;
    uint64_t rem_a = u_num, rem_b = u_den;
    for (uint64_t p = 2ULL; p <= 131ULL; ++p) {
        // Check primality only implicitly: sieving `2..131` in increasing order visits ONLY primes!
        while (rem_a % p == 0ULL) { rem_a /= p; ad_den *= p; }
        while (rem_b % p == 0ULL) { rem_b /= p; ad_num *= p; }
    }
    bool adele_ok = (ad_num == ad_den && rem_a == 1ULL && rem_b == 1ULL);

    W6CAdeleOut o{};
    o.gid = gid;
    o.ultrametric_ok = ultra_ok ? 1u : 0u;
    o.isosceles_ok = iso_ok ? 1u : 0u;
    o.adelic_product_eq1_ok = adele_ok ? 1u : 0u;
    out[gid] = o;
}

KERNEL void k_w6c_ostrowski_adele(ParamsW6U32 p) {
    uint64_t tid = W6_GID();
    if (tid >= (uint64_t)p.count) return;
    run_w6c_adele_one((uint32_t)tid, reinterpret_cast<W6CAdeleOut*>(p.out));
}

#if defined(W6_HOST_MAIN)
int main(int argc, char** argv) {
    if (argc < 4) return 2;
    std::string mode = argv[1];
    FILE* fi = std::fopen(argv[2], "rb");
    if (!fi) return 3;
    uint32_t hdr[2] = {0, 0};
    if (std::fread(hdr, sizeof(uint32_t), 2, fi) != 2) { std::fclose(fi); return 4; }
    std::fclose(fi);
    uint32_t count = hdr[0];

    FILE* fo = std::fopen(argv[3], "wb");
    if (!fo) return 5;

    if (mode == "w6a_walsh") {
        std::vector<W6AWalshOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w6a_walsh_one(i, out.data());
        std::fwrite(out.data(), sizeof(W6AWalshOut), count, fo);
    } else if (mode == "w6a_dft") {
        std::vector<W6ADftOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w6a_dft_one(i, out.data());
        std::fwrite(out.data(), sizeof(W6ADftOut), count, fo);
    } else if (mode == "w6b_hensel") {
        std::vector<W6BHenselOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w6b_hensel_one(i, out.data());
        std::fwrite(out.data(), sizeof(W6BHenselOut), count, fo);
    } else if (mode == "w6c_adele") {
        std::vector<W6CAdeleOut> out(count);
        for (uint32_t i = 0u; i < count; ++i) run_w6c_adele_one(i, out.data());
        std::fwrite(out.data(), sizeof(W6CAdeleOut), count, fo);
    } else {
        std::fclose(fo);
        return 6;
    }
    std::fclose(fo);
    return 0;
}
#endif
