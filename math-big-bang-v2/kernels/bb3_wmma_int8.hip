// SILICON-GENESIS Phase 3A — Pure-Silicon gfx1100 INT8 WMMA GEMM & Fused Re-Quantization Kernel
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32, v_wmma_i32_16x16x16_iu8).
// Hard Cert-Plane Laws:
//   * ZERO floating-point types, literals, ops, or BF16 instructions.
//   * ZERO scratch spills (.private_segment_fixed_size == 0, .uses_dynamic_stack == false).
//   * ZERO hardware integer divisions (tiles_n_log2 bitmask indexing only).
//   * .wavefront_size == 32, .vgpr_count <= 96, .group_segment_fixed_size <= 32768.
//   * 100% bit-exact parity with pure-integer CPU reference across arbitrary (M, N, K),
//     K in {16, 4096}, {-128, 127} extrema, scale_q16 > 0, shift_bits, shift_i8, and relu_flag.
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//       -std=c++17 -Wall -Wextra -Werror kernels/bb3_wmma_int8.hip \
//       -o E:\math-big-bang-v2\hsaco\bb3_wmma_int8.hsaco

#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(32, 32)))

typedef signed char        int8_t;
typedef unsigned char      uint8_t;
typedef short              int16_t;
typedef unsigned short     uint16_t;
typedef int                int32_t;
typedef unsigned int       uint32_t;
typedef long long          int64_t;
typedef unsigned long long uint64_t;
typedef unsigned long long uintptr_t;

typedef int32_t i32x4 __attribute__((ext_vector_type(4)));
typedef int32_t i32x8 __attribute__((ext_vector_type(8)));

static constexpr int64_t I32_MIN_64 = -2147483648LL;
static constexpr int64_t I32_MAX_64 =  2147483647LL;

DEV uint32_t pack4_i8_full(const int8_t* p) {
    uint32_t b0 = (uint32_t)(uint8_t)p[0];
    uint32_t b1 = (uint32_t)(uint8_t)p[1];
    uint32_t b2 = (uint32_t)(uint8_t)p[2];
    uint32_t b3 = (uint32_t)(uint8_t)p[3];
    return b0 | (b1 << 8u) | (b2 << 16u) | (b3 << 24u);
}

DEV uint32_t pack4_i8_bounded(const int8_t* p, uint32_t off, uint32_t rem) {
    uint32_t b0 = (off + 0u < rem) ? (uint32_t)(uint8_t)p[off + 0u] : 0u;
    uint32_t b1 = (off + 1u < rem) ? (uint32_t)(uint8_t)p[off + 1u] : 0u;
    uint32_t b2 = (off + 2u < rem) ? (uint32_t)(uint8_t)p[off + 2u] : 0u;
    uint32_t b3 = (off + 3u < rem) ? (uint32_t)(uint8_t)p[off + 3u] : 0u;
    return b0 | (b1 << 8u) | (b2 << 16u) | (b3 << 24u);
}

// Load 16 consecutive int8 elements of matrix[row, k0..k0+15] with exact zero-padding for OOB.
DEV i32x4 load_row_k16(
    const int8_t* mat,
    uint32_t row,
    uint32_t rows,
    uint32_t k0,
    uint32_t K
) {
    if (row >= rows) {
        return i32x4{0, 0, 0, 0};
    }
    const uint64_t base = (uint64_t)row * (uint64_t)K + (uint64_t)k0;
    const int8_t* p = mat + base;
    if (k0 + 16u <= K) {
        if ((((uintptr_t)p) & 3ULL) == 0ULL) {
            const int32_t* p32 = reinterpret_cast<const int32_t*>(p);
            return i32x4{p32[0], p32[1], p32[2], p32[3]};
        }
        return i32x4{
            (int32_t)pack4_i8_full(p + 0u),
            (int32_t)pack4_i8_full(p + 4u),
            (int32_t)pack4_i8_full(p + 8u),
            (int32_t)pack4_i8_full(p + 12u)
        };
    }
    uint32_t rem = (k0 < K) ? (K - k0) : 0u;
    return i32x4{
        (int32_t)pack4_i8_bounded(p, 0u, rem),
        (int32_t)pack4_i8_bounded(p, 4u, rem),
        (int32_t)pack4_i8_bounded(p, 8u, rem),
        (int32_t)pack4_i8_bounded(p, 12u, rem)
    };
}

// Exact arithmetic floor right-shift by s in [1..62] matching Python's `x >> s` bit-for-bit.
DEV int64_t floor_rshift_i64(int64_t x, uint32_t s) {
    if (x >= 0LL) {
        return (int64_t)((uint64_t)x >> s);
    }
    uint64_t mag = (uint64_t)(-(x + 1LL));
    return -(int64_t)((mag >> s) + 1ULL);
}

DEV int64_t clamp_i32_64(int64_t x) {
    if (x < I32_MIN_64) return I32_MIN_64;
    if (x > I32_MAX_64) return I32_MAX_64;
    return x;
}

DEV int8_t clamp_i8(int64_t x) {
    if (x < -128LL) return (int8_t)(-128);
    if (x > 127LL) return (int8_t)127;
    return (int8_t)x;
}

// Compute 16x16 INT8xINT8->INT32 tile D = A[tile_m*16.., :] * W[tile_n*16.., :]^T via gfx1100 WMMA.
// In Wave32 RDNA3 WMMA:
//   - a_frag in lane l holds row (l & 15) of A (16 int8 elements along K), replicated across halves.
//   - b_frag in lane l holds row (l & 15) of W (i.e. col (l & 15) of W^T), replicated across halves.
//   - d_frag[i] in lane l holds output element (row = (i * 2) + (l >> 4), col = (l & 15)).
DEV i32x8 wmma_tile_16x16_i8(
    const int8_t* A,
    const int8_t* W,
    uint32_t M,
    uint32_t N,
    uint32_t K,
    uint32_t m_base,
    uint32_t n_base,
    uint32_t lane
) {
    const uint32_t lane_mod16 = lane & 15u;
    const uint32_t a_row = m_base + lane_mod16;
    const uint32_t w_row = n_base + lane_mod16;

    i32x8 acc = {0, 0, 0, 0, 0, 0, 0, 0};
    for (uint32_t k0 = 0u; k0 < K; k0 += 16u) {
        i32x4 a_vec = load_row_k16(A, a_row, M, k0, K);
        i32x4 b_vec = load_row_k16(W, w_row, N, k0, K);
        acc = __builtin_amdgcn_wmma_i32_16x16x16_iu8_w32(
            true, a_vec, true, b_vec, acc, false
        );
    }
    return acc;
}

// Kernel 1: Exact INT8 x INT8 -> INT32 GEMM (D[m, n] = bias[n] + sum_k A[m, k] * W[n, k]).
// Supports arbitrary M, N, K (including non-multiples of 16) with zero OOB accesses.
KERNEL void bb3_wmma_gemm_i8_i32(
    const int8_t* A,
    const int8_t* W,
    const int32_t* bias,
    int32_t* D,
    uint32_t M,
    uint32_t N,
    uint32_t K,
    uint32_t tiles_m,
    uint32_t tiles_n,
    uint32_t tiles_n_log2
) {
    const uint32_t wg = __builtin_amdgcn_workgroup_id_x();
    const uint32_t tile_n = wg & ((1u << tiles_n_log2) - 1u);
    const uint32_t tile_m = wg >> tiles_n_log2;
    if (tile_n >= tiles_n || tile_m >= tiles_m) {
        return;
    }

    const uint32_t lane = __builtin_amdgcn_workitem_id_x();
    const uint32_t m_base = tile_m << 4u;
    const uint32_t n_base = tile_n << 4u;

    i32x8 acc = wmma_tile_16x16_i8(A, W, M, N, K, m_base, n_base, lane);

    const uint32_t col = n_base + (lane & 15u);
    if (col >= N) {
        return;
    }
    const int64_t b_val = (bias != nullptr) ? (int64_t)bias[col] : 0LL;
    const uint32_t half = lane >> 4u;

    #pragma unroll
    for (uint32_t i = 0u; i < 8u; ++i) {
        const uint32_t row = m_base + (i << 1u) + half;
        if (row < M) {
            int64_t total = clamp_i32_64((int64_t)acc[i] + b_val);
            D[(uint64_t)row * (uint64_t)N + (uint64_t)col] = (int32_t)total;
        }
    }
}

// Kernel 2: Fused INT8 WMMA Linear + Bias + Optional ReLU + Exact INT8_Q16 Re-Quantization.
// Exact integer formula per output element (row, col):
//   acc_total = clamp_i32(wmma_dot(A[row,:], W[col,:]) + bias[col])
//   if (out_i32 != nullptr) out_i32[row, col] = (int32_t)acc_total
//   val       = (relu_flag != 0 && acc_total < 0) ? 0 : acc_total
//   prod      = val * (int64_t)(scale_q16 & 0x7FFFFFFFu)
//   sh        = 16u + (shift_bits & 31u)
//   q         = floor_rshift_i64(prod + (1LL << (sh - 1u)), sh) + (int64_t)shift_i8
//   out_i8[row, col] = clamp_i8(q)
KERNEL void bb3_wmma_forward(
    const int8_t* A,
    const int8_t* W,
    const int32_t* bias,
    int8_t* out_i8,
    int32_t* out_i32,
    uint32_t M,
    uint32_t N,
    uint32_t K,
    uint32_t tiles_m,
    uint32_t tiles_n,
    uint32_t tiles_n_log2,
    uint32_t scale_q16,
    uint32_t shift_bits,
    int32_t shift_i8,
    uint32_t relu_flag
) {
    const uint32_t wg = __builtin_amdgcn_workgroup_id_x();
    const uint32_t tile_n = wg & ((1u << tiles_n_log2) - 1u);
    const uint32_t tile_m = wg >> tiles_n_log2;
    if (tile_n >= tiles_n || tile_m >= tiles_m) {
        return;
    }

    const uint32_t lane = __builtin_amdgcn_workitem_id_x();
    const uint32_t m_base = tile_m << 4u;
    const uint32_t n_base = tile_n << 4u;

    i32x8 acc = wmma_tile_16x16_i8(A, W, M, N, K, m_base, n_base, lane);

    const uint32_t col = n_base + (lane & 15u);
    if (col >= N) {
        return;
    }
    const int64_t b_val = (bias != nullptr) ? (int64_t)bias[col] : 0LL;
    const uint32_t half = lane >> 4u;

    // Mask scale_q16 to [0..0x7FFFFFFF] so |val * scale_q16| <= 2^62 - 2^31 (0 int64 overflow!)
    const int64_t sc = (int64_t)(uint64_t)(scale_q16 & 0x7FFFFFFFu);
    const uint32_t total_shift = 16u + (shift_bits & 31u);
    const int64_t round_half = 1LL << (total_shift - 1u);
    const int64_t zp = (int64_t)shift_i8;

    #pragma unroll
    for (uint32_t i = 0u; i < 8u; ++i) {
        const uint32_t row = m_base + (i << 1u) + half;
        if (row < M) {
            const uint64_t out_idx = (uint64_t)row * (uint64_t)N + (uint64_t)col;
            int64_t val = clamp_i32_64((int64_t)acc[i] + b_val);
            if (out_i32 != nullptr) {
                out_i32[out_idx] = (int32_t)val;
            }
            if (out_i8 != nullptr) {
                if (relu_flag != 0u && val < 0LL) {
                    val = 0LL;
                }
                int64_t prod = val * sc;
                int64_t q = floor_rshift_i64(prod + round_half, total_shift) + zp;
                out_i8[out_idx] = clamp_i8(q);
            }
        }
    }
}
