#ifndef R2_ABI_H_INCLUDED
#define R2_ABI_H_INCLUDED

// ============================================================================
// Math Big Bang v2 - Round 2 Frozen Native GPU/CPU ABI Contract (R2_ABI_V1)
// ============================================================================
// Pure-silicon integer contract shared verbatim by:
//   * r2_harvester.cpp  (native Windows/HIP dual-stream host driver)
//   * r2_hunt_a_pvsnp.hip (Hunt A: PvsNP B2/U2/Rung-4 harvester, hunt_id = 1)
//   * r2_hunt_b_rhmin.hip (Hunt B: RH-Min carry/Beurling/Weil harvester, hunt_id = 2)
//   * r2_hunt_c_alien.hip (Hunt C: Alien 1M-genome INT8 WMMA harvester, hunt_id = 3)
//   * cert_hunt_{a,b,c}.py (Async CPU certifiers reading .r2q queue files)
//
// Strictly ZERO floating-point types, headers, or literals.
// Compiles cleanly under both host C++17 (g++/clang++) and AMDGCN HIP
// (`hipcc --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17`).
//
// Exact Python `struct` format strings (little-endian, zero-float):
//   R2DispatchConfig  (128 B): "<QIIQQQIIIIQQQ4Q16x"
//   R2BatchStats      ( 64 B): "<8Q"
//   R2CandidateRecord (256 B): "<QQQIIqqQQ24Q"
//   R2QueueFileHeader (128 B): "<QIIIIQQQQQQ32s2Q8x"
//
// Atomic queue file layout (.r2q):
//   [R2QueueFileHeader (128 B)]
//   [R2BatchStats      ( 64 B)]
//   [record_count * R2CandidateRecord (256 B each)]
//   [blake3_256(all preceding bytes)  ( 32 B)]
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
#include <stddef.h>
#include <stdint.h>
#endif

static constexpr uint64_t R2_ABI_MAGIC            = 0x3156494241325200ULL;
static constexpr uint64_t R2_QUEUE_FILE_MAGIC     = 0x3156513252424200ULL;

static constexpr uint32_t R2_HUNT_ID_PVSNP        = 1u;
static constexpr uint32_t R2_HUNT_ID_RHMIN        = 2u;
static constexpr uint32_t R2_HUNT_ID_ALIEN        = 3u;

static constexpr uint32_t R2_PAYLOAD_U64_COUNT    = 24u;
static constexpr uint64_t R2_SLOT_VRAM_CAP_BYTES  = 6442450944ULL; // 6 GiB
static constexpr uint64_t R2_SYNC_HARD_STOP_NS    = 1500000000ULL; // 1500 ms

// ----------------------------------------------------------------------------
// 1. R2DispatchConfig (128 bytes exact, 64-byte aligned)
// ----------------------------------------------------------------------------
// Note: Host MUST zero-initialize the full 128-byte struct (including trailing
// 16 bytes of alignas(64) padding after reserved[4]) before uploading to device.
struct alignas(64) R2DispatchConfig {
    uint64_t abi_magic;        // Must equal R2_ABI_MAGIC
    uint32_t hunt_id;          // 1=hunt_a, 2=hunt_b, 3=hunt_c
    uint32_t slot_id;          // 0, 1, or 2
    uint64_t seed_u64;         // Stream-salted deterministic seed
    uint64_t batch_seq;        // Monotonic per-harvester batch sequence number
    uint64_t work_offset;      // Deterministic work counter offset
    uint32_t inner_iters;      // Tunable work iterations per thread/wavefront
    uint32_t grid_blocks;      // Launched 1D grid block count
    uint32_t block_threads;    // Launched 1D threads per block
    uint32_t max_out_records;  // Hard capacity of out_records buffer
    uint64_t arena_bytes;      // Size in bytes of state_arena for this stream
    uint64_t const_bytes;      // Size in bytes of const_buf (0 if none)
    uint64_t aux_flags;        // Hunt-specific bitflags (0 default)
    uint64_t reserved[4];      // Zero-initialized reserved slots
};

static_assert(sizeof(R2DispatchConfig) == 128u, "R2DispatchConfig must be 128 bytes");
static_assert(alignof(R2DispatchConfig) == 64u, "R2DispatchConfig must be 64-byte aligned");

// ----------------------------------------------------------------------------
// 2. R2BatchStats (64 bytes exact, 64-byte aligned)
// ----------------------------------------------------------------------------
struct alignas(64) R2BatchStats {
    uint64_t evals_completed;  // Total evaluations executed in this dispatch
    uint64_t hits_total;       // Total threshold-passing hits observed
    uint64_t records_emitted;  // Actual count written into out_records (<= max_out_records)
    uint64_t digest_xor_lo;    // Deterministic low 64-bit replay accumulator
    uint64_t digest_xor_hi;    // Deterministic high 64-bit replay accumulator
    uint64_t metric_a;         // Hunt-specific integer telemetry metric A
    uint64_t metric_b;         // Hunt-specific integer telemetry metric B
    uint64_t error_code;       // 0 = OK; non-zero = kernel-detected invariant fault
};

static_assert(sizeof(R2BatchStats) == 64u, "R2BatchStats must be 64 bytes");
static_assert(alignof(R2BatchStats) == 64u, "R2BatchStats must be 64-byte aligned");

// ----------------------------------------------------------------------------
// 3. R2CandidateRecord (256 bytes exact, 64-byte aligned)
// ----------------------------------------------------------------------------
struct alignas(64) R2CandidateRecord {
    uint64_t seed_u64;                       // Exact stream seed used
    uint64_t batch_seq;                      // Batch sequence that emitted this record
    uint64_t work_id;                        // Exact logical work_id for CPU replay
    uint32_t hunt_id;                        // 1=hunt_a, 2=hunt_b, 3=hunt_c
    uint32_t kind_id;                        // Hunt sub-track / family identifier
    int64_t  score_q16;                      // Fixed-point Q16 primary integer score
    int64_t  secondary_metric;               // Hunt-specific signed integer secondary metric
    uint64_t sig_lo;                         // Low 64 bits of canonical structural signature
    uint64_t sig_hi;                         // High 64 bits of canonical structural signature
    uint64_t payload_u64[R2_PAYLOAD_U64_COUNT]; // Exact packed witness/genome (192 bytes)
};

static_assert(sizeof(R2CandidateRecord) == 256u, "R2CandidateRecord must be 256 bytes");
static_assert(alignof(R2CandidateRecord) == 64u, "R2CandidateRecord must be 64-byte aligned");

// ----------------------------------------------------------------------------
// 4. R2QueueFileHeader (128 bytes exact, 64-byte aligned)
// ----------------------------------------------------------------------------
// Note: Host MUST zero-initialize the full 128-byte struct (including trailing
// 8 bytes of alignas(64) padding after reserved[2]) before hashing/writing.
struct alignas(64) R2QueueFileHeader {
    uint64_t file_magic;        // Must equal R2_QUEUE_FILE_MAGIC
    uint32_t hunt_id;           // 1=hunt_a, 2=hunt_b, 3=hunt_c
    uint32_t slot_id;           // Shared GPU slot index (0..2)
    uint32_t stream_idx;        // Stream index within slot (0 or 1)
    uint32_t record_count;      // Number of R2CandidateRecord structs following stats
    uint64_t seed_u64;          // Stream-salted deterministic seed
    uint64_t batch_seq;         // Monotonic batch sequence number
    uint64_t work_offset;       // Work offset for this batch
    uint64_t kernel_wall_ns;    // Host QPC wall time for dispatch->sync (ns)
    uint64_t dispatch_start_ns; // QPC monotonic timestamp (ns) at launch
    uint64_t dispatch_end_ns;   // QPC monotonic timestamp (ns) at sync complete
    uint8_t  hsaco_blake3[32];  // Official BLAKE3-256 digest of loaded .hsaco
    uint64_t reserved[2];       // Zero-initialized reserved slots
};

static_assert(sizeof(R2QueueFileHeader) == 128u, "R2QueueFileHeader must be 128 bytes");
static_assert(alignof(R2QueueFileHeader) == 64u, "R2QueueFileHeader must be 64-byte aligned");

// ----------------------------------------------------------------------------
// Kernel entry-point signatures required in every Round-2 .hsaco:
//
//   extern "C" __global__ void r2_init_state(
//       uint8_t* state_arena,
//       const uint8_t* const_buf,
//       const R2DispatchConfig* cfg,
//       R2BatchStats* stats);
//
//   extern "C" __global__ void r2_step_batch(
//       uint8_t* state_arena,
//       const uint8_t* const_buf,
//       const R2DispatchConfig* cfg,
//       R2BatchStats* stats,
//       R2CandidateRecord* out_records);
// ----------------------------------------------------------------------------

#endif // R2_ABI_H_INCLUDED
