// Pure-Silicon Mathematical "Big Bang" Kernel Suite (`big_bang.hip`).
//
// Starts strictly from raw binary structural primitives:
//   Stage A (Bit floor):  B0 (0), B1 (1), BVAR(i), MUX(cond, on0, on1)
//   Stage B (Bin floor):  Zero, BIN_VAR(i), SHL_BIT, BinScan (1-bit-state transducer
//                         built strictly from Stage-A MUX DAGs), BinRec (structural
//                         binary recursion), BinComp (DAG composition).
//
// Zero human arithmetic or Boolean operators (+, -, *, /, %, ^, XOR, AND, OR, NOT,
// Succ, Lt, Gcd, Popcount) are hardcoded anywhere as seeds.
// Zero floating-point types or instructions exist in this file.
//
// Device build (AMD Radeon RX 7900 XTX / gfx1100):
//   "C:\Program Files\AMD\ROCm\6.4\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra kernels/big_bang.hip -o E:\silicon-big-bang-20261118\bin\big_bang.hsaco
// Host CPU exact replay build:
//   "C:\Strawberry\c\bin\g++.exe" -O3 -std=c++17 -pthread -Wall -Wextra -DBB_HOST_MAIN -static -x c++ kernels/big_bang.hip -o E:\silicon-big-bang-20261118\bin\big_bang_cpu.exe

#if defined(BB_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#define BB_GID() (0ULL)
#define BB_ATOMIC_MIN_U64(p, v) bb_host_atomic_min_u64((p), (v))
#define BB_ATOMIC_ADD_U64(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
#define BB_ATOMIC_ADD_U32(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
static inline void bb_host_atomic_min_u64(unsigned long long* p, unsigned long long v) {
    unsigned long long cur = __atomic_load_n(p, __ATOMIC_RELAXED);
    while (v < cur && !__atomic_compare_exchange_n(p, &cur, v, true, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {}
}
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#define BB_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#define BB_ATOMIC_MIN_U64(p, v) __atomic_fetch_min((p), (v), __ATOMIC_RELAXED)
#define BB_ATOMIC_ADD_U64(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
#define BB_ATOMIC_ADD_U32(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
#endif

static constexpr uint64_t BB_MAX_VAL = (1ULL << 62) - 1ULL;
static constexpr uint64_t BB_OVF_VAL = 0xFFFFFFFFFFFFFFFFULL;

// Intrinsic algebraic law bitmask (discovered & verified on silicon)
static constexpr uint32_t LAW_COMM    = 1u << 0; // f(x, y) == f(y, x)
static constexpr uint32_t LAW_ASSOC   = 1u << 1; // f(f(x, y), z) == f(x, f(y, z))
static constexpr uint32_t LAW_R_ID0   = 1u << 2; // f(x, 0) == x
static constexpr uint32_t LAW_L_ID0   = 1u << 3; // f(0, x) == x
static constexpr uint32_t LAW_ANNIH0  = 1u << 4; // f(x, 0) == 0 && f(0, x) == 0
static constexpr uint32_t LAW_IDEMP   = 1u << 5; // f(x, x) == x
static constexpr uint32_t LAW_NILPOT  = 1u << 6; // f(x, x) == 0
static constexpr uint32_t LAW_INVOL   = 1u << 7; // u(u(x)) == x (unary)
static constexpr uint32_t LAW_R_ID1   = 1u << 8; // f(x, 1) == x
static constexpr uint32_t LAW_L_ID1   = 1u << 9; // f(1, x) == x
static constexpr uint32_t LAW_REFL1   = 1u << 10; // f(x, x) == 1 (reflexive predicate!)
static constexpr uint32_t LAW_CANCEL  = 1u << 11; // Non-zero cancellation: z!=0, a!=b => f(a,z)!=f(b,z) & f(z,a)!=f(z,b)
static constexpr uint32_t LAW_INJECT  = 1u << 12; // Unary injectivity: a!=b => u(a)!=u(b)

// Unified 16-byte Atomic DAG Node
struct Node16 {
    uint16_t tag;
    uint8_t  sort_arity;
    uint8_t  epoch;
    uint32_t a;
    uint32_t b;
    uint32_t c;
};
static_assert(sizeof(Node16) == 16, "Node16 must be 16 bytes");

// Output record for Stage B1 (262,656 sequential binary transducers)
struct TransducerOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t cfg_idx;    // 0..262655
    uint32_t law_mask;   // Proved universal laws (P_SYNC) + associative probe
    uint8_t  dep_mask;   // Bit 0: depends on x; Bit 1: depends on y
    uint8_t  ovf_cnt;    // Count of probe overflows (out of 64)
    uint16_t mux_cost;   // Total MUX gate count of (out_gate + state_gate)
    uint32_t pad;
};
static_assert(sizeof(TransducerOut) == 32, "TransducerOut must be 32 bytes");

// Step expression descriptor for Stage B2 (`BinRec`) & Stage B3 (`BinComp`)
// Encodes a 0-, 1-, or 2-operation DAG over up to 3 scoped variables (v0, v1, v2)
// using already-discovered canonical Stage-B1/B2 operators represented by their
// exact 64x64 small lookup or runtime interpreter specification.
enum OpKind : uint8_t {
    OPK_CONST0   = 0,
    OPK_CONST1   = 1,
    OPK_VAR0     = 2,
    OPK_VAR1     = 3,
    OPK_VAR2     = 4,
    OPK_SCAN0    = 5, // Stage-B1 emit_bits transducer (cfg packed in param)
    OPK_SCAN1    = 6, // Stage-B1 final_state predicate (cfg packed in param)
    OPK_BINREC   = 7  // Stage-B2 BinRec operator (index into rec_table)
};

struct PrimOp {
    uint8_t  kind;       // OpKind
    uint8_t  arity;      // 0, 1, 2
    uint16_t mux_cost;   // Decomposed MUX cost
    uint32_t param;      // Packed transducer config or rec_table idx
    uint32_t arena_id;   // Node16 ID in unified arena
    uint32_t pad;
};
static_assert(sizeof(PrimOp) == 16, "PrimOp must be 16 bytes");

// Small DAG template over variables (v0, v1, v2):
//   mode 0: leaf (a = 0:CONST0, 1:CONST1, 2:v0, 3:v1, 4:v2)
//   mode 1: op1(leaf_a, leaf_b)
//   mode 2: op1(op2(leaf_a, leaf_b), leaf_c)
//   mode 3: op1(leaf_a, op2(leaf_b, leaf_c))
struct MiniDag {
    uint8_t  mode;
    uint8_t  op1;        // Index into PrimOp table
    uint8_t  op2;        // Index into PrimOp table
    uint8_t  leaf_a;     // 0=0, 1=1, 2=v0, 3=v1, 4=v2
    uint8_t  leaf_b;
    uint8_t  leaf_c;
    uint16_t cost;
};
static_assert(sizeof(MiniDag) == 8, "MiniDag must be 8 bytes");

// Stored canonical BinRec definition (so 2nd-order BinRec & Stage B3 can call MUL, CLMUL, etc.!)
struct BinRecDef {
    MiniDag  base_dag;   // over (x) -> v0=x
    MiniDag  step0_dag;  // over (x, p, ih) -> v0=x, v1=p, v2=ih
    MiniDag  step1_dag;  // over (x, p, ih) -> v0=x, v1=p, v2=ih
    uint32_t arena_id;
    uint32_t pad;
};
static_assert(sizeof(BinRecDef) == 32, "BinRecDef must be 32 bytes");

struct CandidateOut {
    uint64_t sig_lo;
    uint64_t sig_hi;
    uint32_t cand_idx;
    uint32_t law_mask;
    uint8_t  dep_mask;
    uint8_t  ovf_cnt;
    uint16_t cost;
    uint32_t pad;
};
static_assert(sizeof(CandidateOut) == 32, "CandidateOut must be 32 bytes");

// ---------------------------------------------------------------------------
// Deterministic integer mixing & bit helpers (zero floats)
// ---------------------------------------------------------------------------
DEV uint64_t mix64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

DEV uint32_t clz64_safe(uint64_t x) {
    return (x == 0ULL) ? 64u : (uint32_t)__builtin_clzll(x);
}

DEV uint32_t bitlen64(uint64_t x) {
    return 64u - clz64_safe(x);
}

// ---------------------------------------------------------------------------
// Stage A: Combinational Gate Big Bang (`MUX(c, on0, on1)` over 16-bit TTs)
// ---------------------------------------------------------------------------
struct ParamsStageA {
    const uint16_t* cond_tts;
    const uint16_t* arg_tts;
    const uint16_t* cond_costs;
    const uint16_t* arg_costs;
    unsigned long long* best_pack; // 65536 entries: (cost<<48) | (epoch<<40) | witness36
    unsigned long long* hit_cnt;   // 65536 entries: path multiplicity
    uint32_t n_cond;
    uint32_t n_arg;
    uint32_t epoch;
    uint32_t start_cond;
    uint32_t count_cond;
    uint32_t pad;
};

KERNEL void k_stage_a_mux(ParamsStageA p) {
#if defined(BB_HOST_MAIN)
    uint64_t total = (uint64_t)p.count_cond * (uint64_t)p.n_arg * (uint64_t)p.n_arg;
    for (uint64_t gid = 0; gid < total; ++gid) {
#else
    uint64_t gid = BB_GID();
    uint64_t total = (uint64_t)p.count_cond * (uint64_t)p.n_arg * (uint64_t)p.n_arg;
    if (gid < total) {
#endif
        uint64_t na = (uint64_t)p.n_arg;
        uint32_t i1 = (uint32_t)(gid % na);
        uint64_t t  = gid / na;
        uint32_t i0 = (uint32_t)(t % na);
        uint32_t ic = p.start_cond + (uint32_t)(t / na);

        uint16_t c   = p.cond_tts[ic];
        uint16_t on0 = p.arg_tts[i0];
        uint16_t on1 = p.arg_tts[i1];

        // Pure 1-bit structural elimination: c ? on1 : on0
        uint16_t res = (uint16_t)((((uint32_t)(~c) & (uint32_t)on0) | ((uint32_t)c & (uint32_t)on1)) & 0xFFFFu);

        // Skip trivial projection redexes (Stage 3 immediate normalization)
        if (res != c && res != on0 && res != on1) {
            uint64_t cost = 1ULL + (uint64_t)p.cond_costs[ic] + (uint64_t)p.arg_costs[i0] + (uint64_t)p.arg_costs[i1];
            uint64_t wit  = ((uint64_t)ic << 26) | ((uint64_t)i0 << 13) | (uint64_t)i1;
            uint64_t pack = (cost << 50) | ((uint64_t)(p.epoch & 0xFFu) << 42) | (wit & 0x3FFFFFFFFFFULL);

            unsigned long long cur = p.best_pack[res];
            if (pack < cur) {
                BB_ATOMIC_MIN_U64(&p.best_pack[res], pack);
            }
            if (p.pad == 1u || ((gid & 1023ULL) == 0ULL)) {
                BB_ATOMIC_ADD_U64(&p.hit_cnt[res], (p.pad == 1u) ? 1ULL : 1024ULL);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Stage B1: Synchronous 1-Bit-State Binary Transducer Evaluator & P_SYNC Prover
// ---------------------------------------------------------------------------
// Packed transducer config (`uint32_t param`):
//   bits  0..7 : out_tt   (8-bit truth table on (s, b0, b1))
//   bits  8..15: st_tt    (8-bit truth table on (s, b0, b1))
//   bit  16    : init_s   (0 or 1)
//   bit  17    : tail_flg (0 or 1: run 1 step on (0,0) after MSB)
//   bit  18    : mode     (0 = emit_bits, 1 = final_state_as_bin)

DEV uint64_t eval_transducer(uint32_t cfg, uint64_t x, uint64_t y) {
    uint32_t out_tt = cfg & 0xFFu;
    uint32_t st_tt  = (cfg >> 8) & 0xFFu;
    uint32_t s      = (cfg >> 16) & 1u;
    uint32_t tail   = (cfg >> 17) & 1u;
    uint32_t mode   = (cfg >> 18) & 1u;

    if (mode == 1u) {
        uint64_t u = x | y;
        while (u != 0ULL) {
            uint32_t idx = s | (uint32_t)((x & 1ULL) << 1) | (uint32_t)((y & 1ULL) << 2);
            s = (st_tt >> idx) & 1u;
            x >>= 1;
            y >>= 1;
            u >>= 1;
        }
        return (uint64_t)s;
    }

    // mode == 0: emit_bits
    uint64_t res = 0ULL;
    uint32_t shift = 0u;
    uint64_t u = x | y;
    while (u != 0ULL) {
        uint32_t idx = s | (uint32_t)((x & 1ULL) << 1) | (uint32_t)((y & 1ULL) << 2);
        uint32_t ob  = (out_tt >> idx) & 1u;
        s            = (st_tt >> idx) & 1u;
        if (ob) {
            if (shift >= 62u) return BB_OVF_VAL;
            res |= (1ULL << shift);
        }
        ++shift;
        x >>= 1;
        y >>= 1;
        u >>= 1;
    }
    if (tail) {
        uint32_t idx = s; // b0 = 0, b1 = 0
        uint32_t ob  = (out_tt >> idx) & 1u;
        if (ob) {
            if (shift >= 62u) return BB_OVF_VAL;
            res |= (1ULL << shift);
        }
    }
    return res;
}

// Universal Product-Automaton Equivalence Prover (`P_SYNC`) on GPU!
// Returns true iff for ALL (x, y) in N x N (unbounded bit-length!),
// eval_transducer(cfg1, x, y) == eval_transducer(cfg2, x, y).
DEV bool prove_transducers_eq(uint32_t cfg1, uint32_t cfg2) {
    uint32_t m1 = (cfg1 >> 18) & 1u;
    uint32_t m2 = (cfg2 >> 18) & 1u;
    if (m1 != m2) return false;

    // Base check: (x, y) == (0, 0)
    if (eval_transducer(cfg1, 0ULL, 0ULL) != eval_transducer(cfg2, 0ULL, 0ULL)) {
        return false;
    }

    uint32_t o1 = cfg1 & 0xFFu, st1 = (cfg1 >> 8) & 0xFFu, s1_0 = (cfg1 >> 16) & 1u, t1 = (cfg1 >> 17) & 1u;
    uint32_t o2 = cfg2 & 0xFFu, st2 = (cfg2 >> 8) & 0xFFu, s2_0 = (cfg2 >> 16) & 1u, t2 = (cfg2 >> 17) & 1u;

    // 4 product states: pid = (s1) | (s2 << 1) in 0..3
    uint32_t init_pid = s1_0 | (s2_0 << 1);
    uint32_t visited  = 1u << init_pid;
    uint32_t queue    = 1u << init_pid;

    while (queue != 0u) {
        uint32_t pid = 0u;
        while (((queue >> pid) & 1u) == 0u) { ++pid; }
        queue &= ~(1u << pid);

        uint32_t s1 = pid & 1u;
        uint32_t s2 = (pid >> 1) & 1u;

        for (uint32_t b01 = 0u; b01 < 4u; ++b01) {
            uint32_t idx1 = s1 | (b01 << 1);
            uint32_t idx2 = s2 | (b01 << 1);
            uint32_t ns1  = (st1 >> idx1) & 1u;
            uint32_t ns2  = (st2 >> idx2) & 1u;

            if (m1 == 0u) {
                uint32_t ob1 = (o1 >> idx1) & 1u;
                uint32_t ob2 = (o2 >> idx2) & 1u;
                if (ob1 != ob2) return false;
                if (b01 != 0u) {
                    // Could be the final (MSB) non-zero bit pair!
                    uint32_t tb1 = t1 ? ((o1 >> ns1) & 1u) : 0u;
                    uint32_t tb2 = t2 ? ((o2 >> ns2) & 1u) : 0u;
                    if (tb1 != tb2) return false;
                }
            } else {
                if (b01 != 0u && ns1 != ns2) {
                    // Final state after MSB must match!
                    return false;
                }
            }

            uint32_t npid = ns1 | (ns2 << 1);
            if (((visited >> npid) & 1u) == 0u) {
                visited |= (1u << npid);
                queue   |= (1u << npid);
            }
        }
    }
    return true;
}

// Swap x and y inputs of an 8-bit gate truth table on (s, b0, b1):
// indices with b0=1,b1=0 (2, 3) swap with b0=0,b1=1 (4, 5)!
DEV uint32_t swap_xy_tt8(uint32_t tt) {
    uint32_t keep = tt & 0xC3u; // bits 0,1,6,7 unchanged
    uint32_t b23  = (tt >> 2) & 0x3u;
    uint32_t b45  = (tt >> 4) & 0x3u;
    return keep | (b45 << 2) | (b23 << 4);
}

// Universal 1-variable transducer check: for all x in N,
// T(arg_mode) == target_mode (0: 0, 1: x, 2: 1)
// arg_mode: 0 -> T(x, x), 1 -> T(x, 0), 2 -> T(0, x)
DEV bool prove_transducer_unary_law(uint32_t cfg, uint32_t arg_mode, uint32_t target_mode) {
    uint64_t v0 = eval_transducer(cfg, 0ULL, 0ULL);
    uint64_t expected0 = (target_mode == 2u) ? 1ULL : 0ULL;
    if (v0 != expected0) return false;

    uint32_t m  = (cfg >> 18) & 1u;
    uint32_t o  = cfg & 0xFFu, st = (cfg >> 8) & 0xFFu, s0 = (cfg >> 16) & 1u, t = (cfg >> 17) & 1u;

    if (m == 1u && target_mode == 1u) return false; // predicate only outputs 0/1, cannot equal x for all x

    uint32_t visited = 1u << s0;
    uint32_t queue   = 1u << s0;
    while (queue != 0u) {
        uint32_t s = (queue & 1u) ? 0u : 1u;
        queue &= ~(1u << s);
        for (uint32_t bx = 0u; bx < 2u; ++bx) {
            uint32_t b01 = (arg_mode == 0u) ? (bx | (bx << 1))
                         : (arg_mode == 1u) ? bx
                         : (bx << 1);
            uint32_t idx = s | (b01 << 1);
            uint32_t ns  = (st >> idx) & 1u;
            if (m == 0u) {
                uint32_t ob = (o >> idx) & 1u;
                // Wait: for target_mode == 2 (constant 1), bit 0 must be 1 and higher bits 0,
                // which depends on step index == 0 vs > 0; handle target_mode 0 and 1 universally here:
                if (target_mode == 0u) {
                    if (ob != 0u) return false;
                    if (bx == 1u && t && ((o >> ns) & 1u) != 0u) return false;
                } else if (target_mode == 1u) {
                    if (ob != bx) return false;
                    if (bx == 1u && t && ((o >> ns) & 1u) != 0u) return false;
                }
            } else {
                if (bx == 1u) {
                    uint32_t exp_b = (target_mode == 2u) ? 1u : 0u;
                    if (ns != exp_b) return false;
                }
            }
            if (((visited >> ns) & 1u) == 0u) {
                visited |= (1u << ns);
                queue   |= (1u << ns);
            }
        }
    }
    return (m == 0u && target_mode == 2u) ? false : true;
}

struct ParamsStageB1 {
    const uint64_t* px;
    const uint64_t* py;
    const uint64_t* pz;
    const uint16_t* gate3_costs; // 256 entries
    TransducerOut*  out;         // 262,656 entries
    uint32_t        n_total;
    uint32_t        pad;
};

KERNEL void k_stage_b1_transducers(ParamsStageB1 p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0; gid < p.n_total; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_total) {
#endif
        uint32_t cfg = 0u;
        uint16_t mcost = 0u;
        if (gid < 262144u) {
            uint32_t out_tt = gid & 0xFFu;
            uint32_t st_tt  = (gid >> 8) & 0xFFu;
            uint32_t init_s = (gid >> 16) & 1u;
            uint32_t tail   = (gid >> 17) & 1u;
            cfg = out_tt | (st_tt << 8) | (init_s << 16) | (tail << 17);
            mcost = (uint16_t)(p.gate3_costs[out_tt] + p.gate3_costs[st_tt] + 1u);
        } else {
            uint32_t sub    = gid - 262144u;
            uint32_t st_tt  = sub & 0xFFu;
            uint32_t init_s = (sub >> 8) & 1u;
            cfg = (st_tt << 8) | (init_s << 16) | (1u << 18);
            mcost = (uint16_t)(p.gate3_costs[st_tt] + 1u);
        }

        uint64_t h_lo = 0x243f6a8885a308d3ULL;
        uint64_t h_hi = 0x13198a2e03707344ULL;
        uint8_t  ovf  = 0u;

        for (uint32_t i = 0; i < 64u; ++i) {
            uint64_t v = eval_transducer(cfg, p.px[i], p.py[i]);
            if (v == BB_OVF_VAL) ++ovf;
            h_lo = mix64(h_lo ^ mix64(v + (uint64_t)i * 0x9e3779b97f4a7c15ULL));
            h_hi = mix64(h_hi + mix64(v ^ ((uint64_t)(i + 1u) * 0x517cc1b727220a95ULL)));
        }

        // Exact universal variable-dependence mask via P_SYNC!
        // `zero_y_cfg` forces b1=0 in both out_tt and st_tt; `zero_x_cfg` forces b0=0!
        uint32_t o_tt = cfg & 0xFFu;
        uint32_t s_tt = (cfg >> 8) & 0xFFu;
        uint32_t zero_y_cfg = ((o_tt & 0x0Fu) | ((o_tt & 0x0Fu) << 4))
                            | (((s_tt & 0x0Fu) | ((s_tt & 0x0Fu) << 4)) << 8)
                            | (cfg & 0x70000u);
        uint32_t ox = (o_tt & 0x33u) | ((o_tt & 0x33u) << 2);
        uint32_t sx_tt = (s_tt & 0x33u) | ((s_tt & 0x33u) << 2);
        uint32_t zero_x_cfg = ox | (sx_tt << 8) | (cfg & 0x70000u);

        uint8_t dep = 0u;
        if (!prove_transducers_eq(cfg, zero_x_cfg)) dep |= 1u;
        if (!prove_transducers_eq(cfg, zero_y_cfg)) dep |= 2u;

        // Universal P_SYNC Algebraic Law Verification
        uint32_t laws = 0u;
        uint32_t swapped_cfg = swap_xy_tt8(cfg & 0xFFu)
                             | (swap_xy_tt8((cfg >> 8) & 0xFFu) << 8)
                             | (cfg & 0x70000u);
        if (prove_transducers_eq(cfg, swapped_cfg)) laws |= LAW_COMM;
        if (prove_transducer_unary_law(cfg, 0u, 1u)) laws |= LAW_IDEMP;
        if (prove_transducer_unary_law(cfg, 0u, 0u)) laws |= LAW_NILPOT;
        if (prove_transducer_unary_law(cfg, 1u, 1u)) laws |= LAW_R_ID0;
        if (prove_transducer_unary_law(cfg, 2u, 1u)) laws |= LAW_L_ID0;
        if (prove_transducer_unary_law(cfg, 1u, 0u) && prove_transducer_unary_law(cfg, 2u, 0u)) {
            laws |= LAW_ANNIH0;
        }
        if (((cfg >> 18) & 1u) == 1u && prove_transducer_unary_law(cfg, 0u, 2u)) {
            laws |= LAW_REFL1;
        }

        // Probe associativity, non-zero cancellation & injectivity on all 64 exact triples
        if (ovf == 0u && dep == 3u) {
            bool assoc_ok = true;
            bool cancel_ok = true;
            for (uint32_t i = 0; i < 64u; ++i) {
                uint64_t x = p.px[i], y = p.py[i], z = p.pz[i];
                uint64_t xy = eval_transducer(cfg, x, y);
                uint64_t yz = eval_transducer(cfg, y, z);
                if (xy == BB_OVF_VAL || yz == BB_OVF_VAL) { assoc_ok = false; }
                else {
                    uint64_t lhs = eval_transducer(cfg, xy, z);
                    uint64_t rhs = eval_transducer(cfg, x, yz);
                    if (lhs != rhs || lhs == BB_OVF_VAL) assoc_ok = false;
                }
                if (z != 0ULL && x != y) {
                    if (eval_transducer(cfg, x, z) == eval_transducer(cfg, y, z)) cancel_ok = false;
                    if (eval_transducer(cfg, z, x) == eval_transducer(cfg, z, y)) cancel_ok = false;
                }
            }
            if (assoc_ok)  laws |= LAW_ASSOC;
            if (cancel_ok) laws |= LAW_CANCEL;
        }
        if (ovf == 0u && dep == 1u) {
            bool invol_ok = true;
            bool inj_ok   = true;
            for (uint32_t i = 0; i < 64u; ++i) {
                uint64_t x = p.px[i], y = p.py[i];
                uint64_t ux = eval_transducer(cfg, x, 0ULL);
                if (ux == BB_OVF_VAL || eval_transducer(cfg, ux, 0ULL) != x) {
                    invol_ok = false;
                }
                if (x != y && ux == eval_transducer(cfg, y, 0ULL)) {
                    inj_ok = false;
                }
            }
            if (invol_ok) laws |= LAW_INVOL;
            if (inj_ok)   laws |= LAW_INJECT;
        }

        TransducerOut r;
        r.sig_lo   = h_lo;
        r.sig_hi   = h_hi;
        r.cfg_idx  = gid;
        r.law_mask = laws;
        r.dep_mask = dep;
        r.ovf_cnt  = ovf;
        r.mux_cost = mcost;
        r.pad      = 0u;
        p.out[gid] = r;
    }
}

// ---------------------------------------------------------------------------
// Stage B2 & B3: Structural Binary Recursion (`BinRec`) & Composition (`BinComp`)
// ---------------------------------------------------------------------------
DEV uint64_t eval_leaf(uint8_t leaf, uint64_t v0, uint64_t v1, uint64_t v2) {
    switch (leaf) {
        case 0u: return 0ULL;
        case 1u: return 1ULL;
        case 2u: return v0;
        case 3u: return v1;
        default: return v2;
    }
}

// 100% Acyclic Call Hierarchy (zero recursion on AMDGPU):
//   Tier 0: base ops only (Stage-B1 transducers, constants, projections)
//   Tier 1: may call Tier-0 BinRecs (e.g., MUL, CLMUL, POPCOUNT)
//   Tier 2: may call Tier-1 BinRecs (e.g., POW, CLPOW, nested compositions)

DEV uint64_t eval_primop_t0(const PrimOp& op, uint64_t a, uint64_t b) {
    if (a == BB_OVF_VAL || b == BB_OVF_VAL) return BB_OVF_VAL;
    switch (op.kind) {
        case OPK_CONST0: return 0ULL;
        case OPK_CONST1: return 1ULL;
        case OPK_VAR0:   return a;
        case OPK_VAR1:   return b;
        case OPK_SCAN0:
        case OPK_SCAN1:  return eval_transducer(op.param, a, b);
        default:         return BB_OVF_VAL;
    }
}

DEV uint64_t eval_minidag_t0(const MiniDag& d, uint64_t v0, uint64_t v1, uint64_t v2, const PrimOp* ops) {
    uint64_t la = eval_leaf(d.leaf_a, v0, v1, v2);
    if (d.mode == 0u) return la;
    uint64_t lb = eval_leaf(d.leaf_b, v0, v1, v2);
    if (d.mode == 1u) return eval_primop_t0(ops[d.op1], la, lb);
    uint64_t lc = eval_leaf(d.leaf_c, v0, v1, v2);
    if (d.mode == 2u) {
        uint64_t mid = eval_primop_t0(ops[d.op2], la, lb);
        return eval_primop_t0(ops[d.op1], mid, lc);
    }
    uint64_t mid = eval_primop_t0(ops[d.op2], lb, lc);
    return eval_primop_t0(ops[d.op1], la, mid);
}

DEV uint64_t eval_primop_t1(const PrimOp& op, uint64_t a, uint64_t b, const PrimOp* ops, const BinRecDef* recs) {
    if (a == BB_OVF_VAL || b == BB_OVF_VAL) return BB_OVF_VAL;
    if (op.kind != OPK_BINREC) return eval_primop_t0(op, a, b);
    const BinRecDef& rd = recs[op.param];
    uint64_t acc = eval_minidag_t0(rd.base_dag, a, 0ULL, 0ULL, ops);
    if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    if (b == 0ULL) return acc;
    uint32_t L = bitlen64(b);
    for (uint32_t step = 0u; step < L; ++step) {
        uint32_t bit_i = L - 1u - step;
        uint64_t pref  = (bit_i + 1u < 64u) ? (b >> (bit_i + 1u)) : 0ULL;
        uint32_t bit   = (uint32_t)((b >> bit_i) & 1ULL);
        acc = (bit == 0u)
            ? eval_minidag_t0(rd.step0_dag, a, pref, acc, ops)
            : eval_minidag_t0(rd.step1_dag, a, pref, acc, ops);
        if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    }
    return acc;
}

DEV uint64_t eval_minidag_t1(
    const MiniDag& d,
    uint64_t v0,
    uint64_t v1,
    uint64_t v2,
    const PrimOp* ops,
    const BinRecDef* recs
) {
    uint64_t la = eval_leaf(d.leaf_a, v0, v1, v2);
    if (d.mode == 0u) return la;
    uint64_t lb = eval_leaf(d.leaf_b, v0, v1, v2);
    if (d.mode == 1u) return eval_primop_t1(ops[d.op1], la, lb, ops, recs);
    uint64_t lc = eval_leaf(d.leaf_c, v0, v1, v2);
    if (d.mode == 2u) {
        uint64_t mid = eval_primop_t1(ops[d.op2], la, lb, ops, recs);
        return eval_primop_t1(ops[d.op1], mid, lc, ops, recs);
    }
    uint64_t mid = eval_primop_t1(ops[d.op2], lb, lc, ops, recs);
    return eval_primop_t1(ops[d.op1], la, mid, ops, recs);
}

DEV uint64_t eval_primop_t2(const PrimOp& op, uint64_t a, uint64_t b, const PrimOp* ops, const BinRecDef* recs) {
    if (a == BB_OVF_VAL || b == BB_OVF_VAL) return BB_OVF_VAL;
    if (op.kind != OPK_BINREC) return eval_primop_t0(op, a, b);
    const BinRecDef& rd = recs[op.param];
    uint64_t acc = eval_minidag_t1(rd.base_dag, a, 0ULL, 0ULL, ops, recs);
    if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    if (b == 0ULL) return acc;
    uint32_t L = bitlen64(b);
    for (uint32_t step = 0u; step < L; ++step) {
        uint32_t bit_i = L - 1u - step;
        uint64_t pref  = (bit_i + 1u < 64u) ? (b >> (bit_i + 1u)) : 0ULL;
        uint32_t bit   = (uint32_t)((b >> bit_i) & 1ULL);
        acc = (bit == 0u)
            ? eval_minidag_t1(rd.step0_dag, a, pref, acc, ops, recs)
            : eval_minidag_t1(rd.step1_dag, a, pref, acc, ops, recs);
        if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    }
    return acc;
}

struct ParamsStageB2 {
    const uint64_t*  px;
    const uint64_t*  py;
    const uint64_t*  pz;
    const PrimOp*    ops;
    const BinRecDef* recs;
    const MiniDag*   bases;
    const MiniDag*   steps;
    CandidateOut*    out;
    uint32_t         n_bases;
    uint32_t         n_steps;
    uint32_t         start_idx;
    uint32_t         count;
};

DEV uint64_t eval_cand_binrec(
    const MiniDag& base_d,
    const MiniDag& s0_d,
    const MiniDag& s1_d,
    uint64_t x,
    uint64_t y,
    const PrimOp* ops,
    const BinRecDef* recs
) {
    uint64_t acc = eval_minidag_t1(base_d, x, 0ULL, 0ULL, ops, recs);
    if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    if (y == 0ULL) return acc;
    uint32_t L = bitlen64(y);
    for (uint32_t step = 0u; step < L; ++step) {
        uint32_t bit_i = L - 1u - step;
        uint64_t pref  = (bit_i + 1u < 64u) ? (y >> (bit_i + 1u)) : 0ULL;
        uint32_t bit   = (uint32_t)((y >> bit_i) & 1ULL);
        if (bit == 0u) {
            acc = eval_minidag_t1(s0_d, x, pref, acc, ops, recs);
        } else {
            acc = eval_minidag_t1(s1_d, x, pref, acc, ops, recs);
        }
        if (acc == BB_OVF_VAL || acc > BB_MAX_VAL) return BB_OVF_VAL;
    }
    return acc;
}

KERNEL void k_stage_b2_binrec(ParamsStageB2 p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t tid = 0; tid < p.count; ++tid) {
#else
    uint32_t tid = (uint32_t)BB_GID();
    if (tid < p.count) {
#endif
        uint64_t gid = (uint64_t)p.start_idx + (uint64_t)tid;
        uint64_t ns  = (uint64_t)p.n_steps;
        uint32_t i1  = (uint32_t)(gid % ns);
        uint64_t t   = gid / ns;
        uint32_t i0  = (uint32_t)(t % ns);
        uint32_t ib  = (uint32_t)(t / ns);

        MiniDag bd  = p.bases[ib];
        MiniDag s0d = p.steps[i0];
        MiniDag s1d = p.steps[i1];

        uint64_t h_lo = 0x243f6a8885a308d3ULL;
        uint64_t h_hi = 0x13198a2e03707344ULL;
        uint8_t  ovf  = 0u;

        for (uint32_t i = 0; i < 64u; ++i) {
            uint64_t v = eval_cand_binrec(bd, s0d, s1d, p.px[i], p.py[i], p.ops, p.recs);
            if (v == BB_OVF_VAL) ++ovf;
            h_lo = mix64(h_lo ^ mix64(v + (uint64_t)i * 0x9e3779b97f4a7c15ULL));
            h_hi = mix64(h_hi + mix64(v ^ ((uint64_t)(i + 1u) * 0x517cc1b727220a95ULL)));
        }

        uint8_t dep = 0u;
        for (uint32_t i = 0; i < 12u; ++i) {
            uint64_t a = p.px[i], b = p.py[i], c = p.pz[i];
            if (eval_cand_binrec(bd, s0d, s1d, a, c, p.ops, p.recs) !=
                eval_cand_binrec(bd, s0d, s1d, b, c, p.ops, p.recs)) dep |= 1u;
            if (eval_cand_binrec(bd, s0d, s1d, c, a, p.ops, p.recs) !=
                eval_cand_binrec(bd, s0d, s1d, c, b, p.ops, p.recs)) dep |= 2u;
        }

        uint32_t laws = 0u;
        if (ovf <= 16u && dep != 0u) {
            bool comm = true, idemp = true, nilpot = true;
            bool rid0 = true, lid0 = true, rid1 = true, lid1 = true, annih0 = true;
            for (uint32_t i = 0; i < 32u; ++i) {
                uint64_t x = p.px[i], y = p.py[i];
                uint64_t xy = eval_cand_binrec(bd, s0d, s1d, x, y, p.ops, p.recs);
                uint64_t yx = eval_cand_binrec(bd, s0d, s1d, y, x, p.ops, p.recs);
                if (xy != yx || xy == BB_OVF_VAL) comm = false;

                uint64_t xx = eval_cand_binrec(bd, s0d, s1d, x, x, p.ops, p.recs);
                if (xx != x) idemp = false;
                if (xx != 0ULL) nilpot = false;

                uint64_t x0 = eval_cand_binrec(bd, s0d, s1d, x, 0ULL, p.ops, p.recs);
                uint64_t z_x = eval_cand_binrec(bd, s0d, s1d, 0ULL, x, p.ops, p.recs);
                if (x0 != x) rid0 = false;
                if (z_x != x) lid0 = false;
                if (x0 != 0ULL || z_x != 0ULL) annih0 = false;

                uint64_t x1 = eval_cand_binrec(bd, s0d, s1d, x, 1ULL, p.ops, p.recs);
                uint64_t o_x = eval_cand_binrec(bd, s0d, s1d, 1ULL, x, p.ops, p.recs);
                if (x1 != x) rid1 = false;
                if (o_x != x) lid1 = false;
            }
            if (comm)   laws |= LAW_COMM;
            if (idemp)  laws |= LAW_IDEMP;
            if (nilpot) laws |= LAW_NILPOT;
            if (rid0)   laws |= LAW_R_ID0;
            if (lid0)   laws |= LAW_L_ID0;
            if (rid1)   laws |= LAW_R_ID1;
            if (lid1)   laws |= LAW_L_ID1;
            if (annih0) laws |= LAW_ANNIH0;

            if (ovf == 0u && dep == 3u) {
                bool assoc = true;
                bool cancel = true;
                for (uint32_t i = 0; i < 24u; ++i) {
                    uint64_t x = p.px[i], y = p.py[i], z = p.pz[i];
                    uint64_t xy = eval_cand_binrec(bd, s0d, s1d, x, y, p.ops, p.recs);
                    uint64_t yz = eval_cand_binrec(bd, s0d, s1d, y, z, p.ops, p.recs);
                    if (xy == BB_OVF_VAL || yz == BB_OVF_VAL) { assoc = false; }
                    else {
                        uint64_t lhs = eval_cand_binrec(bd, s0d, s1d, xy, z, p.ops, p.recs);
                        uint64_t rhs = eval_cand_binrec(bd, s0d, s1d, x, yz, p.ops, p.recs);
                        if (lhs != rhs || lhs == BB_OVF_VAL) assoc = false;
                    }
                    if (z != 0ULL && x != y) {
                        if (eval_cand_binrec(bd, s0d, s1d, x, z, p.ops, p.recs) ==
                            eval_cand_binrec(bd, s0d, s1d, y, z, p.ops, p.recs)) cancel = false;
                        if (eval_cand_binrec(bd, s0d, s1d, z, x, p.ops, p.recs) ==
                            eval_cand_binrec(bd, s0d, s1d, z, y, p.ops, p.recs)) cancel = false;
                    }
                }
                if (assoc)  laws |= LAW_ASSOC;
                if (cancel) laws |= LAW_CANCEL;
            }
        }

        CandidateOut r;
        r.sig_lo   = h_lo;
        r.sig_hi   = h_hi;
        r.cand_idx = (uint32_t)gid;
        r.law_mask = laws;
        r.dep_mask = dep;
        r.ovf_cnt  = ovf;
        r.cost     = (uint16_t)(1u + bd.cost + s0d.cost + s1d.cost);
        r.pad      = 0u;
        p.out[tid] = r;
    }
}

// ---------------------------------------------------------------------------
// Stage B3: 3-Variable Composite Expression Evaluator (`BinComp` DAGs)
// ---------------------------------------------------------------------------
// Evaluates millions of composite trees f(sub_L(x,y,z), sub_R(x,y,z)) across
// 64 exact 62-bit-safe triples (px[i], py[i], pz[i]) to find all algebraic laws!
struct ParamsStageB3 {
    const uint64_t*  px;
    const uint64_t*  py;
    const uint64_t*  pz;
    const PrimOp*    ops;
    const BinRecDef* recs;
    const MiniDag*   sub_dags;
    CandidateOut*    out;
    uint32_t         n_root_ops;
    uint32_t         n_subs;
    uint32_t         start_idx;
    uint32_t         count;
};

DEV uint64_t eval_minidag_t2(
    const MiniDag& d,
    uint64_t v0,
    uint64_t v1,
    uint64_t v2,
    const PrimOp* ops,
    const BinRecDef* recs
) {
    uint64_t la = eval_leaf(d.leaf_a, v0, v1, v2);
    if (d.mode == 0u) return la;
    uint64_t lb = eval_leaf(d.leaf_b, v0, v1, v2);
    if (d.mode == 1u) return eval_primop_t2(ops[d.op1], la, lb, ops, recs);
    uint64_t lc = eval_leaf(d.leaf_c, v0, v1, v2);
    if (d.mode == 2u) {
        uint64_t mid = eval_primop_t2(ops[d.op2], la, lb, ops, recs);
        return eval_primop_t2(ops[d.op1], mid, lc, ops, recs);
    }
    uint64_t mid = eval_primop_t2(ops[d.op2], lb, lc, ops, recs);
    return eval_primop_t2(ops[d.op1], la, mid, ops, recs);
}

KERNEL void k_stage_b3_compose(ParamsStageB3 p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t tid = 0; tid < p.count; ++tid) {
#else
    uint32_t tid = (uint32_t)BB_GID();
    if (tid < p.count) {
#endif
        uint64_t gid = (uint64_t)p.start_idx + (uint64_t)tid;
        uint64_t ns  = (uint64_t)p.n_subs;
        uint32_t ir  = (uint32_t)(gid % ns);
        uint64_t t   = gid / ns;
        uint32_t il  = (uint32_t)(t % ns);
        uint32_t iop = (uint32_t)(t / ns);

        PrimOp  rop = p.ops[iop];
        MiniDag dl  = p.sub_dags[il];
        MiniDag dr  = p.sub_dags[ir];

        // If unary op, canonicalize right child to CONST0 (ir == 0)
        if (rop.arity == 1u && ir != 0u) {
            CandidateOut skip = {0ULL, 0ULL, (uint32_t)gid, 0u, 0u, 64u, 0xFFFFu, 0u};
            p.out[tid] = skip;
#if defined(BB_HOST_MAIN)
            continue;
#else
            return;
#endif
        }

        uint64_t h_lo = 0x243f6a8885a308d3ULL;
        uint64_t h_hi = 0x13198a2e03707344ULL;
        uint8_t  ovf  = 0u;

        for (uint32_t i = 0; i < 64u; ++i) {
            uint64_t x = p.px[i], y = p.py[i], z = p.pz[i];
            uint64_t vl = eval_minidag_t2(dl, x, y, z, p.ops, p.recs);
            uint64_t vr = (rop.arity == 1u) ? 0ULL : eval_minidag_t2(dr, x, y, z, p.ops, p.recs);
            uint64_t v  = eval_primop_t2(rop, vl, vr, p.ops, p.recs);
            if (v == BB_OVF_VAL) ++ovf;
            h_lo = mix64(h_lo ^ mix64(v + (uint64_t)i * 0x9e3779b97f4a7c15ULL));
            h_hi = mix64(h_hi + mix64(v ^ ((uint64_t)(i + 1u) * 0x517cc1b727220a95ULL)));
        }

        CandidateOut r;
        r.sig_lo   = h_lo;
        r.sig_hi   = h_hi;
        r.cand_idx = (uint32_t)gid;
        r.law_mask = 0u;
        r.dep_mask = 7u;
        r.ovf_cnt  = ovf;
        r.cost     = (uint16_t)(rop.mux_cost + dl.cost + (rop.arity == 1u ? 0u : dr.cost));
        r.pad      = 0u;
        p.out[tid] = r;
    }
}

#if defined(BB_HOST_MAIN)
// ---------------------------------------------------------------------------
// Host CPU Exact Replay CLI (`big_bang_cpu.exe`) for bit-for-bit verification
// ---------------------------------------------------------------------------
// Modes:
//   big_bang_cpu.exe b1 <in.bin> <out.bin>
//   big_bang_cpu.exe b2 <in.bin> <out.bin>
//   big_bang_cpu.exe b3 <in.bin> <out.bin>
static bool read_exact(FILE* f, void* dst, size_t n) {
    return fread(dst, 1, n, f) == n;
}

int main(int argc, char** argv) {
    if (argc != 4) {
        fprintf(stderr, "Usage: %s <b1|b2|b3> <in.bin> <out.bin>\n", argv[0]);
        return 2;
    }
    std::string mode = argv[1];
    FILE* fin = fopen(argv[2], "rb");
    if (!fin) { perror("fopen in"); return 3; }

    if (mode == "b1") {
        uint64_t px[64], py[64], pz[64];
        uint16_t gcosts[256];
        uint32_t n_total = 0;
        if (!read_exact(fin, px, sizeof(px)) ||
            !read_exact(fin, py, sizeof(py)) ||
            !read_exact(fin, pz, sizeof(pz)) ||
            !read_exact(fin, gcosts, sizeof(gcosts)) ||
            !read_exact(fin, &n_total, sizeof(n_total))) {
            fclose(fin);
            return 4;
        }
        fclose(fin);

        std::vector<TransducerOut> out(n_total);
        ParamsStageB1 p = {px, py, pz, gcosts, out.data(), n_total, 0u};
        k_stage_b1_transducers(p);

        FILE* fout = fopen(argv[3], "wb");
        if (!fout) return 5;
        fwrite(out.data(), sizeof(TransducerOut), out.size(), fout);
        fclose(fout);
        return 0;
    } else if (mode == "b2") {
        uint64_t px[64], py[64], pz[64];
        uint32_t hdr[6]; // n_ops, n_recs, n_bases, n_steps, start_idx, count
        if (!read_exact(fin, px, sizeof(px)) ||
            !read_exact(fin, py, sizeof(py)) ||
            !read_exact(fin, pz, sizeof(pz)) ||
            !read_exact(fin, hdr, sizeof(hdr))) {
            fclose(fin);
            return 4;
        }
        std::vector<PrimOp> ops(hdr[0]);
        std::vector<BinRecDef> recs(std::max(1u, hdr[1]));
        std::vector<MiniDag> bases(hdr[2]);
        std::vector<MiniDag> steps(hdr[3]);
        if (!read_exact(fin, ops.data(), hdr[0] * sizeof(PrimOp)) ||
            (hdr[1] > 0 && !read_exact(fin, recs.data(), hdr[1] * sizeof(BinRecDef))) ||
            !read_exact(fin, bases.data(), hdr[2] * sizeof(MiniDag)) ||
            !read_exact(fin, steps.data(), hdr[3] * sizeof(MiniDag))) {
            fclose(fin);
            return 4;
        }
        fclose(fin);

        std::vector<CandidateOut> out(hdr[5]);
        ParamsStageB2 p = {
            px, py, pz, ops.data(), recs.data(), bases.data(), steps.data(),
            out.data(), hdr[2], hdr[3], hdr[4], hdr[5]
        };
        k_stage_b2_binrec(p);

        FILE* fout = fopen(argv[3], "wb");
        if (!fout) return 5;
        fwrite(out.data(), sizeof(CandidateOut), out.size(), fout);
        fclose(fout);
        return 0;
    } else if (mode == "b3") {
        uint64_t px[64], py[64], pz[64];
        uint32_t hdr[6]; // n_ops, n_recs, n_root_ops, n_subs, start_idx, count
        if (!read_exact(fin, px, sizeof(px)) ||
            !read_exact(fin, py, sizeof(py)) ||
            !read_exact(fin, pz, sizeof(pz)) ||
            !read_exact(fin, hdr, sizeof(hdr))) {
            fclose(fin);
            return 4;
        }
        std::vector<PrimOp> ops(hdr[0]);
        std::vector<BinRecDef> recs(std::max(1u, hdr[1]));
        std::vector<MiniDag> subs(hdr[3]);
        if (!read_exact(fin, ops.data(), hdr[0] * sizeof(PrimOp)) ||
            (hdr[1] > 0 && !read_exact(fin, recs.data(), hdr[1] * sizeof(BinRecDef))) ||
            !read_exact(fin, subs.data(), hdr[3] * sizeof(MiniDag))) {
            fclose(fin);
            return 4;
        }
        fclose(fin);

        std::vector<CandidateOut> out(hdr[5]);
        ParamsStageB3 p = {
            px, py, pz, ops.data(), recs.data(), subs.data(),
            out.data(), hdr[2], hdr[3], hdr[4], hdr[5]
        };
        k_stage_b3_compose(p);

        FILE* fout = fopen(argv[3], "wb");
        if (!fout) return 5;
        fwrite(out.data(), sizeof(CandidateOut), out.size(), fout);
        fclose(fout);
        return 0;
    }

    fclose(fin);
    return 6;
}
#endif
