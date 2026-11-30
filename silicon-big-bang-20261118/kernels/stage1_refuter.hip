// Pure-Silicon Mathematical "Big Bang" — Stage 1A Exhaustive GPU Counterexample Refuter
// (`kernels/stage1_refuter.hip`).
//
// Evaluates all Epoch-6 candidate collision pairs `(LHS_i, RHS_i)` across a dense
// structured bank of boundary, hyperplane, diagonal, and Mersenne/power-of-two integer
// triples `(tx[k], ty[k], tz[k])` on RX 7900 XTX (`gfx1100`), extracting the minimal-index
// exact counterexample witness `(x_0, x_1, x_2)` for every false finite-probe collision.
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
#include <thread>
#define BB_GID() (0ULL)
#define BB_ATOMIC_MIN_U32(p, v) bb_host_atomic_min_u32((p), (v))
static inline void bb_host_atomic_min_u32(uint32_t* p, uint32_t v) {
    uint32_t cur = __atomic_load_n(p, __ATOMIC_RELAXED);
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
#define BB_ATOMIC_MIN_U32(p, v) __atomic_fetch_min((p), (v), __ATOMIC_RELAXED)
#endif

static constexpr uint64_t BB_MAX_VAL = (1ULL << 62) - 1ULL;
static constexpr uint64_t BB_OVF_VAL = 0xFFFFFFFFFFFFFFFFULL;
static constexpr uint32_t NO_CEX_IDX = 0xFFFFFFFFu;

enum OpKind : uint8_t {
    OPK_CONST0 = 0,
    OPK_CONST1 = 1,
    OPK_VAR0   = 2,
    OPK_VAR1   = 3,
    OPK_VAR2   = 4,
    OPK_SCAN0  = 5,
    OPK_SCAN1  = 6,
    OPK_BINREC = 7
};

struct PrimOp {
    uint8_t  kind;
    uint8_t  arity;
    uint16_t mux_cost;
    uint32_t param;
    uint32_t arena_id;
    uint32_t pad;
};
static_assert(sizeof(PrimOp) == 16, "PrimOp must be 16 bytes");

struct MiniDag {
    uint8_t  mode;
    uint8_t  op1;
    uint8_t  op2;
    uint8_t  leaf_a;
    uint8_t  leaf_b;
    uint8_t  leaf_c;
    uint16_t cost;
};
static_assert(sizeof(MiniDag) == 8, "MiniDag must be 8 bytes");

struct BinRecDef {
    MiniDag  base_dag;
    MiniDag  step0_dag;
    MiniDag  step1_dag;
    uint32_t arena_id;
    uint32_t pad;
};
static_assert(sizeof(BinRecDef) == 32, "BinRecDef must be 32 bytes");

// Encodes one side of a Stage-B3 collision equation:
//   is_comp == 0: `sub_dags[il]`
//   is_comp == 1: `ops[iop](sub_dags[il], sub_dags[ir])`
struct SideSpec {
    uint16_t is_comp;
    uint16_t iop;
    uint16_t il;
    uint16_t ir;
};
static_assert(sizeof(SideSpec) == 8, "SideSpec must be 8 bytes");

struct PairSpec {
    SideSpec lhs;
    SideSpec rhs;
};
static_assert(sizeof(PairSpec) == 16, "PairSpec must be 16 bytes");

struct RefuterOut {
    uint32_t cex_idx;
    uint32_t pad0;
    uint64_t cex_x;
    uint64_t cex_y;
    uint64_t cex_z;
    uint64_t lhs_val;
    uint64_t rhs_val;
};
static_assert(sizeof(RefuterOut) == 48, "RefuterOut must be 48 bytes");

DEV uint32_t clz64_safe(uint64_t x) {
    return (x == 0ULL) ? 64u : (uint32_t)__builtin_clzll(x);
}

DEV uint32_t bitlen64(uint64_t x) {
    return 64u - clz64_safe(x);
}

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
        uint32_t idx = s;
        uint32_t ob  = (out_tt >> idx) & 1u;
        if (ob) {
            if (shift >= 62u) return BB_OVF_VAL;
            res |= (1ULL << shift);
        }
    }
    return res;
}

DEV uint64_t eval_leaf(uint8_t leaf, uint64_t v0, uint64_t v1, uint64_t v2) {
    switch (leaf) {
        case 0u: return 0ULL;
        case 1u: return 1ULL;
        case 2u: return v0;
        case 3u: return v1;
        default: return v2;
    }
}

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

DEV uint64_t eval_side(
    const SideSpec& s,
    uint64_t x,
    uint64_t y,
    uint64_t z,
    const PrimOp* ops,
    const BinRecDef* recs,
    const MiniDag* sub_dags
) {
    uint64_t vl = eval_minidag_t2(sub_dags[s.il], x, y, z, ops, recs);
    if (s.is_comp == 0u) return vl;
    const PrimOp& rop = ops[s.iop];
    uint64_t vr = (rop.arity == 1u) ? 0ULL : eval_minidag_t2(sub_dags[s.ir], x, y, z, ops, recs);
    return eval_primop_t2(rop, vl, vr, ops, recs);
}

struct ParamsStage1Search {
    const uint64_t*  tx;
    const uint64_t*  ty;
    const uint64_t*  tz;
    const PrimOp*    ops;
    const BinRecDef* recs;
    const MiniDag*   sub_dags;
    const PairSpec*  pairs;
    uint32_t*        min_cex_idx;
    uint32_t         n_pairs;
    uint32_t         n_triples;
    uint32_t         chunks_per_pair;
    uint32_t         chunk_size;
};

// Phase 1: Parallel search across `(pair_idx, chunk_idx)` finding minimal `k` with `LHS != RHS`
KERNEL void k_epoch6_counterexample_search(ParamsStage1Search p) {
    uint64_t total = (uint64_t)p.n_pairs * (uint64_t)p.chunks_per_pair;
#if defined(BB_HOST_MAIN)
    const unsigned int n_th = 16u;
    std::vector<std::thread> workers;
    workers.reserve(n_th);
    for (unsigned int ti = 0; ti < n_th; ++ti) {
        workers.emplace_back([&, ti]() {
            uint64_t g0 = (total * (uint64_t)ti) / (uint64_t)n_th;
            uint64_t g1 = (total * (uint64_t)(ti + 1u)) / (uint64_t)n_th;
            for (uint64_t gid = g0; gid < g1; ++gid) {
                uint32_t pid   = (uint32_t)(gid / (uint64_t)p.chunks_per_pair);
                uint32_t cid   = (uint32_t)(gid % (uint64_t)p.chunks_per_pair);
                uint32_t k_beg = cid * p.chunk_size;
                uint32_t k_end = k_beg + p.chunk_size;
                if (k_end > p.n_triples) k_end = p.n_triples;
                const PairSpec ps = p.pairs[pid];
                for (uint32_t k = k_beg; k < k_end; ++k) {
                    if (__atomic_load_n(&p.min_cex_idx[pid], __ATOMIC_RELAXED) <= k) break;
                    uint64_t x = p.tx[k], y = p.ty[k], z = p.tz[k];
                    uint64_t vl = eval_side(ps.lhs, x, y, z, p.ops, p.recs, p.sub_dags);
                    uint64_t vr = eval_side(ps.rhs, x, y, z, p.ops, p.recs, p.sub_dags);
                    if (vl != BB_OVF_VAL && vr != BB_OVF_VAL && vl != vr) {
                        BB_ATOMIC_MIN_U32(&p.min_cex_idx[pid], k);
                        break;
                    }
                }
            }
        });
    }
    for (auto& w : workers) w.join();
    uint64_t gid = 0ULL;
    if (gid != 0ULL) {
#else
    uint64_t gid = BB_GID();
    if (gid < total) {
#endif
        uint32_t pid   = (uint32_t)(gid / (uint64_t)p.chunks_per_pair);
        uint32_t cid   = (uint32_t)(gid % (uint64_t)p.chunks_per_pair);
        uint32_t k_beg = cid * p.chunk_size;
        uint32_t k_end = k_beg + p.chunk_size;
        if (k_end > p.n_triples) k_end = p.n_triples;

        const PairSpec ps = p.pairs[pid];
        for (uint32_t k = k_beg; k < k_end; ++k) {
            uint64_t x = p.tx[k];
            uint64_t y = p.ty[k];
            uint64_t z = p.tz[k];
            uint64_t vl = eval_side(ps.lhs, x, y, z, p.ops, p.recs, p.sub_dags);
            uint64_t vr = eval_side(ps.rhs, x, y, z, p.ops, p.recs, p.sub_dags);
            if (vl != BB_OVF_VAL && vr != BB_OVF_VAL && vl != vr) {
                BB_ATOMIC_MIN_U32(&p.min_cex_idx[pid], k);
                break;
            }
        }
    }
}

struct ParamsStage1Materialize {
    const uint64_t*  tx;
    const uint64_t*  ty;
    const uint64_t*  tz;
    const PrimOp*    ops;
    const BinRecDef* recs;
    const MiniDag*   sub_dags;
    const PairSpec*  pairs;
    const uint32_t*  min_cex_idx;
    RefuterOut*      out;
    uint32_t         n_pairs;
    uint32_t         pad;
};

// Phase 2: Materialize exact `(cex_x, cex_y, cex_z, lhs_val, rhs_val)` at `min_cex_idx[pid]`
KERNEL void k_epoch6_materialize_cex(ParamsStage1Materialize p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t pid = 0; pid < p.n_pairs; ++pid) {
#else
    uint32_t pid = (uint32_t)BB_GID();
    if (pid < p.n_pairs) {
#endif
        uint32_t k = p.min_cex_idx[pid];
        RefuterOut r;
        r.cex_idx = k;
        r.pad0    = 0u;
        if (k == NO_CEX_IDX) {
            r.cex_x   = 0ULL;
            r.cex_y   = 0ULL;
            r.cex_z   = 0ULL;
            r.lhs_val = 0ULL;
            r.rhs_val = 0ULL;
        } else {
            uint64_t x = p.tx[k];
            uint64_t y = p.ty[k];
            uint64_t z = p.tz[k];
            r.cex_x   = x;
            r.cex_y   = y;
            r.cex_z   = z;
            r.lhs_val = eval_side(p.pairs[pid].lhs, x, y, z, p.ops, p.recs, p.sub_dags);
            r.rhs_val = eval_side(p.pairs[pid].rhs, x, y, z, p.ops, p.recs, p.sub_dags);
        }
        p.out[pid] = r;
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
    if (argc < 12) {
        std::fprintf(stderr, "Usage: stage1_refuter_cpu <tx> <ty> <tz> <ops> <recs> <subs> <pairs> <out> <n_ops> <n_recs> <n_subs> <n_pairs> <n_triples>\n");
        return 2;
    }
    if (argc < 14) return 2;
    uint32_t n_ops     = (uint32_t)std::strtoul(argv[9],  nullptr, 10);
    uint32_t n_recs    = (uint32_t)std::strtoul(argv[10], nullptr, 10);
    uint32_t n_subs    = (uint32_t)std::strtoul(argv[11], nullptr, 10);
    uint32_t n_pairs   = (uint32_t)std::strtoul(argv[12], nullptr, 10);
    uint32_t n_triples = (uint32_t)std::strtoul(argv[13], nullptr, 10);

    std::vector<uint64_t>   tx(n_triples), ty(n_triples), tz(n_triples);
    std::vector<PrimOp>     ops(n_ops);
    std::vector<BinRecDef>  recs(n_recs);
    std::vector<MiniDag>    subs(n_subs);
    std::vector<PairSpec>   pairs(n_pairs);
    std::vector<uint32_t>   min_cex(n_pairs, NO_CEX_IDX);
    std::vector<RefuterOut> out(n_pairs);

    if (!read_vec(argv[1], tx.data(), tx.size() * sizeof(uint64_t))) return 3;
    if (!read_vec(argv[2], ty.data(), ty.size() * sizeof(uint64_t))) return 3;
    if (!read_vec(argv[3], tz.data(), tz.size() * sizeof(uint64_t))) return 3;
    if (!read_vec(argv[4], ops.data(), ops.size() * sizeof(PrimOp))) return 3;
    if (!read_vec(argv[5], recs.data(), recs.size() * sizeof(BinRecDef))) return 3;
    if (!read_vec(argv[6], subs.data(), subs.size() * sizeof(MiniDag))) return 3;
    if (!read_vec(argv[7], pairs.data(), pairs.size() * sizeof(PairSpec))) return 3;

    uint32_t chunk_sz = 256u;
    uint32_t chunks_per_pair = (n_triples + chunk_sz - 1u) / chunk_sz;

    ParamsStage1Search ps{
        tx.data(), ty.data(), tz.data(),
        ops.data(), recs.data(), subs.data(), pairs.data(),
        min_cex.data(),
        n_pairs, n_triples, chunks_per_pair, chunk_sz
    };
    k_epoch6_counterexample_search(ps);

    ParamsStage1Materialize pm{
        tx.data(), ty.data(), tz.data(),
        ops.data(), recs.data(), subs.data(), pairs.data(),
        min_cex.data(), out.data(),
        n_pairs, 0u
    };
    k_epoch6_materialize_cex(pm);

    if (!write_vec(argv[8], out.data(), out.size() * sizeof(RefuterOut))) return 4;
    return 0;
}
#endif
