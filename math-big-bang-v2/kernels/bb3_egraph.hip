// SILICON-GENESIS Phase 2B — 60-Bit Split-SoA Bank-Padded LDS E-Graph & Boruvka EProof Compiler
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO FP, ZERO scratch spills, ZERO integer divisions.
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//       -std=c++17 -Wall -Wextra -Werror kernels/bb3_egraph.hip \
//       -o E:\math-big-bang-v2\hsaco\bb3_egraph.hsaco

#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(32, 32)))
#define LDS __attribute__((shared))
#define LDS_PTR

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;

static constexpr uint32_t EG_MAX_NODES = 128u;
static constexpr uint32_t EG_STRIDE    = 132u; // +4 bank-padding (eliminates 32-bank LDS conflicts)
static constexpr uint32_t EG_MAX_RULES = 32u;
static constexpr uint32_t EG_MAX_CSR   = 368u;
static constexpr uint32_t EG_MAX_STEPS = 62u;

// E-node op[11:0] encodings (located in hi[27:16])
// op[11] == 0: direct node (op[10:8] = kind: 0=VAR,1=CONST,2=UNARY,3=BIN_NONCOMM,4=BIN_ASSOC,5=BIN_AC,6=PARTIAL,7=WIRE_TUPLE)
// op[11] == 1: CSR indirect (op[10:8] = 0: ACBagPool, 1: HyperEdgePool, 2: AssocChainPool)
static constexpr uint32_t KIND_BIN_ASSOC  = 4u;
static constexpr uint32_t KIND_BIN_AC     = 5u;
static constexpr uint32_t CSR_AC_BAG      = 0u;
static constexpr uint32_t CSR_HYPEREDGE   = 1u;
static constexpr uint32_t CSR_ASSOC_CHAIN = 2u;

// Rule kinds
static constexpr uint32_t RULE_DIRECT_EQ     = 1u;
static constexpr uint32_t RULE_PARTIAL_GUARD = 4u;
static constexpr uint32_t RULE_HYPEREDGE     = 5u;

// EProof step kinds
static constexpr uint32_t STEP_REFL          = 1u;
static constexpr uint32_t STEP_RULE_INST     = 3u;
static constexpr uint32_t STEP_ASSOC_REASSOC = 4u;
static constexpr uint32_t STEP_AC_MULTISET   = 5u;
static constexpr uint32_t STEP_CONG_ORDERED  = 6u;
static constexpr uint32_t STEP_PARTIAL_GUARD = 7u;

// Tape status codes
static constexpr uint64_t TAPE_NOT_PROVED      = 0ULL;
static constexpr uint64_t TAPE_PROVED          = 1ULL;
static constexpr uint64_t TAPE_REJECT_GUARD    = 2ULL;
static constexpr uint64_t TAPE_REJECT_SORT     = 3ULL;
static constexpr uint64_t TAPE_REJECT_WIRE     = 5ULL;
static constexpr uint64_t TAPE_MAGIC           = 0x0001334652504500ULL;

struct alignas(32) EGraphRule {
    uint32_t rule_id;
    uint32_t rule_kind;
    uint32_t lhs_op_sort;   // [op:12 | sort:4 | aux:16]
    uint32_t rhs_op_sort;   // [op:12 | sort:4 | aux:16]
    uint32_t req_def_mask;  // required proven DefMask bits
    uint32_t lhs_pattern;   // node_a id (for DIRECT/PARTIAL) or op pattern
    uint32_t rhs_pattern;   // node_b id (for DIRECT/PARTIAL) or target pattern
    uint32_t wire_flags;    // bit0: strict wire order; bit1: strict multiset multiplicity
};

struct alignas(64) EGraphProblem {
    uint32_t num_nodes;
    uint32_t num_rules;
    uint32_t csr_len;
    uint32_t max_iters;
    uint32_t query_lhs;
    uint32_t query_rhs;
    uint32_t def_mask_proven;
    uint32_t flags;
    uint32_t reserved[8];
    uint32_t enodes_lo[EG_MAX_NODES];
    uint32_t enodes_hi[EG_MAX_NODES];
    EGraphRule rules[EG_MAX_RULES];
    uint32_t csr_offsets[EG_MAX_NODES];
    uint32_t csr_pool[EG_MAX_CSR];
};

struct alignas(32) EProofStep {
    uint64_t meta_packed;      // step_kind:16 | rule_id:16 | sort_id:8 | req_def_mask:24
    uint64_t nodes_packed;     // from_node:32 | to_node:32
    uint64_t from_orig_packed; // orig_lo:32 | orig_hi:32
    uint64_t to_orig_packed;   // orig_lo:32 | orig_hi:32
};

struct alignas(64) EProofTape {
    uint64_t magic;
    uint64_t status;
    uint64_t num_steps;
    uint64_t query_lhs;
    uint64_t query_rhs;
    uint64_t def_mask_proven;
    uint64_t roots_packed;     // final_root_lhs:32 | final_root_rhs:32
    uint64_t stats_packed;     // sat_iters:32 | total_unions:32
    EProofStep steps[EG_MAX_STEPS];
};

static_assert(sizeof(EGraphRule) == 32, "EGraphRule must be 32 B");
static_assert(sizeof(EGraphProblem) == 4096, "EGraphProblem must be 4096 B");
static_assert(sizeof(EProofStep) == 32, "EProofStep must be 32 B");
static_assert(sizeof(EProofTape) == 2048, "EProofTape must be 2048 B");

// Field extractors for 60-bit split-SoA E-node
DEV uint32_t enode_op(uint32_t hi)       { return (hi >> 16) & 0xFFFu; }
DEV uint32_t enode_kind(uint32_t hi)     { return (hi >> 24) & 7u; }
DEV uint32_t enode_is_csr(uint32_t hi)   { return (hi >> 27) & 1u; }
DEV uint32_t enode_sort(uint32_t hi)     { return (hi >> 12) & 0xFu; }
DEV uint32_t enode_guard(uint32_t hi)    { return (hi >> 8) & 0xFu; }
DEV uint32_t enode_flags(uint32_t hi)    { return hi & 0xFFu; }
DEV uint32_t enode_c0(uint32_t lo)       { return lo & 0xFFFFu; }
DEV uint32_t enode_c1(uint32_t lo)       { return (lo >> 16) & 0xFFFFu; }

DEV uint32_t guard_bit_mask(uint32_t guard_id) {
    return (guard_id == 0u) ? 0u : (1u << (guard_id - 1u));
}

DEV uint32_t uf_find_lds(LDS_PTR uint32_t* uf_parent, uint32_t x) {
    uint32_t cur = x;
    #pragma clang loop unroll(disable)
    for (uint32_t guard = 0u; guard < EG_MAX_NODES; guard++) {
        uint32_t p = uf_parent[cur];
        if (p == cur) return cur;
        cur = p;
    }
    return cur;
}

// Re-root node `x` in the uncompressed Boruvka proof forest so `x` becomes root of its tree
DEV void pf_reroot(
    LDS_PTR uint32_t* pf_parent,
    LDS_PTR uint32_t* pf_kind,
    LDS_PTR uint32_t* pf_rule,
    LDS_PTR uint32_t* pf_src,
    LDS_PTR uint32_t* pf_dst,
    LDS_PTR uint32_t* tmp_chain,
    uint32_t x
) {
    uint32_t len = 0u;
    uint32_t cur = x;
    #pragma clang loop unroll(disable)
    while (len < EG_MAX_NODES) {
        tmp_chain[len++] = cur;
        uint32_t p = pf_parent[cur];
        if (p == cur) break;
        cur = p;
    }
    // Reverse edges along tmp_chain[len-1 .. 0]
    #pragma clang loop unroll(disable)
    for (uint32_t i = len; i > 1u; i--) {
        uint32_t child = tmp_chain[i - 2u];
        uint32_t par   = tmp_chain[i - 1u];
        pf_parent[par] = child;
        pf_kind[par]   = pf_kind[child];
        pf_rule[par]   = pf_rule[child];
        // Reverse edge orientation (dst -> src)
        pf_src[par]    = pf_dst[child];
        pf_dst[par]    = pf_src[child];
    }
    pf_parent[x] = x;
    pf_kind[x]   = 0u;
    pf_rule[x]   = 0u;
    pf_src[x]    = x;
    pf_dst[x]    = x;
}

// Extract ordered associative chain for BIN_ASSOC / CSR_ASSOC_CHAIN into buf[0..max_n)
// Strictly preserves left-to-right operand order (SM-10: NEVER sorts or commutes!).
DEV uint32_t extract_assoc_chain(
    LDS_PTR uint32_t* cur_lo,
    LDS_PTR uint32_t* cur_hi,
    LDS_PTR uint32_t* uf_parent,
    LDS_PTR uint32_t* csr_pool,
    uint32_t num_nodes,
    uint32_t csr_len,
    uint32_t node_idx,
    uint32_t target_op_sym,
    LDS_PTR uint32_t* out_buf
) {
    uint32_t hi = cur_hi[node_idx];
    uint32_t lo = cur_lo[node_idx];
    if (enode_is_csr(hi) && enode_kind(hi) == CSR_ASSOC_CHAIN) {
        uint32_t off = enode_c0(lo);
        uint32_t cnt = enode_c1(lo);
        if (cnt > 32u || off + cnt > csr_len) return 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < cnt; k++) {
            uint32_t cid = csr_pool[off + k];
            out_buf[k] = (cid < num_nodes) ? uf_find_lds(uf_parent, cid) : cid;
        }
        return cnt;
    }
    // Direct binary associative tree (depth <= 2 flattened left-to-right)
    uint32_t c0 = enode_c0(lo);
    uint32_t c1 = enode_c1(lo);
    uint32_t out_n = 0u;
    if (c0 < num_nodes && !enode_is_csr(cur_hi[c0]) && enode_kind(cur_hi[c0]) == KIND_BIN_ASSOC
        && (enode_op(cur_hi[c0]) & 0xFFu) == target_op_sym) {
        uint32_t lc0 = enode_c0(cur_lo[c0]);
        uint32_t lc1 = enode_c1(cur_lo[c0]);
        out_buf[out_n++] = (lc0 < num_nodes) ? uf_find_lds(uf_parent, lc0) : lc0;
        out_buf[out_n++] = (lc1 < num_nodes) ? uf_find_lds(uf_parent, lc1) : lc1;
    } else {
        out_buf[out_n++] = (c0 < num_nodes) ? uf_find_lds(uf_parent, c0) : c0;
    }
    if (c1 < num_nodes && !enode_is_csr(cur_hi[c1]) && enode_kind(cur_hi[c1]) == KIND_BIN_ASSOC
        && (enode_op(cur_hi[c1]) & 0xFFu) == target_op_sym) {
        uint32_t rc0 = enode_c0(cur_lo[c1]);
        uint32_t rc1 = enode_c1(cur_lo[c1]);
        out_buf[out_n++] = (rc0 < num_nodes) ? uf_find_lds(uf_parent, rc0) : rc0;
        out_buf[out_n++] = (rc1 < num_nodes) ? uf_find_lds(uf_parent, rc1) : rc1;
    } else {
        out_buf[out_n++] = (c1 < num_nodes) ? uf_find_lds(uf_parent, c1) : c1;
    }
    return out_n;
}

// Extract canonical sorted MULTISET for BIN_AC / CSR_AC_BAG into out_buf[0..k)
// Each entry packs (canon_eclass:16 | multiplicity:16).
// CRITICAL ANTI-VACUITY LAW (SM-09): Sums multiplicities — NEVER set-deduplicates!
DEV uint32_t extract_ac_multiset(
    LDS_PTR uint32_t* cur_lo,
    LDS_PTR uint32_t* cur_hi,
    LDS_PTR uint32_t* uf_parent,
    LDS_PTR uint32_t* csr_pool,
    uint32_t num_nodes,
    uint32_t csr_len,
    uint32_t node_idx,
    uint32_t target_op_sym,
    LDS_PTR uint32_t* out_buf
) {
    uint32_t hi = cur_hi[node_idx];
    uint32_t lo = cur_lo[node_idx];
    uint32_t raw_cnt = 0u;

    if (enode_is_csr(hi) && enode_kind(hi) == CSR_AC_BAG) {
        uint32_t off = enode_c0(lo);
        uint32_t cnt = enode_c1(lo);
        if (cnt > 32u || off + cnt > csr_len) return 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t k = 0u; k < cnt; k++) {
            uint32_t entry = csr_pool[off + k];
            uint32_t cid = entry & 0xFFFFu;
            uint32_t mul = (entry >> 16) & 0xFFFFu;
            if (mul == 0u) mul = 1u;
            uint32_t r = (cid < num_nodes) ? uf_find_lds(uf_parent, cid) : cid;
            out_buf[raw_cnt++] = (r & 0xFFFFu) | (mul << 16);
        }
    } else {
        uint32_t c0 = enode_c0(lo);
        uint32_t c1 = enode_c1(lo);
        if (c0 < num_nodes && !enode_is_csr(cur_hi[c0]) && enode_kind(cur_hi[c0]) == KIND_BIN_AC
            && (enode_op(cur_hi[c0]) & 0xFFu) == target_op_sym) {
            uint32_t a = enode_c0(cur_lo[c0]);
            uint32_t b = enode_c1(cur_lo[c0]);
            out_buf[raw_cnt++] = ((a < num_nodes ? uf_find_lds(uf_parent, a) : a) & 0xFFFFu) | (1u << 16);
            out_buf[raw_cnt++] = ((b < num_nodes ? uf_find_lds(uf_parent, b) : b) & 0xFFFFu) | (1u << 16);
        } else {
            out_buf[raw_cnt++] = ((c0 < num_nodes ? uf_find_lds(uf_parent, c0) : c0) & 0xFFFFu) | (1u << 16);
        }
        if (c1 < num_nodes && !enode_is_csr(cur_hi[c1]) && enode_kind(cur_hi[c1]) == KIND_BIN_AC
            && (enode_op(cur_hi[c1]) & 0xFFu) == target_op_sym) {
            uint32_t a = enode_c0(cur_lo[c1]);
            uint32_t b = enode_c1(cur_lo[c1]);
            out_buf[raw_cnt++] = ((a < num_nodes ? uf_find_lds(uf_parent, a) : a) & 0xFFFFu) | (1u << 16);
            out_buf[raw_cnt++] = ((b < num_nodes ? uf_find_lds(uf_parent, b) : b) & 0xFFFFu) | (1u << 16);
        } else {
            out_buf[raw_cnt++] = ((c1 < num_nodes ? uf_find_lds(uf_parent, c1) : c1) & 0xFFFFu) | (1u << 16);
        }
    }

    // Insertion sort by canon_eclass ascending
    #pragma clang loop unroll(disable)
    for (uint32_t i = 1u; i < raw_cnt; i++) {
        uint32_t key = out_buf[i];
        uint32_t key_c = key & 0xFFFFu;
        uint32_t j = i;
        while (j > 0u && (out_buf[j - 1u] & 0xFFFFu) > key_c) {
            out_buf[j] = out_buf[j - 1u];
            j--;
        }
        out_buf[j] = key;
    }

    // Coalesce identical canon_eclass by SUMMING multiplicities (NEVER set-dedup!)
    uint32_t out_n = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < raw_cnt; i++) {
        uint32_t cid = out_buf[i] & 0xFFFFu;
        uint32_t mul = (out_buf[i] >> 16) & 0xFFFFu;
        if (out_n > 0u && (out_buf[out_n - 1u] & 0xFFFFu) == cid) {
            uint32_t prev_mul = (out_buf[out_n - 1u] >> 16) & 0xFFFFu;
            out_buf[out_n - 1u] = cid | (((prev_mul + mul) & 0xFFFFu) << 16);
        } else {
            out_buf[out_n++] = cid | (mul << 16);
        }
    }
    return out_n;
}

// ---------------------------------------------------------------------------
// Kernel: bb3_egraph_saturate (1 Wave32 per EGraphProblem)
// ---------------------------------------------------------------------------

KERNEL void bb3_egraph_saturate(
    const EGraphProblem* problems,
    uint32_t problem_count,
    EProofTape* out_tapes
) {
    uint32_t pid = __builtin_amdgcn_workgroup_id_x();
    uint32_t lane = __builtin_amdgcn_workitem_id_x();
    if (pid >= problem_count) return;

    // Bank-padded split-SoA LDS tables (~11.3 KiB <= 32 KiB, 0 private spills)
    static LDS uint32_t cur_lo[EG_STRIDE];
    static LDS uint32_t cur_hi[EG_STRIDE];
    static LDS uint32_t orig_lo[EG_STRIDE];
    static LDS uint32_t orig_hi[EG_STRIDE];
    static LDS uint32_t uf_parent[EG_STRIDE];
    static LDS uint32_t pf_parent[EG_STRIDE];
    static LDS uint32_t pf_kind[EG_STRIDE];
    static LDS uint32_t pf_rule[EG_STRIDE];
    static LDS uint32_t pf_src[EG_STRIDE];
    static LDS uint32_t pf_dst[EG_STRIDE];
    static LDS uint32_t csr_pool[EG_MAX_CSR];

    static LDS uint32_t pend_a[EG_STRIDE];
    static LDS uint32_t pend_b[EG_STRIDE];
    static LDS uint32_t pend_kind[EG_STRIDE];
    static LDS uint32_t pend_rule[EG_STRIDE];
    static LDS uint32_t ulog_a[EG_MAX_STEPS];
    static LDS uint32_t ulog_b[EG_MAX_STEPS];
    static LDS uint32_t ulog_kind[EG_MAX_STEPS];
    static LDS uint32_t ulog_rule[EG_MAX_STEPS];
    static LDS uint32_t scratch_a[66];
    static LDS uint32_t scratch_b[66];
    static LDS uint32_t path_u[EG_STRIDE];
    static LDS uint32_t pend_cnt_lds;
    static LDS uint32_t reject_code_lds;
    static LDS uint32_t total_unions_lds;
    static LDS uint32_t sat_iters_lds;
    static LDS uint32_t ulog_cnt_lds;

    const EGraphProblem* prob = &problems[pid];
    uint32_t num_nodes = prob->num_nodes;
    if (num_nodes > EG_MAX_NODES) num_nodes = EG_MAX_NODES;
    uint32_t num_rules = prob->num_rules;
    if (num_rules > EG_MAX_RULES) num_rules = EG_MAX_RULES;
    uint32_t csr_len = prob->csr_len;
    if (csr_len > EG_MAX_CSR) csr_len = EG_MAX_CSR;
    uint32_t max_iters = prob->max_iters;
    if (max_iters > 32u) max_iters = 32u;
    uint32_t def_mask_proven = prob->def_mask_proven;

    // Parallel Wave32 load into bank-padded LDS
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < num_nodes; i += 32u) {
        uint32_t lo = prob->enodes_lo[i];
        uint32_t hi = prob->enodes_hi[i];
        cur_lo[i] = lo;
        cur_hi[i] = hi;
        orig_lo[i] = lo;
        orig_hi[i] = hi;
        uf_parent[i] = i;
        pf_parent[i] = i;
        pf_kind[i] = 0u;
        pf_rule[i] = 0u;
        pf_src[i] = i;
        pf_dst[i] = i;
    }
    #pragma clang loop unroll(disable)
    for (uint32_t i = lane; i < csr_len; i += 32u) {
        csr_pool[i] = prob->csr_pool[i];
    }
    if (lane == 0u) {
        pend_cnt_lds = 0u;
        reject_code_lds = 0u;
        total_unions_lds = 0u;
        sat_iters_lds = 0u;
        ulog_cnt_lds = 0u;
    }
    __builtin_amdgcn_s_barrier();

    // Iterative saturation loop
    #pragma clang loop unroll(disable)
    for (uint32_t iter = 0u; iter < max_iters; iter++) {
        if (lane == 0u) pend_cnt_lds = 0u;
        __builtin_amdgcn_s_barrier();

        // Phase A: Rule matching (Wave32 parallel, 1 lane per rule, deterministic prefix-sum union_idx!)
        uint32_t has_match = 0u;
        uint32_t m_a = 0u, m_b = 0u, m_kind = 0u, m_rule = 0u;
        uint32_t lane_rej = 0u;

        if (lane < num_rules) {
            const EGraphRule rl = prob->rules[lane];
            if (rl.rule_kind == RULE_DIRECT_EQ || rl.rule_kind == RULE_PARTIAL_GUARD) {
                uint32_t na = rl.lhs_pattern;
                uint32_t nb = rl.rhs_pattern;
                if (na < num_nodes && nb < num_nodes) {
                    uint32_t sa = enode_sort(orig_hi[na]);
                    uint32_t sb = enode_sort(orig_hi[nb]);
                    uint32_t lhs_sort = (rl.lhs_op_sort >> 12) & 0xFu;
                    uint32_t rhs_sort = (rl.rhs_op_sort >> 12) & 0xFu;
                    uint32_t ga = guard_bit_mask(enode_guard(orig_hi[na]));
                    uint32_t gb = guard_bit_mask(enode_guard(orig_hi[nb]));
                    uint32_t req = rl.req_def_mask | ga | gb;

                    if (sa != sb || sa != lhs_sort || sb != rhs_sort) {
                        // Cross-sort INST blocked (SM-11)!
                        lane_rej = (uint32_t)TAPE_REJECT_SORT;
                    } else if ((def_mask_proven & req) != req) {
                        // Unguarded partial op blocked (SM-11)!
                        lane_rej = (uint32_t)TAPE_REJECT_GUARD;
                    } else if (uf_find_lds(uf_parent, na) != uf_find_lds(uf_parent, nb)) {
                        has_match = 1u;
                        m_a = na;
                        m_b = nb;
                        m_kind = (rl.rule_kind == RULE_PARTIAL_GUARD) ? STEP_PARTIAL_GUARD : STEP_RULE_INST;
                        m_rule = rl.rule_id;
                    }
                }
            } else if (rl.rule_kind == RULE_HYPEREDGE) {
                // Multi-output ordered wire rule: verify exact positional wire match (SM-12!)
                uint32_t na = rl.lhs_pattern;
                uint32_t nb = rl.rhs_pattern;
                if (na < num_nodes && nb < num_nodes) {
                    uint32_t hia = orig_hi[na], hib = orig_hi[nb];
                    uint32_t loa = orig_lo[na], lob = orig_lo[nb];
                    if (enode_is_csr(hia) && enode_is_csr(hib)
                        && enode_kind(hia) == CSR_HYPEREDGE && enode_kind(hib) == CSR_HYPEREDGE
                        && enode_sort(hia) == enode_sort(hib)) {
                        uint32_t offa = enode_c0(loa), lena = enode_c1(loa);
                        uint32_t offb = enode_c0(lob), lenb = enode_c1(lob);
                        bool wire_ok = (lena == lenb && lena >= 2u && offa + lena <= csr_len && offb + lenb <= csr_len);
                        if (wire_ok) {
                            #pragma clang loop unroll(disable)
                            for (uint32_t w = 0u; w < lena; w++) {
                                uint32_t wa = csr_pool[offa + w];
                                uint32_t wb = csr_pool[offb + w];
                                if (w >= 2u) {
                                    wa = (wa < num_nodes) ? uf_find_lds(uf_parent, wa) : wa;
                                    wb = (wb < num_nodes) ? uf_find_lds(uf_parent, wb) : wb;
                                }
                                if (wa != wb) { wire_ok = false; break; }
                            }
                        }
                        if (!wire_ok) {
                            lane_rej = (uint32_t)TAPE_REJECT_WIRE;
                        } else if (uf_find_lds(uf_parent, na) != uf_find_lds(uf_parent, nb)) {
                            has_match = 1u;
                            m_a = na;
                            m_b = nb;
                            m_kind = STEP_CONG_ORDERED;
                            m_rule = rl.rule_id;
                        }
                    } else {
                        lane_rej = (uint32_t)TAPE_REJECT_WIRE;
                    }
                }
            }
        }

        // Wave32 ballot + exclusive prefix-sum for deterministic union_idx
        uint32_t ballot = __builtin_amdgcn_ballot_w32(has_match != 0u);
        uint32_t lane_mask = (lane == 0u) ? 0u : ((1u << lane) - 1u);
        uint32_t union_idx = (uint32_t)__builtin_popcount(ballot & lane_mask);
        uint32_t wave_total = (uint32_t)__builtin_popcount(ballot);
        if (has_match && union_idx < EG_MAX_NODES) {
            pend_a[union_idx] = m_a;
            pend_b[union_idx] = m_b;
            pend_kind[union_idx] = m_kind;
            pend_rule[union_idx] = m_rule;
        }
        if (lane_rej != 0u) {
            __atomic_fetch_max(&reject_code_lds, lane_rej, __ATOMIC_RELAXED);
        }
        if (lane == 0u) {
            pend_cnt_lds = (wave_total < EG_MAX_NODES) ? wave_total : EG_MAX_NODES;
        }
        __builtin_amdgcn_s_barrier();

        // Phase B (Lane 0 deterministic): Structural congruence, Assoc-only, AC-multiset, HyperEdge wire-ordered
        uint32_t iter_unions = 0u;
        if (lane == 0u) {
            uint32_t pcnt = pend_cnt_lds;
            // Discover pairwise structural congruences / Assoc / AC / HyperEdge matches
            #pragma clang loop unroll(disable)
            for (uint32_t i = 0u; i < num_nodes && pcnt < EG_MAX_NODES; i++) {
                uint32_t hi_i = orig_hi[i];
                uint32_t lo_i = orig_lo[i];
                uint32_t g_i = guard_bit_mask(enode_guard(hi_i));
                if ((def_mask_proven & g_i) != g_i) continue;

                #pragma clang loop unroll(disable)
                for (uint32_t j = i + 1u; j < num_nodes && pcnt < EG_MAX_NODES; j++) {
                    if (uf_find_lds(uf_parent, i) == uf_find_lds(uf_parent, j)) continue;
                    uint32_t hi_j = orig_hi[j];
                    uint32_t lo_j = orig_lo[j];
                    if (enode_sort(hi_i) != enode_sort(hi_j)) continue;
                    uint32_t g_j = guard_bit_mask(enode_guard(hi_j));
                    if ((def_mask_proven & g_j) != g_j) continue;
                    if (enode_guard(hi_i) != enode_guard(hi_j)) continue;

                    uint32_t sym_i = enode_op(hi_i) & 0xFFu;
                    uint32_t sym_j = enode_op(hi_j) & 0xFFu;
                    if (sym_i != sym_j) continue;

                    uint32_t matched_kind = 0u;
                    uint32_t is_csr_i = enode_is_csr(hi_i);
                    uint32_t is_csr_j = enode_is_csr(hi_j);
                    uint32_t k_i = enode_kind(hi_i);
                    uint32_t k_j = enode_kind(hi_j);

                    // Case 1: AC-Multiset matching (ONLY for BIN_AC / CSR_AC_BAG; SM-09 preserves multiplicity!)
                    bool ac_i = (is_csr_i && k_i == CSR_AC_BAG) || (!is_csr_i && k_i == KIND_BIN_AC);
                    bool ac_j = (is_csr_j && k_j == CSR_AC_BAG) || (!is_csr_j && k_j == KIND_BIN_AC);
                    if (ac_i && ac_j && ((prob->flags & 1u) != 0u)) {
                        uint32_t na = extract_ac_multiset(orig_lo, orig_hi, uf_parent, csr_pool, num_nodes, csr_len, i, sym_i, scratch_a);
                        uint32_t nb = extract_ac_multiset(orig_lo, orig_hi, uf_parent, csr_pool, num_nodes, csr_len, j, sym_j, scratch_b);
                        if (na > 0u && na == nb) {
                            bool eq = true;
                            #pragma clang loop unroll(disable)
                            for (uint32_t t = 0u; t < na; t++) {
                                if (scratch_a[t] != scratch_b[t]) { eq = false; break; }
                            }
                            if (eq) matched_kind = STEP_AC_MULTISET;
                        }
                    }
                    // Case 2: Assoc-Only ordered chain (ONLY for BIN_ASSOC / CSR_ASSOC_CHAIN; SM-10 NEVER commutes!)
                    else if (
                        ((is_csr_i && k_i == CSR_ASSOC_CHAIN) || (!is_csr_i && k_i == KIND_BIN_ASSOC)) &&
                        ((is_csr_j && k_j == CSR_ASSOC_CHAIN) || (!is_csr_j && k_j == KIND_BIN_ASSOC)) &&
                        ((prob->flags & 2u) != 0u)
                    ) {
                        uint32_t na = extract_assoc_chain(orig_lo, orig_hi, uf_parent, csr_pool, num_nodes, csr_len, i, sym_i, scratch_a);
                        uint32_t nb = extract_assoc_chain(orig_lo, orig_hi, uf_parent, csr_pool, num_nodes, csr_len, j, sym_j, scratch_b);
                        if (na > 0u && na == nb) {
                            bool eq = true;
                            #pragma clang loop unroll(disable)
                            for (uint32_t t = 0u; t < na; t++) {
                                if (scratch_a[t] != scratch_b[t]) { eq = false; break; }
                            }
                            if (eq) matched_kind = STEP_ASSOC_REASSOC;
                        }
                    }
                    // Case 3: Multi-Output Ordered HyperEdgePool (SM-12: strictly positional wires!)
                    else if (is_csr_i && is_csr_j && k_i == CSR_HYPEREDGE && k_j == CSR_HYPEREDGE) {
                        uint32_t off_i = enode_c0(lo_i), len_i = enode_c1(lo_i);
                        uint32_t off_j = enode_c0(lo_j), len_j = enode_c1(lo_j);
                        if (len_i == len_j && len_i >= 2u && off_i + len_i <= csr_len && off_j + len_j <= csr_len) {
                            uint32_t in_a = csr_pool[off_i], out_a = csr_pool[off_i + 1u];
                            uint32_t in_b = csr_pool[off_j], out_b = csr_pool[off_j + 1u];
                            if (in_a == in_b && out_a == out_b && (2u + in_a + out_a) == len_i) {
                                bool eq = true;
                                #pragma clang loop unroll(disable)
                                for (uint32_t w = 0u; w < in_a + out_a; w++) {
                                    uint32_t wi = csr_pool[off_i + 2u + w];
                                    uint32_t wj = csr_pool[off_j + 2u + w];
                                    uint32_t ri = (wi < num_nodes) ? uf_find_lds(uf_parent, wi) : wi;
                                    uint32_t rj = (wj < num_nodes) ? uf_find_lds(uf_parent, wj) : wj;
                                    if (ri != rj) { eq = false; break; }
                                }
                                if (eq) matched_kind = STEP_CONG_ORDERED;
                            }
                        }
                    }
                    // Case 4: Direct node ordered congruence (NONCOMM, UNARY, PARTIAL, WIRE_TUPLE)
                    else if (!is_csr_i && !is_csr_j && k_i == k_j && k_i >= 2u && enode_flags(hi_i) == enode_flags(hi_j)) {
                        uint32_t c0i = enode_c0(lo_i), c1i = enode_c1(lo_i);
                        uint32_t c0j = enode_c0(lo_j), c1j = enode_c1(lo_j);
                        uint32_t r0i = (c0i < num_nodes) ? uf_find_lds(uf_parent, c0i) : c0i;
                        uint32_t r0j = (c0j < num_nodes) ? uf_find_lds(uf_parent, c0j) : c0j;
                        uint32_t r1i = (c1i < num_nodes) ? uf_find_lds(uf_parent, c1i) : c1i;
                        uint32_t r1j = (c1j < num_nodes) ? uf_find_lds(uf_parent, c1j) : c1j;
                        if (r0i == r0j && r1i == r1j) {
                            matched_kind = STEP_CONG_ORDERED;
                        }
                    }

                    if (matched_kind != 0u) {
                        pend_a[pcnt] = i;
                        pend_b[pcnt] = j;
                        pend_kind[pcnt] = matched_kind;
                        pend_rule[pcnt] = 0u;
                        pcnt++;
                    }
                }
            }

            // Apply deterministic pending unions in ascending union_idx order
            #pragma clang loop unroll(disable)
            for (uint32_t u = 0u; u < pcnt; u++) {
                uint32_t na = pend_a[u];
                uint32_t nb = pend_b[u];
                uint32_t ra = uf_find_lds(uf_parent, na);
                uint32_t rb = uf_find_lds(uf_parent, nb);
                if (ra != rb) {
                    if (ra < rb) uf_parent[rb] = ra;
                    else uf_parent[ra] = rb;

                    // Update uncompressed Boruvka proof forest: re-root nb, attach nb -> na
                    pf_reroot(pf_parent, pf_kind, pf_rule, pf_src, pf_dst, path_u, nb);
                    pf_parent[nb] = na;
                    pf_kind[nb]   = pend_kind[u];
                    pf_rule[nb]   = pend_rule[u];
                    pf_src[nb]    = nb;
                    pf_dst[nb]    = na;
                    if (ulog_cnt_lds < EG_MAX_STEPS) {
                        uint32_t ui = ulog_cnt_lds++;
                        ulog_a[ui]    = na;
                        ulog_b[ui]    = nb;
                        ulog_kind[ui] = pend_kind[u];
                        ulog_rule[ui] = pend_rule[u];
                    }
                    iter_unions++;
                }
            }
            total_unions_lds += iter_unions;
            sat_iters_lds = iter + 1u;
            pend_cnt_lds = iter_unions;
        }
        __builtin_amdgcn_s_barrier();

        if (pend_cnt_lds == 0u) break;
    }

    // Boruvka Proof-Forest LCA Extraction -> EProofTape (Lane 0)
    if (lane == 0u) {
        EProofTape* tape = &out_tapes[pid];
        uint32_t ql = prob->query_lhs;
        uint32_t qr = prob->query_rhs;
        uint32_t rl = (ql < num_nodes) ? uf_find_lds(uf_parent, ql) : ql;
        uint32_t rr = (qr < num_nodes) ? uf_find_lds(uf_parent, qr) : qr;

        tape->magic = TAPE_MAGIC;
        tape->query_lhs = (uint64_t)ql;
        tape->query_rhs = (uint64_t)qr;
        tape->def_mask_proven = (uint64_t)def_mask_proven;
        tape->roots_packed = (uint64_t)rl | ((uint64_t)rr << 32);
        tape->stats_packed = (uint64_t)sat_iters_lds | ((uint64_t)total_unions_lds << 32);

        if (ql < num_nodes && qr < num_nodes && rl == rr) {
            if (ql == qr) {
                tape->status = TAPE_PROVED;
                tape->num_steps = 1ULL;
                uint32_t s_id = enode_sort(orig_hi[ql]);
                tape->steps[0].meta_packed = (uint64_t)STEP_REFL | ((uint64_t)s_id << 32);
                tape->steps[0].nodes_packed = (uint64_t)ql | ((uint64_t)qr << 32);
                tape->steps[0].from_orig_packed = (uint64_t)orig_lo[ql] | ((uint64_t)orig_hi[ql] << 32);
                tape->steps[0].to_orig_packed   = (uint64_t)orig_lo[qr] | ((uint64_t)orig_hi[qr] << 32);
            } else {
                // Emit complete topological union log so congruence steps have verified child reps!
                uint32_t steps = ulog_cnt_lds;
                if (steps > EG_MAX_STEPS) steps = EG_MAX_STEPS;
                #pragma clang loop unroll(disable)
                for (uint32_t s = 0u; s < steps; s++) {
                    uint32_t na = ulog_a[s];
                    uint32_t nb = ulog_b[s];
                    uint32_t s_id = enode_sort(orig_hi[na]);
                    uint32_t g_req = guard_bit_mask(enode_guard(orig_hi[na])) | guard_bit_mask(enode_guard(orig_hi[nb]));
                    tape->steps[s].meta_packed =
                        (uint64_t)(ulog_kind[s] & 0xFFFFu)
                        | ((uint64_t)(ulog_rule[s] & 0xFFFFu) << 16)
                        | ((uint64_t)(s_id & 0xFFu) << 32)
                        | ((uint64_t)(g_req & 0xFFFFFFu) << 40);
                    tape->steps[s].nodes_packed = (uint64_t)na | ((uint64_t)nb << 32);
                    tape->steps[s].from_orig_packed = (uint64_t)orig_lo[na] | ((uint64_t)orig_hi[na] << 32);
                    tape->steps[s].to_orig_packed   = (uint64_t)orig_lo[nb] | ((uint64_t)orig_hi[nb] << 32);
                }
                tape->status = (steps > 0u) ? TAPE_PROVED : TAPE_NOT_PROVED;
                tape->num_steps = (uint64_t)steps;
            }
        } else {
            tape->status = (reject_code_lds != 0u) ? (uint64_t)reject_code_lds : TAPE_NOT_PROVED;
            tape->num_steps = 0ULL;
        }
        // Zero unused steps for canonical BLAKE3 replay determinism
        uint32_t used_s = (uint32_t)tape->num_steps;
        #pragma clang loop unroll(disable)
        for (uint32_t s = used_s; s < EG_MAX_STEPS; s++) {
            tape->steps[s].meta_packed = 0ULL;
            tape->steps[s].nodes_packed = 0ULL;
            tape->steps[s].from_orig_packed = 0ULL;
            tape->steps[s].to_orig_packed = 0ULL;
        }
    }
}
