// SILICON-GENESIS Phase 2B — Wave32 BFS PCbO (<=36 VGPR, 0 LDS, 0 scratch), Frozen q10 & 3-Archive Pareto
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO FP, ZERO LDS, ZERO scratch spills, ZERO integer divisions.
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//       -std=c++17 -Wall -Wextra -Werror kernels/bb3_lattice_bridge.hip \
//       -o E:\math-big-bang-v2\hsaco\bb3_lattice_bridge.hsaco

#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;

static constexpr uint16_t FL_GPSYNC_T2  = 1u << 1;
static constexpr uint16_t FL_MODEL_GE2  = 1u << 2;
static constexpr uint16_t FL_REVERSIBLE = 1u << 3;
static constexpr uint16_t FL_CONFLUENT  = 1u << 4;
static constexpr uint16_t FL_GATE_T_DYN = 1u << 6;

static constexpr uint32_t ARCH_IN_S       = 1u << 0;
static constexpr uint32_t ARCH_IN_T       = 1u << 1;
static constexpr uint32_t ARCH_IN_P       = 1u << 2;
static constexpr uint32_t ARCH_GATE_T     = 1u << 3;
static constexpr uint32_t ARCH_NULL_REJ   = 1u << 4;

struct alignas(32) PcboConcept {
    uint64_t extent;
    uint64_t intent;
    uint32_t min_attr;
    uint32_t depth;
    uint32_t extent_pop;
    uint32_t intent_pop;
};

struct alignas(64) GenesisCandidate {
    uint64_t canon_key;
    uint32_t work_id;
    uint32_t local_idx;
    uint8_t  family_id;
    uint8_t  stratum;
    uint16_t flags;
    uint32_t def_mask;
    uint32_t param_shape;
    uint32_t dyn_desc;
    uint32_t sat_popcount;
    uint32_t raw_complexity_q10;
    uint32_t eff_depth_q10;
    uint32_t gpsync_lag_qmin;
    uint64_t semsig[16];
    uint64_t anchor_lsh64;
    uint64_t neg_inv_lsh0;
    uint64_t payload[8];
};

struct alignas(64) ArchiveScoreRec {
    uint64_t canon_key;
    uint32_t work_id;
    uint32_t local_idx;
    uint32_t info_bits_q10;
    uint32_t mdl_score_q10;
    uint32_t bridge_flow_q10;
    uint32_t eff_depth_q10;
    uint32_t archive_s_bin;
    uint32_t archive_mask;
    uint32_t pareto_rank;
    uint32_t dyn_desc;
    uint64_t neg_inv_lsh_fold;
    uint64_t score_hash64;
};

static_assert(sizeof(PcboConcept) == 32, "PcboConcept must be 32 B");
static_assert(sizeof(GenesisCandidate) == 256, "GenesisCandidate must be 256 B");
static_assert(sizeof(ArchiveScoreRec) == 64, "ArchiveScoreRec must be 64 B");

DEV uint64_t sm64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

// Frozen pure-integer ilog2_q10 (Q10 = 1024; 0 -> 0) using frozen 65-entry LOG2_LUT_Q10
DEV uint32_t ilog2_q10(uint64_t x, const uint16_t* lut65) {
    if (x == 0ULL) return 0u;
    uint32_t lz = (uint32_t)__builtin_clzll(x);
    uint32_t int_part = (63u - lz) << 10;
    uint64_t norm = x << lz;
    uint32_t idx = (uint32_t)((norm >> 57) & 63ULL);
    uint32_t sub = (uint32_t)((norm >> 49) & 255ULL);
    uint32_t lo = (uint32_t)lut65[idx];
    uint32_t hi = (uint32_t)lut65[idx + 1u];
    uint32_t frac = lo + (((hi - lo) * sub) >> 8);
    return int_part + frac;
}

// ---------------------------------------------------------------------------
// Kernel 1: bb3_pcbo_bfs_step — Wave32 BFS PCbO (<= 36 VGPRs, 0 LDS, 0 scratch!)
// ---------------------------------------------------------------------------

KERNEL void bb3_pcbo_bfs_step(
    const uint64_t* attr_extents,
    uint32_t num_attrs,
    const PcboConcept* cur_frontier,
    uint32_t frontier_count,
    uint32_t out_cap,
    PcboConcept* next_frontier,
    uint32_t* out_counters
) {
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    uint32_t c = gid >> 6;
    uint32_t j = gid & 63u;
    if (c >= frontier_count || j >= num_attrs) return;

    uint32_t min_attr = cur_frontier[c].min_attr;
    if (j < min_attr) return;

    uint64_t intent = cur_frontier[c].intent;
    if (((intent >> j) & 1ULL) != 0ULL) return;

    uint64_t new_ext = cur_frontier[c].extent & attr_extents[j];
    if (new_ext == 0ULL) return;

    // Close-by-One intent closure over attributes 0..num_attrs-1
    uint64_t new_int = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t k = 0u; k < num_attrs; k++) {
        if ((new_ext & attr_extents[k]) == new_ext) {
            new_int |= (1ULL << k);
        }
    }

    // Ganter lectic canonicality test: no newly added attribute strictly below j
    uint64_t pref = (j == 0u) ? 0ULL : ((1ULL << j) - 1ULL);
    if (((new_int & (~intent)) & pref) != 0ULL) return;

    uint32_t slot = __atomic_fetch_add(&out_counters[0], 1u, __ATOMIC_RELAXED);
    if (slot >= out_cap) {
        __atomic_fetch_add(&out_counters[1], 1u, __ATOMIC_RELAXED);
        return;
    }

    next_frontier[slot].extent     = new_ext;
    next_frontier[slot].intent     = new_int;
    next_frontier[slot].min_attr   = j + 1u;
    next_frontier[slot].depth      = cur_frontier[c].depth + 1u;
    next_frontier[slot].extent_pop = (uint32_t)__builtin_popcountll(new_ext);
    next_frontier[slot].intent_pop = (uint32_t)__builtin_popcountll(new_int);
}

// ---------------------------------------------------------------------------
// Kernel 2: bb3_archive_score — Frozen q10, Bi-Interp Bridge_Flow, NegInv_LSH[16], Gate_T
// ---------------------------------------------------------------------------

KERNEL void bb3_archive_score(
    const GenesisCandidate* cands,
    uint32_t count,
    const uint16_t* log2_lut_q10,
    const uint32_t* log2_fact_q10,
    ArchiveScoreRec* out_scores
) {
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (gid >= count) return;

    const GenesisCandidate* me = &cands[gid];
    uint32_t sat_pop = me->sat_popcount;
    if (sat_pop > 1024u) sat_pop = 1024u;

    // Exact frozen log2_binom_q10(1024, sat_pop)
    uint32_t info_bits_q10 = log2_fact_q10[1024u] - log2_fact_q10[sat_pop] - log2_fact_q10[1024u - sat_pop];

    // Pairwise-XOR NegInv_LSH[0..15] folded into exact 64-bit invariant summary
    uint64_t neg_fold = 0ULL;
    #pragma clang loop unroll(disable)
    for (uint32_t b = 0u; b < 16u; b++) {
        uint64_t wb  = me->semsig[b];
        uint64_t wn  = me->semsig[(b + 1u) & 15u];
        uint64_t lsh = sm64_mix((wb ^ wn) ^ (0x9E3779B97F4A7C15ULL * (uint64_t)(b + 1u)));
        neg_fold ^= lsh;
    }

    // Bi-interpretation-quotiented Bridge_Flow over sorted peer prefix (max 128 peers)
    // Strictly skips clones with identical anchor_lsh64 so clone copies cannot inflate flow!
    uint32_t peer_lim = (count < 128u) ? count : 128u;
    uint64_t my_lsh = me->anchor_lsh64;
    uint8_t my_fam = me->family_id;
    uint32_t raw_flow = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t p = 0u; p < peer_lim; p++) {
        if (p == gid) continue;
        if (cands[p].anchor_lsh64 == my_lsh) continue; // bi-interp quotient
        if ((cands[p].flags & FL_GATE_T_DYN) == 0u) continue;
        uint32_t shared_bits = 0u;
        #pragma clang loop unroll(disable)
        for (uint32_t b = 0u; b < 8u; b++) {
            shared_bits += (uint32_t)__builtin_popcountll(me->semsig[b] & cands[p].semsig[b]);
        }
        if (shared_bits >= 128u) {
            raw_flow += (cands[p].family_id != my_fam) ? 4u : 1u;
        }
    }
    uint32_t bridge_flow_q10 = (raw_flow == 0u) ? 0u : (ilog2_q10((uint64_t)raw_flow + 1ULL, log2_lut_q10) << 1);

    // Pure-integer MDL & Gate_T evaluation (algebraic & dynamical)
    uint16_t fl = me->flags;
    uint32_t inv_lo = (uint32_t)(me->payload[7] & 0xFFFFFFFFULL);
    uint32_t law_cnt = (uint32_t)__builtin_popcount(inv_lo);
    uint32_t dyn_d = me->dyn_desc;
    uint32_t quot_id = (dyn_d >> 16) & 0xFFu;
    uint32_t gate_t_pass = (((fl & FL_GATE_T_DYN) != 0u) && ((fl & FL_MODEL_GE2) != 0u)
                            && (sat_pop >= 64u) && (quot_id > 0u)) ? 1u : 0u;

    uint32_t gain = (law_cnt * 768u)
                  + (quot_id * 384u)
                  + ((fl & FL_REVERSIBLE) ? 1024u : 0u)
                  + ((fl & FL_CONFLUENT) ? 1280u : 0u)
                  + ((fl & FL_GPSYNC_T2) ? 1024u : 0u)
                  + (ilog2_q10((uint64_t)info_bits_q10 + 1ULL, log2_lut_q10) >> 1)
                  + (bridge_flow_q10 >> 2);
    uint32_t cost = (me->eff_depth_q10 >> 1) + (me->raw_complexity_q10 >> 2);
    uint32_t mdl_q10 = (gate_t_pass && gain > cost) ? (gain - cost) : 0u;

    uint32_t amask = 0u;
    if (fl & FL_MODEL_GE2) amask |= ARCH_IN_S;
    if (gate_t_pass) amask |= ARCH_GATE_T;
    else amask |= ARCH_NULL_REJ;

    uint32_t s_bin = ((uint32_t)my_fam << 24) | (dyn_d & 0x00FFFFFFu);

    ArchiveScoreRec* dst = &out_scores[gid];
    dst->canon_key = me->canon_key;
    dst->work_id = me->work_id;
    dst->local_idx = me->local_idx;
    dst->info_bits_q10 = info_bits_q10;
    dst->mdl_score_q10 = mdl_q10;
    dst->bridge_flow_q10 = bridge_flow_q10;
    dst->eff_depth_q10 = me->eff_depth_q10;
    dst->archive_s_bin = s_bin;
    dst->archive_mask = amask;
    dst->pareto_rank = 0u;
    dst->dyn_desc = dyn_d;
    dst->neg_inv_lsh_fold = neg_fold;
    dst->score_hash64 = 0ULL;
}

// ---------------------------------------------------------------------------
// Kernel 3: bb3_pareto_d2_filter — d <= 2 epsilon-Pareto Filter for Archives T & P
// ---------------------------------------------------------------------------

KERNEL void bb3_pareto_d2_filter(
    const GenesisCandidate* cands,
    const ArchiveScoreRec* in_scores,
    ArchiveScoreRec* out_scores,
    uint32_t count,
    uint32_t epsilon_q10
) {
    uint32_t gid = __builtin_amdgcn_workgroup_id_x() * 256u + __builtin_amdgcn_workitem_id_x();
    if (gid >= count) return;

    ArchiveScoreRec me = in_scores[gid];
    uint32_t my_comp = cands[gid].raw_complexity_q10;
    uint8_t my_fam = cands[gid].family_id;
    uint8_t my_strat = cands[gid].stratum;
    uint32_t dom_t = 0u;
    uint32_t dom_p = 0u;

    if ((me.archive_mask & ARCH_GATE_T) != 0u) {
        #pragma clang loop unroll(disable)
        for (uint32_t j = 0u; j < count; j++) {
            if (j == gid) continue;
            uint32_t jmask = in_scores[j].archive_mask;
            if ((jmask & ARCH_GATE_T) == 0u) continue;
            // Archive T d<=2 epsilon-dominance within family+stratum structural scale:
            // maximize mdl_score_q10, minimize eff_depth_q10
            if (cands[j].family_id == my_fam && cands[j].stratum == my_strat) {
                uint32_t j_mdl = in_scores[j].mdl_score_q10;
                uint32_t j_dep = in_scores[j].eff_depth_q10;
                if ((j_mdl >= me.mdl_score_q10 + epsilon_q10 && j_dep <= me.eff_depth_q10) ||
                    (j_mdl >= me.mdl_score_q10 && j_dep + epsilon_q10 <= me.eff_depth_q10)) {
                    dom_t++;
                }
            }
            // Archive P d<=2 epsilon-dominance within family: maximize bridge_flow_q10, minimize raw_complexity_q10
            if (cands[j].family_id == my_fam) {
                uint32_t j_bf = in_scores[j].bridge_flow_q10;
                uint32_t j_cp = cands[j].raw_complexity_q10;
                if ((j_bf >= me.bridge_flow_q10 + epsilon_q10 && j_cp <= my_comp) ||
                    (j_bf >= me.bridge_flow_q10 && j_cp + epsilon_q10 <= my_comp)) {
                    dom_p++;
                }
            }
        }
        if (dom_t == 0u) me.archive_mask |= ARCH_IN_T;
        if (dom_p == 0u && me.bridge_flow_q10 > 0u) me.archive_mask |= ARCH_IN_P;
    } else {
        dom_t = 0xFFFFFFFFu;
    }

    me.pareto_rank = dom_t;
    uint64_t h = sm64_mix(me.canon_key ^ ((uint64_t)me.work_id << 32) ^ (uint64_t)me.local_idx);
    h = sm64_mix(h ^ ((uint64_t)me.info_bits_q10 | ((uint64_t)me.mdl_score_q10 << 32)));
    h = sm64_mix(h ^ ((uint64_t)me.bridge_flow_q10 | ((uint64_t)me.eff_depth_q10 << 32)));
    h = sm64_mix(h ^ ((uint64_t)me.archive_s_bin | ((uint64_t)me.archive_mask << 32)));
    h = sm64_mix(h ^ ((uint64_t)me.pareto_rank | ((uint64_t)me.dyn_desc << 32)));
    me.score_hash64 = sm64_mix(h ^ me.neg_inv_lsh_fold);

    out_scores[gid] = me;
}
