// Phase 3C `IW-CEGIS-EG` — 64-Witness LDS `IW-SemSig` Pure-Silicon GPU Kernel (Plan v3.4)
// Target: AMD Radeon RX 7900 XTX (gfx1100, Wave32).
// Pure-silicon integer kernel: ZERO FP types/ops, ZERO scratch spills, ZERO integer divisions,
// VGPR <= 96, LDS <= 32768 B (uses 2,048 B LDS for 64 structured inductive witnesses).
//
// Core Soundness Law:
//   - Term AST depth <= 4 (max RPN stack height <= 5, held strictly in 5 scalar registers -> 0 scratch!).
//   - Explicit per-witness `valid_mask` (uint64_t bitmask): bit `w` is 1 IFF witness `w` completed
//     within `fuel_limit` and structural bounds WITHOUT truncation.
//   - Truncated / fuel-overflowing witnesses clear their `valid_mask` bit and NEVER produce a false
//     semantic collision in `bb3_iw_semsig_eval` or `bb3_iw_semsig_pair_match`!
//
// Compile:
//   "%HIP_PATH%\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//       -std=c++17 -Wall -Wextra -Werror kernels/bb3_iw_semsig.hip \
//       -o E:\math-big-bang-v2\hsaco\bb3_iw_semsig.hsaco

#define DEV static inline __attribute__((device))
#define LDS __attribute__((shared))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef int int32_t;

// ---------------------------------------------------------------------------
// Canonical SplitMix64 Finalizer (Bit-Identical to gpu_runtime.py)
// ---------------------------------------------------------------------------

DEV uint64_t sm64_mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

// ---------------------------------------------------------------------------
// Frozen Binary ABI Layouts (32 B IwWitness64, 64 B IwTermProg/IwSemSigOut/IwPairMatchOut)
// ---------------------------------------------------------------------------

static constexpr uint32_t IW_NUM_WITNESSES   = 64u;
static constexpr uint32_t IW_MAX_DEPTH       = 4u;
static constexpr uint32_t IW_MAX_OPS         = 15u;
static constexpr uint32_t IW_MAX_LIST_LEN    = 16u;
static constexpr uint32_t IW_MAX_NAT_VAL     = 65535u;
static constexpr uint32_t IW_MAX_BINNAT_VAL  = 65535u;

// Inductive Family IDs
static constexpr uint32_t FAM_NAT    = 0u;
static constexpr uint32_t FAM_LISTB  = 1u;
static constexpr uint32_t FAM_BINNAT = 2u;
static constexpr uint32_t FAM_VECB   = 3u;

// RPN Term Opcodes (lo8 of ops[k]; hi8 = immediate)
static constexpr uint32_t IOP_VAR_X      = 0u;   // push x (arity 0)
static constexpr uint32_t IOP_VAR_Y      = 1u;   // push y (arity 0)
static constexpr uint32_t IOP_VAR_Z      = 2u;   // push z (arity 0)
static constexpr uint32_t IOP_CONST_ZERO = 3u;   // push 0 / nil / bz / vnil (arity 0)
static constexpr uint32_t IOP_CONST_IMM  = 4u;   // push small imm (0..255) (arity 0)
static constexpr uint32_t IOP_SUCC       = 5u;   // Nat.succ / BinNat.succ / ListB.cons(imm&1) (arity 1)
static constexpr uint32_t IOP_ADD_APP    = 6u;   // Nat.add / ListB.app / BinNat.add / VecB.app (arity 2)
static constexpr uint32_t IOP_MUL        = 7u;   // Nat.mul / BinNat.mul (arity 2)
static constexpr uint32_t IOP_DOUBLE     = 8u;   // Nat.double / BinNat.double / ListB.dup (arity 1)
static constexpr uint32_t IOP_REV        = 9u;   // ListB.rev / VecB.rev / BinNat.rev_bits (arity 1)
static constexpr uint32_t IOP_LEN        = 10u;  // ListB.len / VecB.len / BinNat.bitlen (arity 1)
static constexpr uint32_t IOP_CONS_B0    = 11u;  // ListB.cons(false) / BinNat.b0 / VecB.vcons(false) (arity 1)
static constexpr uint32_t IOP_CONS_B1    = 12u;  // ListB.cons(true)  / BinNat.b1 / VecB.vcons(true)  (arity 1)
static constexpr uint32_t IOP_TAIL       = 13u;  // ListB.tail / VecB.vtail / Nat.pred (arity 1)
static constexpr uint32_t IOP_HEAD       = 14u;  // ListB.head / VecB.vhead / Nat.lsb (arity 1)
static constexpr uint32_t IOP_TONAT      = 15u;  // BinNat.toNat / ListB.len / VecB.len / Nat.id (arity 1)

struct alignas(32) IwWitness64 {
    uint32_t x_val;
    uint32_t x_len;
    uint32_t y_val;
    uint32_t y_len;
    uint32_t z_val;
    uint32_t z_len;
    uint32_t aux0;
    uint32_t aux1;
};

struct alignas(64) IwTermProg {
    uint64_t term_id;
    uint32_t family_id;
    uint32_t num_ops;
    uint32_t max_depth;
    uint32_t fuel_limit;
    uint16_t ops[16];
    uint64_t reserved;
};

struct alignas(64) IwSemSigOut {
    uint64_t term_id;
    uint64_t valid_mask;
    uint64_t sig0;
    uint64_t sig1;
    uint64_t sig2;
    uint64_t sig3;
    uint32_t valid_count;
    uint32_t overflow_count;
    uint32_t family_id;
    uint32_t flags;
};

struct alignas(64) IwPairMatchOut {
    uint64_t pair_id;
    uint64_t valid_mask_lhs;
    uint64_t valid_mask_rhs;
    uint64_t common_valid_mask;
    uint64_t agree_mask;
    uint64_t disagree_mask;
    uint32_t overflow_lhs;
    uint32_t overflow_rhs;
    uint32_t min_valid_req;
    uint32_t flags;  // bit 0: sound_candidate, bit 1: truncated_hidden_diff_blocked, bit 2: valid_disagree
};

static_assert(sizeof(IwWitness64) == 32, "IwWitness64 must be 32 B");
static_assert(sizeof(IwTermProg) == 64, "IwTermProg must be 64 B");
static_assert(sizeof(IwSemSigOut) == 64, "IwSemSigOut must be 64 B");
static_assert(sizeof(IwPairMatchOut) == 64, "IwPairMatchOut must be 64 B");

// ---------------------------------------------------------------------------
// Zero-Scratch 5-Deep Shift-Register Stack (Packing len[20:16] | val[15:0])
// Top-of-stack is ALWAYS r0; zero indexing -> guaranteed 0 private_segment!
// ---------------------------------------------------------------------------

DEV uint32_t pack_vl(uint32_t val, uint32_t len) {
    return ((len & 0x1Fu) << 16) | (val & 0xFFFFu);
}

// Pure-integer bit-reversal of lower `len` bits (len <= 16)
DEV uint32_t rev_bits_u16(uint32_t bits, uint32_t len) {
    uint32_t out = 0u;
    #pragma clang loop unroll(disable)
    for (uint32_t i = 0u; i < len; ++i) {
        uint32_t b = (bits >> i) & 1u;
        out |= (b << (len - 1u - i));
    }
    return out;
}

DEV uint32_t bitlen_u32(uint32_t x) {
    return (x == 0u) ? 0u : (32u - (uint32_t)__builtin_clz(x));
}

// ---------------------------------------------------------------------------
// Core Pure-Integer Inductive Evaluator (Explicit Fuel Cap -> Zero False Collisions)
// ---------------------------------------------------------------------------

#define PUSH_VL(VAL, LEN)                                  \
    do {                                                   \
        if (sp >= 5u) return false;                        \
        r4 = r3; r3 = r2; r2 = r1; r1 = r0;                \
        r0 = pack_vl((VAL), (LEN));                        \
        sp += 1u;                                          \
    } while (0)

#define POP_VL(OUT_V, OUT_L)                               \
    do {                                                   \
        if (sp == 0u) return false;                        \
        (OUT_V) = r0 & 0xFFFFu;                            \
        (OUT_L) = (r0 >> 16) & 0x1Fu;                      \
        r0 = r1; r1 = r2; r2 = r3; r3 = r4; r4 = 0u;       \
        sp -= 1u;                                          \
    } while (0)

DEV bool eval_iw_term_one_witness(
    const IwTermProg* prog,
    const IwWitness64& wit,
    uint32_t& out_val,
    uint32_t& out_len
) {
    uint32_t fam = prog->family_id;
    uint32_t nops = prog->num_ops;
    uint32_t mdepth = prog->max_depth;
    uint32_t fuel = prog->fuel_limit;

    if (fam > FAM_VECB || nops == 0u || nops > IW_MAX_OPS || mdepth > IW_MAX_DEPTH) {
        return false;
    }

    uint32_t r0 = 0u, r1 = 0u, r2 = 0u, r3 = 0u, r4 = 0u;
    uint32_t sp = 0u;

    #pragma clang loop unroll(disable)
    for (uint32_t pc = 0u; pc < nops; ++pc) {
        uint32_t inst = (uint32_t)prog->ops[pc];
        uint32_t op = inst & 0xFFu;
        uint32_t imm = (inst >> 8) & 0xFFu;

        if (fuel == 0u) return false;
        fuel -= 1u;

        if (op == IOP_VAR_X) {
            PUSH_VL(wit.x_val, wit.x_len);
        } else if (op == IOP_VAR_Y) {
            PUSH_VL(wit.y_val, wit.y_len);
        } else if (op == IOP_VAR_Z) {
            PUSH_VL(wit.z_val, wit.z_len);
        } else if (op == IOP_CONST_ZERO) {
            PUSH_VL(0u, 0u);
        } else if (op == IOP_CONST_IMM) {
            uint32_t ln = (fam == FAM_LISTB || fam == FAM_VECB) ? (imm & 3u) : bitlen_u32(imm);
            uint32_t vl = (fam == FAM_LISTB || fam == FAM_VECB) ? ((imm >> 2) & ((1u << ln) - 1u)) : imm;
            PUSH_VL(vl, ln);
        } else if (op == IOP_SUCC) {
            uint32_t av = 0u, al = 0u;
            POP_VL(av, al);
            if (fam == FAM_NAT) {
                if (av >= IW_MAX_NAT_VAL) return false;
                PUSH_VL(av + 1u, 0u);
            } else if (fam == FAM_BINNAT) {
                uint32_t cost = 1u + bitlen_u32(av);
                if (fuel < cost || av >= IW_MAX_BINNAT_VAL) return false;
                fuel -= cost;
                uint32_t nv = av + 1u;
                PUSH_VL(nv, bitlen_u32(nv));
            } else {
                if (al >= IW_MAX_LIST_LEN) return false;
                uint32_t b = imm & 1u;
                uint32_t nv = ((av << 1) | b) & 0xFFFFu;
                PUSH_VL(nv, al + 1u);
            }
        } else if (op == IOP_ADD_APP) {
            uint32_t bv = 0u, bl = 0u, av = 0u, al = 0u;
            POP_VL(bv, bl);
            POP_VL(av, al);
            if (fam == FAM_NAT) {
                if (fuel < av) return false;
                fuel -= av;
                uint32_t res = av + bv;
                if (res > IW_MAX_NAT_VAL) return false;
                PUSH_VL(res, 0u);
            } else if (fam == FAM_BINNAT) {
                uint32_t cost = 1u + bitlen_u32(av) + bitlen_u32(bv);
                if (fuel < cost) return false;
                fuel -= cost;
                uint32_t res = av + bv;
                if (res > IW_MAX_BINNAT_VAL) return false;
                PUSH_VL(res, bitlen_u32(res));
            } else {
                if (fuel < al || (al + bl) > IW_MAX_LIST_LEN) return false;
                fuel -= al;
                uint32_t mask_a = (al == 16u) ? 0xFFFFu : ((1u << al) - 1u);
                uint32_t res = (av & mask_a) | ((bv << al) & 0xFFFFu);
                PUSH_VL(res, al + bl);
            }
        } else if (op == IOP_MUL) {
            uint32_t bv = 0u, bl = 0u, av = 0u, al = 0u;
            POP_VL(bv, bl);
            POP_VL(av, al);
            if (fam == FAM_NAT) {
                uint32_t cost = av * (bv + 1u);
                if (fuel < cost) return false;
                fuel -= cost;
                uint32_t res = av * bv;
                if (res > IW_MAX_NAT_VAL) return false;
                PUSH_VL(res, 0u);
            } else if (fam == FAM_BINNAT) {
                uint32_t cost = 1u + bitlen_u32(av) * (bitlen_u32(bv) + 1u);
                if (fuel < cost) return false;
                fuel -= cost;
                uint32_t res = av * bv;
                if (res > IW_MAX_BINNAT_VAL) return false;
                PUSH_VL(res, bitlen_u32(res));
            } else {
                return false;
            }
        } else if (op == IOP_DOUBLE) {
            uint32_t av = 0u, al = 0u;
            POP_VL(av, al);
            if (fam == FAM_NAT) {
                if (fuel < av) return false;
                fuel -= av;
                uint32_t res = av << 1;
                if (res > IW_MAX_NAT_VAL) return false;
                PUSH_VL(res, 0u);
            } else if (fam == FAM_BINNAT) {
                uint32_t res = av << 1;
                if (res > IW_MAX_BINNAT_VAL) return false;
                PUSH_VL(res, bitlen_u32(res));
            } else {
                if (fuel < al || (al + al) > IW_MAX_LIST_LEN) return false;
                fuel -= al;
                uint32_t mask_a = (al == 16u) ? 0xFFFFu : ((1u << al) - 1u);
                uint32_t clean = av & mask_a;
                uint32_t res = clean | ((clean << al) & 0xFFFFu);
                PUSH_VL(res, al + al);
            }
        } else if (op == IOP_REV) {
            uint32_t av = 0u, al = 0u;
            POP_VL(av, al);
            if (fam == FAM_LISTB || fam == FAM_VECB) {
                uint32_t cost = (al * (al + 1u)) >> 1;
                if (fuel < cost) return false;
                fuel -= cost;
                uint32_t res = rev_bits_u16(av, al);
                PUSH_VL(res, al);
            } else {
                return false;
            }
        } else if (op == IOP_LEN) {
            uint32_t av = 0u, al = 0u;
            POP_VL(av, al);
            if (fam == FAM_LISTB || fam == FAM_VECB) {
                if (fuel < al) return false;
                fuel -= al;
                PUSH_VL(al, 0u);
            } else if (fam == FAM_BINNAT) {
                uint32_t bl = bitlen_u32(av);
                if (fuel < bl) return false;
                fuel -= bl;
                PUSH_VL(bl, 0u);
            } else {
                PUSH_VL(av, 0u);
            }
        } else if (op == IOP_CONS_B0 || op == IOP_CONS_B1) {
            uint32_t av = 0u, al = 0u;
            POP_VL(av, al);
            uint32_t bit = (op == IOP_CONS_B1) ? 1u : 0u;
            if (fam == FAM_LISTB || fam == FAM_VECB) {
                if (al >= IW_MAX_LIST_LEN) return false;
                uint32_t nv = ((av << 1) | bit) & 0xFFFFu;
                PUSH_VL(nv, al + 1u);
            } else if (fam == FAM_BINNAT) {
                uint32_t nv = (av << 1) | bit;
                if (nv > IW_MAX_BINNAT_VAL) return false;
                PUSH_VL(nv, bitlen_u32(nv));
            } else {
                return false;
            }
        } else if (op == IOP_TAIL) {
            uint32_t av = 0u, al = 0u;
            POP_VL(av, al);
            if (fam == FAM_LISTB || fam == FAM_VECB) {
                if (al == 0u) {
                    PUSH_VL(0u, 0u);
                } else {
                    PUSH_VL(av >> 1, al - 1u);
                }
            } else if (fam == FAM_NAT) {
                uint32_t nv = (av == 0u) ? 0u : (av - 1u);
                PUSH_VL(nv, 0u);
            } else {
                uint32_t nv = av >> 1;
                PUSH_VL(nv, bitlen_u32(nv));
            }
        } else if (op == IOP_HEAD) {
            uint32_t av = 0u, al = 0u;
            POP_VL(av, al);
            if (fam == FAM_LISTB || fam == FAM_VECB) {
                uint32_t b = (al == 0u) ? 0u : (av & 1u);
                PUSH_VL(b, 0u);
            } else {
                PUSH_VL(av & 1u, 0u);
            }
        } else if (op == IOP_TONAT) {
            uint32_t av = 0u, al = 0u;
            POP_VL(av, al);
            if (fam == FAM_BINNAT) {
                uint32_t cost = 1u + bitlen_u32(av);
                if (fuel < cost) return false;
                fuel -= cost;
                PUSH_VL(av, 0u);
            } else if (fam == FAM_LISTB || fam == FAM_VECB) {
                if (fuel < al) return false;
                fuel -= al;
                PUSH_VL(al, 0u);
            } else {
                PUSH_VL(av, 0u);
            }
        } else {
            return false;
        }
    }

    if (sp != 1u) return false;
    out_val = r0 & 0xFFFFu;
    out_len = (r0 >> 16) & 0x1Fu;
    return true;
}

#undef PUSH_VL
#undef POP_VL

// ---------------------------------------------------------------------------
// Kernel 1: `bb3_iw_semsig_eval` (64-Witness LDS SemSig with Explicit valid_mask)
// ---------------------------------------------------------------------------

KERNEL void bb3_iw_semsig_eval(
    const IwWitness64* g_witnesses,
    const IwTermProg* progs,
    uint32_t count,
    IwSemSigOut* out_sigs
) {
    LDS IwWitness64 s_wit[IW_NUM_WITNESSES];

    uint32_t ltid = __builtin_amdgcn_workitem_id_x();
    if (ltid < IW_NUM_WITNESSES) {
        s_wit[ltid] = g_witnesses[ltid];
    }
    __builtin_amdgcn_fence(__ATOMIC_RELEASE, "workgroup");
    __builtin_amdgcn_s_barrier();
    __builtin_amdgcn_fence(__ATOMIC_ACQUIRE, "workgroup");

    uint32_t tid = __builtin_amdgcn_workgroup_id_x() * 256u + ltid;
    if (tid >= count) return;

    const IwTermProg* prog = progs + tid;
    uint64_t valid_mask = 0ULL;
    uint32_t valid_cnt = 0u;
    uint32_t ovf_cnt = 0u;

    uint64_t h0 = 0x243F6A8885A308D3ULL ^ ((uint64_t)prog->family_id * 0x9E3779B97F4A7C15ULL);
    uint64_t h1 = 0x13198A2E03707344ULL;
    uint64_t h2 = 0xA4093822299F31D0ULL;
    uint64_t h3 = 0x082EFA98EC4E6C89ULL;

    #pragma clang loop unroll(disable)
    for (uint32_t w = 0u; w < IW_NUM_WITNESSES; ++w) {
        uint32_t rv = 0u, rl = 0u;
        bool ok = eval_iw_term_one_witness(prog, s_wit[w], rv, rl);
        if (ok) {
            valid_mask |= (1ULL << w);
            valid_cnt += 1u;
            uint64_t lane = ((uint64_t)w << 48) | ((uint64_t)rl << 32) | (uint64_t)rv;
            uint64_t m = sm64_mix(lane ^ 0x517CC1B727220A95ULL);
            uint32_t bucket = w & 3u;
            if (bucket == 0u)      h0 = sm64_mix(h0 ^ m);
            else if (bucket == 1u) h1 = sm64_mix(h1 ^ m);
            else if (bucket == 2u) h2 = sm64_mix(h2 ^ m);
            else                   h3 = sm64_mix(h3 ^ m);
        } else {
            ovf_cnt += 1u;
            // Explicitly mix overflow position with distinct domain salt so truncated signatures
            // NEVER collide with valid signatures of the same surviving subset!
            uint64_t om = sm64_mix(((uint64_t)w << 32) | 0xDEADBEEF00000001ULL);
            h3 = sm64_mix(h3 ^ om);
        }
    }

    // Bind exact `valid_mask` into all 4 digest lanes
    h0 = sm64_mix(h0 ^ valid_mask);
    h1 = sm64_mix(h1 ^ (valid_mask * 0x9E3779B97F4A7C15ULL));
    h2 = sm64_mix(h2 ^ ((uint64_t)ovf_cnt << 32) ^ (uint64_t)valid_cnt);
    h3 = sm64_mix(h3 ^ h0 ^ h1);

    IwSemSigOut rec;
    rec.term_id = prog->term_id;
    rec.valid_mask = valid_mask;
    rec.sig0 = h0;
    rec.sig1 = h1;
    rec.sig2 = h2;
    rec.sig3 = h3;
    rec.valid_count = valid_cnt;
    rec.overflow_count = ovf_cnt;
    rec.family_id = prog->family_id;
    rec.flags = ((ovf_cnt > 0u) ? 1u : 0u) | ((valid_cnt == IW_NUM_WITNESSES) ? 2u : 0u);
    out_sigs[tid] = rec;
}

// ---------------------------------------------------------------------------
// Kernel 2: `bb3_iw_semsig_pair_match` (Sound Fuel-Masked Candidate Pair Matcher)
// ---------------------------------------------------------------------------

KERNEL void bb3_iw_semsig_pair_match(
    const IwWitness64* g_witnesses,
    const IwTermProg* lhs_progs,
    const IwTermProg* rhs_progs,
    uint32_t count,
    uint32_t min_valid_req,
    IwPairMatchOut* out_matches
) {
    LDS IwWitness64 s_wit[IW_NUM_WITNESSES];

    uint32_t ltid = __builtin_amdgcn_workitem_id_x();
    if (ltid < IW_NUM_WITNESSES) {
        s_wit[ltid] = g_witnesses[ltid];
    }
    __builtin_amdgcn_fence(__ATOMIC_RELEASE, "workgroup");
    __builtin_amdgcn_s_barrier();
    __builtin_amdgcn_fence(__ATOMIC_ACQUIRE, "workgroup");

    uint32_t tid = __builtin_amdgcn_workgroup_id_x() * 256u + ltid;
    if (tid >= count) return;

    const IwTermProg* lp = lhs_progs + tid;
    const IwTermProg* rp = rhs_progs + tid;

    uint64_t vm_l = 0ULL;
    uint64_t vm_r = 0ULL;
    uint64_t agree = 0ULL;
    uint64_t disagree = 0ULL;
    uint32_t ovf_l = 0u;
    uint32_t ovf_r = 0u;

    #pragma clang loop unroll(disable)
    for (uint32_t w = 0u; w < IW_NUM_WITNESSES; ++w) {
        uint32_t lv = 0u, ll = 0u;
        uint32_t rv = 0u, rl = 0u;
        bool ok_l = eval_iw_term_one_witness(lp, s_wit[w], lv, ll);
        bool ok_r = eval_iw_term_one_witness(rp, s_wit[w], rv, rl);
        uint64_t bit = 1ULL << w;
        if (ok_l) {
            vm_l |= bit;
        } else {
            ovf_l += 1u;
        }
        if (ok_r) {
            vm_r |= bit;
        } else {
            ovf_r += 1u;
        }
        if (ok_l && ok_r) {
            if (lv == rv && ll == rl) {
                agree |= bit;
            } else {
                disagree |= bit;
            }
        }
    }

    uint64_t common = vm_l & vm_r;
    uint32_t common_cnt = (uint32_t)__builtin_popcountll(common);
    uint32_t req = (min_valid_req == 0u) ? 1u : min_valid_req;

    uint32_t sound_cand = ((disagree == 0ULL) && (common_cnt >= req)) ? 1u : 0u;
    uint32_t trunc_blocked = ((disagree == 0ULL) && (common_cnt < req)) ? 1u : 0u;
    uint32_t has_disagree = (disagree != 0ULL) ? 1u : 0u;

    IwPairMatchOut m;
    m.pair_id = lp->term_id;
    m.valid_mask_lhs = vm_l;
    m.valid_mask_rhs = vm_r;
    m.common_valid_mask = common;
    m.agree_mask = agree;
    m.disagree_mask = disagree;
    m.overflow_lhs = ovf_l;
    m.overflow_rhs = ovf_r;
    m.min_valid_req = req;
    m.flags = sound_cand | (trunc_blocked << 1) | (has_disagree << 2);
    out_matches[tid] = m;
}
