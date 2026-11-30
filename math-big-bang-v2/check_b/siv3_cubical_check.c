/* Clean-room SLIR v3.3 + 2LTT-SILICON-A/B (Module A + CAP_CUBICAL_I) standalone C99 checker. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#endif

enum { MAX_ZONE_A_LEN = 33554432u, MIN_ZONE_A_LEN = 4096u, MAX_SLAB_NODES = 16777216u };
enum { MAX_ITEM_COUNT = 1048576u, MAX_TLV_COUNT = 64u, MAX_IMPORT_SIGS = 65536u };
enum { MAX_UNIV_ARITY = 64u, MAX_SLICE_WORDS = 2097152u, LEVEL_MAX = 65534u, MAX_DB_IDX = 65536u };
enum { MAX_NBE_STEPS = 16777216u, MAX_ARENA_SLOTS = 4194304u, MAX_STACK_DEPTH = 4096u };
enum { MAX_LIVE_SLICE_WORDS = 8388608u, STAGE_F = 0u, STAGE_S = 1u };
enum { MAX_ICTX_LEN = 32u, MAX_DNF_CLAUSES = 64u, MAX_SYS_BRANCHES = 64u };
#define CAP_CUBICAL_I 1ULL
#define AX_LEM 1ULL
#define MAX_SLAB_VM_STEPS 1073741824ULL
#define W64_MAX 0xFFFFFFFFFFFFFFFFULL

enum { PH_NONE = 0, PH_IO, PH_HDR, PH_TLV, PH_IMPORT, PH_DAG, PH_INFER, PH_CONV, PH_BUDGET };
/* Module A opcodes (0x01..0x70) */
enum { OP_VAR = 1, OP_CONST, OP_SORT, OP_PI, OP_LAM, OP_APP, OP_SIGMA, OP_PAIR, OP_FST, OP_SND };
enum { OP_LIFT = 11, OP_LIFT_INTRO, OP_LIFT_LOWER, OP_EMPTY = 17, OP_EMPTY_REC, OP_UNIT, OP_TT };
enum { OP_BOOL = 21, OP_FALSE, OP_TRUE, OP_BOOL_REC, OP_NAT, OP_ZERO, OP_SUCC, OP_NAT_REC };
enum { OP_IW = 32, OP_SUP, OP_IW_REC, OP_IDF = 40, OP_REFL_F, OP_J_F, OP_EQS, OP_REFL_S };
enum { OP_J_S = 45, OP_K_S, OP_WORD64 = 48, OP_W64_LIT, OP_WORD_SLICE, OP_WORD_SLICE_LIT };
enum { OP_VM_STATE = 52, OP_MK_VM_STATE, OP_VM_PC, OP_VM_STATUS, OP_VM_REG, OP_VM_MEM };
enum { OP_W64_ADD_LO = 58, OP_W64_ADD_COUT, OP_W64_SUB_LO, OP_W64_SUB_BOUT, OP_W64_MUL_LO };
enum { OP_W64_MUL_HI = 63, OP_W64_CLMUL_LO, OP_W64_CLMUL_HI, OP_W64_CLZ, OP_W64_SHL, OP_W64_SHR };
enum { OP_W64_AND = 69, OP_W64_OR, OP_W64_XOR, OP_W64_CMOV, OP_W64_EQ, OP_W64_LT, OP_W64_BIT };
enum { OP_W64_BIN_REC = 76, OP_SLICE_LEN, OP_SLICE_GET, OP_SLICE_SET, OP_SLICE_ZERO };
enum { OP_SILVM_STEP = 81, OP_SILVM_EXEC, OP_AX_BIN_F, OP_AX_BIN_S, OP_AX_EXEC_STEP };
enum { OP_AX_VM_ETA = 86, OP_AX_W64_EXT, OP_AX_SL_LEN_SET, OP_AX_SL_GET_EQ, OP_AX_SL_GET_NE };
enum { OP_AX_SL_GET_OOB = 91, OP_AX_SL_SET_OOB, OP_AX_SL_LEN_ZERO, OP_AX_SL_GET_ZERO };
enum { OP_AX_AND_BIT = 95, OP_AX_OR_BIT, OP_AX_XOR_BIT, OP_AX_SHL_BIT, OP_AX_SHR_BIT };
enum { OP_AX_CMOV = 100, OP_AX_EQ_REFL, OP_AX_EQ_SOUND, OP_AX_LT, OP_AX_CLZ, OP_AX_ADD_LO };
enum { OP_AX_ADD_COUT = 106, OP_AX_SUB_LO, OP_AX_SUB_BOUT, OP_AX_MUL_LO, OP_AX_MUL_HI };
enum { OP_AX_CLMUL_LO = 111, OP_AX_CLMUL_HI };
/* Module B opcodes (0x80..0xAD) */
enum { OP_I0 = 0x80, OP_I1, OP_IVAR, OP_IMIN, OP_IMAX, OP_IREV };
enum { OP_F0 = 0x86, OP_F1, OP_FEQ0, OP_FEQ1, OP_FAND, OP_FOR, OP_SYS };
enum { OP_PATH = 0x8D, OP_PLAM, OP_PAPP, OP_TRANSP, OP_HCOMP };
enum { OP_GLUE = 0x92, OP_GLUE_INTRO, OP_UNGLUE, OP_IDF_BOX, OP_IDF_UNBOX };
enum { OP_PUSHOUT = 0x98, OP_PO_INL, OP_PO_INR, OP_PO_PUSH, OP_PO_REC };
enum { OP_SETQUOT = 0xA0, OP_QMK, OP_QEQ, OP_QTRUNC, OP_SETQUOT_REC };
enum { OP_PROPTRUNC = 0xA5, OP_TMK, OP_TSQUASH, OP_PROPTRUNC_REC };
enum { OP_IM = 0xA9, OP_IM_HEAD, OP_IM_TAIL, OP_IM_COREC, OP_IM_BISIM };

static const uint8_t OP_ARITY_A[113] = {
    255, 0,   0, 0, 2, 2, 2,   2,   3,   1, 1, 1, 2,   1,   255, 255, 255, 0, 2, 0, 0, 0, 0,
    0,   4,   0, 0, 1, 4, 255, 255, 255, 8, 4, 3, 255, 255, 255, 255, 255, 3, 2, 6, 3, 2, 6,
    5,   255, 0, 0, 0, 0, 0,   19,  1,   1, 1, 1, 3,   3,   3,   3,   2,   2, 2, 2, 1, 2, 2,
    2,   2,   2, 3, 2, 2, 2,   4,   1,   2, 3, 1, 3,   4,   5,   5,   5,   1, 3, 3, 4, 5, 3,
    4,   1,   2, 3, 3, 3, 3,   3,   3,   1, 3, 2, 1,   3,   3,   3,   3,   2, 2, 2, 2};
/* 254 = variable arity (OP_SYS: 1 + 2 * branch_cnt), 255 = unassigned */
static const uint8_t OP_ARITY_B[46] = {
    0,   0,   0,   2, 2, 1, 0, 0, 1, 1, 2, 2, 254, /* 0x80..0x8C */
    3,   2,   2,   3, 4, 4, 6, 1, 5, 1,            /* 0x8D..0x96 */
    255, 5,   2,   2, 3, 5,                        /* 0x97..0x9C */
    255, 255, 255,                                 /* 0x9D..0x9F */
    2,   2,   5,   7, 5,                           /* 0xA0..0xA4 */
    1,   2,   4,   4,                              /* 0xA5..0xA8 */
    5,   1,   1,   5, 7                            /* 0xA9..0xAD */
};
static const uint8_t PRIM_OP[12] = {0,       OP_EMPTY,  OP_UNIT,       OP_TT,
                                    OP_BOOL, OP_FALSE,  OP_TRUE,       OP_NAT,
                                    OP_ZERO, OP_WORD64, OP_WORD_SLICE, OP_VM_STATE};
static uint8_t op_arity(uint8_t op) {
    if (op <= 112u)
        return OP_ARITY_A[op];
    if (op >= 0x80u && op <= 0xADu)
        return OP_ARITY_B[op - 0x80u];
    return 255u;
}
static bool is_ivar_bind_slot(uint8_t op, uint16_t c) {
    return (op == OP_PATH && c == 0u) || (op == OP_PLAM && (c == 0u || c == 1u)) ||
           (op == OP_TRANSP && c == 0u) || (op == OP_HCOMP && c == 2u);
}
static uint8_t inline_prim_op(uint32_t v) { return (v >= 1u && v <= 11u) ? PRIM_OP[v] : 0u; }
static void safe_memcpy(void *d, const void *s, size_t n) {
    if (n)
        memcpy(d, s, n);
}
static void safe_memset(void *d, int v, size_t n) {
    if (n)
        memset(d, v, n);
}
static uint16_t rd_u16(const uint8_t *p) {
    return (uint16_t)((uint32_t)p[0] | ((uint32_t)p[1] << 8));
}
static uint32_t rd_u32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static uint64_t rd_u64(const uint8_t *p) {
    return (uint64_t)rd_u32(p) | ((uint64_t)rd_u32(p + 4) << 32);
}
static void wr_u16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
}
static void wr_u32(uint8_t *p, uint32_t v) {
    for (uint32_t i = 0u; i < 4u; i++)
        p[i] = (uint8_t)((v >> (i * 8u)) & 0xFFu);
}
static void wr_u64(uint8_t *p, uint64_t v) {
    wr_u32(p, (uint32_t)(v & 0xFFFFFFFFULL));
    wr_u32(p + 4, (uint32_t)(v >> 32));
}

/* Official BLAKE3-256 */
static const uint32_t B3_IV[8] = {0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
                                  0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u};
static const uint8_t B3_PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
static const uint8_t B3_G[8][4] = {{0, 4, 8, 12},  {1, 5, 9, 13},  {2, 6, 10, 14}, {3, 7, 11, 15},
                                   {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13},  {3, 4, 9, 14}};
static uint32_t b3_r(uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); }

static void b3_comp(const uint32_t cv[8], const uint8_t blk[64], uint8_t bl, uint64_t ctr,
                    uint8_t fl, uint32_t out[16]) {
    uint32_t m[16], pm[16], s[16];
    for (uint32_t i = 0u; i < 16u; i++)
        m[i] = rd_u32(blk + (size_t)i * 4u);
    safe_memcpy(s, cv, 32u);
    safe_memcpy(s + 8, B3_IV, 16u);
    s[12] = (uint32_t)(ctr & 0xFFFFFFFFULL);
    s[13] = (uint32_t)(ctr >> 32);
    s[14] = bl;
    s[15] = fl;
    for (uint32_t r = 0u; r < 7u; r++) {
        for (uint32_t i = 0u; i < 8u; i++) {
            uint8_t a = B3_G[i][0], b = B3_G[i][1], c = B3_G[i][2], d = B3_G[i][3];
            s[a] += s[b] + m[i * 2u];
            s[d] = b3_r(s[d] ^ s[a], 16u);
            s[c] += s[d];
            s[b] = b3_r(s[b] ^ s[c], 12u);
            s[a] += s[b] + m[i * 2u + 1u];
            s[d] = b3_r(s[d] ^ s[a], 8u);
            s[c] += s[d];
            s[b] = b3_r(s[b] ^ s[c], 7u);
        }
        if (r < 6u) {
            for (uint32_t i = 0u; i < 16u; i++)
                pm[i] = m[B3_PERM[i]];
            safe_memcpy(m, pm, sizeof(m));
        }
    }
    for (uint32_t i = 0u; i < 8u; i++) {
        s[i] ^= s[i + 8u];
        s[i + 8u] ^= cv[i];
    }
    safe_memcpy(out, s, sizeof(s));
}
typedef struct {
    uint32_t kw[8], cv[8], st[54][8];
    uint64_t ctr;
    uint8_t buf[64], blen, nblk, fl, slen;
} B3Hasher;
static void b3_init_w(B3Hasher *h, const uint32_t kw[8], uint8_t fl) {
    safe_memset(h, 0, sizeof(*h));
    safe_memcpy(h->kw, kw, 32u);
    safe_memcpy(h->cv, kw, 32u);
    h->fl = fl;
}
static void b3_pack(uint8_t blk[64], const uint32_t l[8], const uint32_t r[8]) {
    for (uint32_t i = 0u; i < 8u; i++) {
        wr_u32(blk + (size_t)i * 4u, l[i]);
        wr_u32(blk + 32u + (size_t)i * 4u, r[i]);
    }
}
static void b3_update(B3Hasher *h, const uint8_t *in, size_t len) {
    while (len > 0u) {
        if ((uint32_t)h->nblk * 64u + h->blen == 1024u) {
            uint32_t o[16], cv[8];
            uint8_t pb[64];
            b3_comp(h->cv, h->buf, 64u, h->ctr, (uint8_t)(h->fl | 2u | (!h->nblk ? 1u : 0u)), o);
            safe_memcpy(cv, o, 32u);
            for (uint64_t t = h->ctr + 1ULL; !(t & 1ULL) && h->slen; t >>= 1) {
                b3_pack(pb, h->st[--h->slen], cv);
                b3_comp(h->kw, pb, 64u, 0ULL, (uint8_t)(h->fl | 4u), o);
                safe_memcpy(cv, o, 32u);
            }
            safe_memcpy(h->st[h->slen++], cv, 32u);
            safe_memcpy(h->cv, h->kw, 32u);
            h->ctr++;
            h->blen = h->nblk = 0u;
        }
        if (h->blen == 64u) {
            uint32_t o[16];
            b3_comp(h->cv, h->buf, 64u, h->ctr, (uint8_t)(h->fl | (!h->nblk ? 1u : 0u)), o);
            safe_memcpy(h->cv, o, 32u);
            h->blen = 0u;
            h->nblk++;
        }
        size_t tk = len < (size_t)(64u - h->blen) ? len : (size_t)(64u - h->blen);
        safe_memcpy(h->buf + h->blen, in, tk);
        h->blen = (uint8_t)(h->blen + (uint8_t)tk);
        in += tk;
        len -= tk;
    }
}
static void b3_final(const B3Hasher *h, uint8_t out[32]) {
    uint32_t icv[8], o[16];
    uint8_t blk[64] = {0}, bl = h->blen, fl = (uint8_t)(h->fl | 2u | (!h->nblk ? 1u : 0u));
    safe_memcpy(icv, h->cv, 32u);
    safe_memcpy(blk, h->buf, bl);
    uint64_t ctr = h->ctr;
    for (uint8_t si = h->slen; si > 0u;) {
        b3_comp(icv, blk, bl, ctr, fl, o);
        b3_pack(blk, h->st[--si], o);
        safe_memcpy(icv, h->kw, 32u);
        bl = 64u;
        ctr = 0ULL;
        fl = (uint8_t)(h->fl | 4u);
    }
    b3_comp(icv, blk, bl, ctr, (uint8_t)(fl | 8u), o);
    for (uint32_t i = 0u; i < 8u; i++)
        wr_u32(out + (size_t)i * 4u, o[i]);
}
static void b3_init_k(B3Hasher *h, const uint8_t k[32], uint8_t fl) {
    uint32_t kw[8];
    for (uint32_t i = 0u; i < 8u; i++)
        kw[i] = rd_u32(k + (size_t)i * 4u);
    b3_init_w(h, kw, fl);
}
static void b3_init_derive(B3Hasher *h, const char *ctx, size_t cl) {
    B3Hasher ch;
    uint8_t ck[32];
    b3_init_w(&ch, B3_IV, 32u);
    b3_update(&ch, (const uint8_t *)ctx, cl);
    b3_final(&ch, ck);
    b3_init_k(h, ck, 64u);
}
static void b3_derive(const char *ctx, size_t cl, const uint8_t *in, size_t l, uint8_t out[32]) {
    B3Hasher h;
    b3_init_derive(&h, ctx, cl);
    b3_update(&h, in, l);
    b3_final(&h, out);
}
static void b3_keyed(const uint8_t k[32], const uint8_t *in, size_t l, uint8_t out[32]) {
    B3Hasher h;
    b3_init_k(&h, k, 16u);
    b3_update(&h, in, l);
    b3_final(&h, out);
}

static bool vec_grow(void **p, uint32_t *cap, uint32_t need, size_t esz) {
    if (need <= *cap)
        return true;
    uint32_t nc = *cap ? *cap : 16u;
    while (nc < need)
        nc = nc > 0x7FFFFFFFu ? need : nc * 2u;
    if ((uint64_t)nc * (uint64_t)esz > (uint64_t)SIZE_MAX)
        return false;
    void *np = realloc(*p, (size_t)nc * esz);
    if (!np)
        return false;
    *p = np;
    *cap = nc;
    return true;
}

typedef struct {
    uint16_t param, pad;
    uint32_t off;
} LevelTerm;
typedef struct {
    uint32_t c_eff, terms_off;
    uint16_t k, pad;
} Level;
typedef struct {
    uint32_t off;
    uint16_t len, pad;
} LevelList;
typedef struct {
    uint8_t op, aux;
    uint16_t child_cnt;
    uint32_t child_off, aux_a, aux_b, iw_meta;
    uint64_t lit_u64;
} DagNode;
typedef struct {
    uint32_t node_count, type_root, body_root, nodes_off, mfv_off, rank, dag_off, dag_len;
    uint16_t univ_arity;
    uint8_t kind, has_body, cid[32];
    uint64_t caps, axiom_mask;
} DagFrame;
typedef struct {
    uint8_t phase;
    uint32_t code, item_idx, node_idx;
} ErrState;
static bool set_err(ErrState *e, uint8_t ph, uint32_t code, uint32_t mi, uint32_t ni) {
    if (e->phase == PH_NONE)
        *e = (ErrState){ph, code, mi, ni};
    return false;
}

typedef struct {
    uint8_t *zone_a, merkle_root[32], k_node[32], *iw_meta_valid, *reach_ictx0;
    const uint8_t *word_slice_bytes;
    uint32_t zone_a_len, proto, item_count, import_count, arena_word_count;
    uint16_t tlv_count;
    uint64_t slab_caps;
    DagFrame *imports, *items;
    uint32_t *imp_max_rank, *children, *mfv, *mfiv;
    DagNode *nodes;
    Level *wire_levels, *iw_meta_lvls;
    LevelTerm *wire_terms, *iw_meta_terms;
    uint32_t nodes_len, nodes_cap, children_len, children_cap, mfv_len, mfv_cap;
    uint32_t wire_levels_len, wire_levels_cap, wire_terms_len, wire_terms_cap;
    uint32_t iw_meta_len, iw_meta_cap, iw_meta_terms_len, iw_meta_terms_cap, iw_meta_valid_cap;
    ErrState err;
} Slab;

static bool dec_uleb(const uint8_t *b, uint32_t *pos, uint32_t end, uint32_t *out, uint32_t *de) {
    uint32_t v = 0u;
    for (uint32_t i = 0u; i < 5u; i++) {
        if (*pos >= end)
            return (*de = 501u), false;
        uint8_t c = b[(*pos)++];
        if (i == 4u && (c & 0xF0u))
            return (*de = 504u), false;
        v |= ((uint32_t)(c & 0x7Fu) << (i * 7u));
        if (!(c & 0x80u))
            return (i && !c) ? ((*de = 503u), false) : ((*out = v), true);
    }
    return (*de = 504u), false;
}
static bool dec_u2(const uint8_t *b, uint32_t *p, uint32_t e, uint32_t *x, uint32_t *y,
                   uint32_t *de) {
    return dec_uleb(b, p, e, x, de) && dec_uleb(b, p, e, y, de);
}
static bool dec_wire_lvl(Slab *s, const uint8_t *b, uint32_t *pos, uint32_t end, uint16_t ua,
                         uint32_t *oli, uint32_t *de) {
    uint32_t ce = 0u, k = 0u, prev_p = 0u, max_o = 0u;
    if (!dec_u2(b, pos, end, &ce, &k, de))
        return false;
    if (ce >= 65535u || k > (uint32_t)ua || k > MAX_UNIV_ARITY)
        return (*de = 510u), false;
    uint32_t to = s->wire_terms_len, li = s->wire_levels_len;
    if (!vec_grow((void **)&s->wire_terms, &s->wire_terms_cap, to + k, sizeof(LevelTerm)) ||
        !vec_grow((void **)&s->wire_levels, &s->wire_levels_cap, li + 1u, sizeof(Level)))
        return (*de = 105u), false;
    for (uint32_t j = 0u, p = 0u, o = 0u; j < k; j++) {
        if (!dec_u2(b, pos, end, &p, &o, de))
            return false;
        if (p >= (uint32_t)ua || o >= 65535u)
            return (*de = 510u), false;
        if (j && p <= prev_p)
            return (*de = 511u), false;
        prev_p = p;
        if (o > max_o)
            max_o = o;
        s->wire_terms[to + j] = (LevelTerm){(uint16_t)p, 0u, o};
    }
    if (k && ce && ce <= max_o)
        return (*de = 511u), false;
    s->wire_terms_len = to + k;
    s->wire_levels[li] = (Level){ce, to, (uint16_t)k, 0u};
    s->wire_levels_len = li + 1u;
    *oli = li;
    return true;
}
static bool fail_dag(Slab *s, bool is_imp, uint32_t oi, uint32_t ni, uint32_t de) {
    return de == 105u ? set_err(&s->err, PH_IO, 105u, 0u, 0u)
                      : set_err(&s->err, is_imp ? PH_IMPORT : PH_DAG, is_imp ? 404u : de, oi, ni);
}
static bool chk_imp_dep(Slab *s, const DagFrame *fr, bool imp, uint32_t oi, uint32_t ni, uint32_t j,
                        uint32_t *lb) {
    if ((s->imports[j].caps & ~fr->caps) || (s->imports[j].axiom_mask & ~fr->axiom_mask))
        return set_err(&s->err, imp ? PH_IMPORT : PH_DAG, imp ? 405u : 515u, oi, ni);
    uint32_t mr = s->imp_max_rank[j];
    if (!s->imports[j].kind) {
        if (mr == 0xFFFFFFFFu)
            return set_err(&s->err, imp ? PH_IMPORT : PH_DAG, imp ? 406u : 515u, oi, imp ? 0u : ni);
        mr++;
    }
    if (mr > *lb)
        *lb = mr;
    return true;
}
static bool decode_dag_frame(Slab *s, DagFrame *fr, const uint8_t *buf, uint32_t start,
                             uint32_t end, uint32_t max_imp, bool is_imp, uint32_t oi) {
    uint32_t pos = start, nc = fr->node_count;
    fr->nodes_off = s->nodes_len;
    fr->mfv_off = s->mfv_len;
    uint32_t cap_a = s->mfv_cap, cap_b = s->mfv_cap, cap_c = s->mfv_cap;
    if (!vec_grow((void **)&s->nodes, &s->nodes_cap, s->nodes_len + nc, sizeof(DagNode)) ||
        !vec_grow((void **)&s->mfv, &cap_a, s->mfv_len + nc, sizeof(uint32_t)) ||
        !vec_grow((void **)&s->mfiv, &cap_b, s->mfv_len + nc, sizeof(uint32_t)) ||
        !vec_grow((void **)&s->reach_ictx0, &cap_c, s->mfv_len + nc, sizeof(uint8_t)))
        return set_err(&s->err, PH_IO, 105u, 0u, 0u);
    s->mfv_cap = cap_a;
    for (uint32_t i = 0u; i < nc; i++) {
        uint32_t de = 0u;
        if (pos >= end)
            return fail_dag(s, is_imp, oi, i, 501u);
        uint8_t op = buf[pos++], cc_raw = op_arity(op);
        if (cc_raw == 255u)
            return fail_dag(s, is_imp, oi, i, 505u);
        if (op >= 0x80u && !(fr->caps & CAP_CUBICAL_I))
            return fail_dag(s, is_imp, oi, i, 516u);
        uint16_t cc = (uint16_t)cc_raw;
        DagNode nd = {op, 0u, cc, 0u, 0u, 0u, 0xFFFFFFFFu, 0ULL};
        if (op == OP_VAR) {
            if (!dec_uleb(buf, &pos, end, &nd.aux_a, &de) ||
                (nd.aux_a >= MAX_DB_IDX && ((de = 509u), 1)))
                return fail_dag(s, is_imp, oi, i, de);
        } else if (op == OP_IVAR) {
            if (!dec_uleb(buf, &pos, end, &nd.aux_a, &de) ||
                (nd.aux_a >= MAX_ICTX_LEN && ((de = 517u), 1)))
                return fail_dag(s, is_imp, oi, i, de);
        } else if (op == OP_SYS) {
            if (pos >= end)
                return fail_dag(s, is_imp, oi, i, 501u);
            nd.aux = buf[pos++];
            if (nd.aux > MAX_SYS_BRANCHES)
                return fail_dag(s, is_imp, oi, i, 505u);
            cc = (uint16_t)(1u + 2u * (uint16_t)nd.aux);
            nd.child_cnt = cc;
        } else if (op == OP_CONST) {
            if (!dec_u2(buf, &pos, end, &nd.aux_a, &nd.aux_b, &de) ||
                ((nd.aux_a >= max_imp || nd.aux_b != (uint32_t)s->imports[nd.aux_a].univ_arity) &&
                 ((de = 507u), 1)))
                return fail_dag(s, is_imp, oi, i, de);
            nd.child_off = s->wire_levels_len;
            for (uint32_t j = 0u, li = 0u; j < nd.aux_b; j++)
                if (!dec_wire_lvl(s, buf, &pos, end, fr->univ_arity, &li, &de))
                    return fail_dag(s, is_imp, oi, i, de);
        } else if (op == OP_SORT || op == OP_IW || op == OP_VM_REG) {
            if (pos >= end)
                return fail_dag(s, is_imp, oi, i, 501u);
            nd.aux = buf[pos++];
            if (nd.aux >= (op == OP_VM_REG ? 16u : 2u))
                return fail_dag(s, is_imp, oi, i, 505u);
            if (op == OP_SORT &&
                !dec_wire_lvl(s, buf, &pos, end, fr->univ_arity, &nd.child_off, &de))
                return fail_dag(s, is_imp, oi, i, de);
        } else if (op == OP_LIFT || op == OP_LIFT_INTRO) {
            if (!dec_wire_lvl(s, buf, &pos, end, fr->univ_arity, &nd.aux_a, &de) ||
                !dec_wire_lvl(s, buf, &pos, end, fr->univ_arity, &nd.aux_b, &de))
                return fail_dag(s, is_imp, oi, i, de);
        } else if (op == OP_W64_LIT) {
            if ((uint64_t)pos + 8ULL > (uint64_t)end)
                return fail_dag(s, is_imp, oi, i, 501u);
            nd.lit_u64 = rd_u64(buf + pos);
            pos += 8u;
        } else if (op == OP_WORD_SLICE_LIT) {
            if (!dec_u2(buf, &pos, end, &nd.aux_a, &nd.aux_b, &de) ||
                ((nd.aux_b > MAX_SLICE_WORDS ||
                  (uint64_t)nd.aux_a + nd.aux_b > s->arena_word_count) &&
                 ((de = 512u), 1)))
                return fail_dag(s, is_imp, oi, i, de);
        }
        if (op == OP_IW || op == OP_IW_REC) {
            uint32_t mi = s->iw_meta_len, cnt = op == OP_IW ? 2u : 1u;
            if (!vec_grow((void **)&s->iw_meta_lvls, &s->iw_meta_cap, mi + cnt, sizeof(Level)) ||
                !vec_grow((void **)&s->iw_meta_valid, &s->iw_meta_valid_cap, mi + cnt, 1u))
                return set_err(&s->err, PH_IO, 105u, 0u, 0u);
            safe_memset(s->iw_meta_valid + mi, 0, cnt);
            s->iw_meta_len = mi + cnt;
            nd.iw_meta = mi;
        }
        uint32_t m = op == OP_VAR ? nd.aux_a + 1u : 0u;
        uint32_t mi_v = op == OP_IVAR ? nd.aux_a + 1u : 0u;
        if (cc) {
            uint32_t coff = s->children_len;
            if (!vec_grow((void **)&s->children, &s->children_cap, coff + cc, sizeof(uint32_t)))
                return set_err(&s->err, PH_IO, 105u, 0u, 0u);
            nd.child_off = coff;
            for (uint16_t c = 0u; c < cc; c++) {
                uint32_t raw = 0u, cm = 0u, cmi = 0u;
                if (!dec_uleb(buf, &pos, end, &raw, &de))
                    return fail_dag(s, is_imp, oi, i, de);
                uint32_t tg = raw & 3u, val = raw >> 2;
                if (!tg) {
                    if (val >= i)
                        return fail_dag(s, is_imp, oi, i, 506u);
                    cm = s->mfv[fr->mfv_off + val];
                    cmi = s->mfiv[fr->mfv_off + val];
                } else if (tg == 1u) {
                    if (val >= max_imp || s->imports[val].univ_arity)
                        return fail_dag(s, is_imp, oi, i, 507u);
                } else if (tg == 2u)
                    return fail_dag(s, is_imp, oi, i, 508u);
                else if (val >= 256u) {
                    if (val - 256u >= MAX_DB_IDX)
                        return fail_dag(s, is_imp, oi, i, 509u);
                    cm = val - 255u;
                } else if (!inline_prim_op(val))
                    return fail_dag(s, is_imp, oi, i, 509u);
                if (c == 1u && (op == OP_PI || op == OP_LAM || op == OP_SIGMA) && cm)
                    cm--;
                if (is_ivar_bind_slot(op, c) && cmi)
                    cmi--;
                if (cm > m)
                    m = cm;
                if (cmi > mi_v)
                    mi_v = cmi;
                s->children[coff + c] = raw;
            }
            s->children_len = coff + cc;
        }
        s->nodes[fr->nodes_off + i] = nd;
        s->mfv[fr->mfv_off + i] = m;
        s->mfiv[fr->mfv_off + i] = mi_v;
        s->reach_ictx0[fr->mfv_off + i] = 0u;
    }
    s->nodes_len += nc;
    s->mfv_len += nc;
    if (pos != end)
        return fail_dag(s, is_imp, oi, nc ? nc - 1u : 0u, 502u);
    if (s->mfv[fr->mfv_off + fr->type_root])
        return fail_dag(s, is_imp, oi, fr->type_root, 513u);
    if (fr->has_body && s->mfv[fr->mfv_off + fr->body_root])
        return fail_dag(s, is_imp, oi, fr->body_root, 513u);
    if (s->mfiv[fr->mfv_off + fr->type_root])
        return fail_dag(s, is_imp, oi, fr->type_root, 517u);
    if (fr->has_body && s->mfiv[fr->mfv_off + fr->body_root])
        return fail_dag(s, is_imp, oi, fr->body_root, 517u);
    uint8_t *reach = (uint8_t *)calloc((size_t)nc, 1u);
    if (!reach)
        return set_err(&s->err, PH_IO, 105u, 0u, 0u);
    reach[fr->type_root] = 1u;
    s->reach_ictx0[fr->mfv_off + fr->type_root] = 1u;
    if (fr->has_body) {
        reach[fr->body_root] = 1u;
        s->reach_ictx0[fr->mfv_off + fr->body_root] = 1u;
    }
    for (uint32_t k = nc; k > 0u; k--) {
        uint32_t idx = k - 1u;
        if (!reach[idx])
            continue;
        uint8_t r0 = s->reach_ictx0[fr->mfv_off + idx];
        const DagNode *nd = &s->nodes[fr->nodes_off + idx];
        for (uint16_t c = 0u; c < nd->child_cnt; c++) {
            uint32_t raw = s->children[nd->child_off + c];
            if (!(raw & 3u)) {
                uint32_t cv = raw >> 2;
                reach[cv] = 1u;
                if (r0 && !is_ivar_bind_slot(nd->op, c))
                    s->reach_ictx0[fr->mfv_off + cv] = 1u;
            }
        }
    }
    uint32_t lb = 0u;
    bool ok = true;
    for (uint32_t i = 0u; ok && i < nc; i++) {
        if (!reach[i])
            ok = fail_dag(s, is_imp, oi, i, 514u);
        const DagNode *nd = &s->nodes[fr->nodes_off + i];
        if (ok && nd->op == OP_CONST)
            ok = chk_imp_dep(s, fr, is_imp, oi, i, nd->aux_a, &lb);
        for (uint16_t c = 0u; ok && c < nd->child_cnt; c++) {
            uint32_t raw = s->children[nd->child_off + c];
            if ((raw & 3u) == 1u)
                ok = chk_imp_dep(s, fr, is_imp, oi, i, raw >> 2, &lb);
        }
    }
    free(reach);
    if (!ok)
        return false;
    if (is_imp && s->imp_max_rank[oi] < lb)
        return set_err(&s->err, PH_IMPORT, 406u, oi, 0u);
    fr->rank = is_imp ? s->imp_max_rank[oi] : lb;
    return true;
}
static void b3_feed_wlvl(B3Hasher *h, const Slab *s, uint32_t li) {
    Level l = s->wire_levels[li];
    uint8_t b6[6];
    wr_u32(b6, l.c_eff);
    wr_u16(b6 + 4, l.k);
    b3_update(h, b6, 6u);
    for (uint16_t j = 0u; j < l.k; j++) {
        LevelTerm t = s->wire_terms[l.terms_off + j];
        wr_u16(b6, t.param);
        wr_u32(b6 + 2, t.off);
        b3_update(h, b6, 6u);
    }
}
static bool compute_frame_cid(Slab *s, const DagFrame *fr, uint8_t out_cid[32]) {
    uint32_t nc = fr->node_count;
    uint8_t *nh = (uint8_t *)malloc((size_t)nc * 32u);
    if (!nh)
        return set_err(&s->err, PH_IO, 105u, 0u, 0u);
    for (uint32_t i = 0u; i < nc; i++) {
        const DagNode *nd = &s->nodes[fr->nodes_off + i];
        B3Hasher h;
        uint8_t tmp[35];
        b3_init_k(&h, s->k_node, 16u);
        b3_update(&h, &nd->op, 1u);
        if (nd->op == OP_VAR || nd->op == OP_IVAR) {
            wr_u32(tmp, nd->aux_a);
            b3_update(&h, tmp, 4u);
        } else if (nd->op == OP_SYS) {
            b3_update(&h, &nd->aux, 1u);
        } else if (nd->op == OP_CONST) {
            b3_update(&h, s->imports[nd->aux_a].cid, 32u);
            wr_u16(tmp, (uint16_t)nd->aux_b);
            b3_update(&h, tmp, 2u);
            for (uint32_t j = 0u; j < nd->aux_b; j++)
                b3_feed_wlvl(&h, s, nd->child_off + j);
        } else if (nd->op == OP_SORT) {
            b3_update(&h, &nd->aux, 1u);
            b3_feed_wlvl(&h, s, nd->child_off);
        } else if (nd->op == OP_LIFT || nd->op == OP_LIFT_INTRO) {
            b3_feed_wlvl(&h, s, nd->aux_a);
            b3_feed_wlvl(&h, s, nd->aux_b);
        } else if (nd->op == OP_IW || nd->op == OP_VM_REG)
            b3_update(&h, &nd->aux, 1u);
        else if (nd->op == OP_W64_LIT) {
            wr_u64(tmp, nd->lit_u64);
            b3_update(&h, tmp, 8u);
        } else if (nd->op == OP_WORD_SLICE_LIT) {
            wr_u32(tmp, nd->aux_b);
            b3_update(&h, tmp, 4u);
            if (nd->aux_b)
                b3_update(&h, s->word_slice_bytes + (size_t)nd->aux_a * 8u, (size_t)nd->aux_b * 8u);
        }
        for (uint16_t c = 0u; c < nd->child_cnt; c++) {
            uint32_t raw = s->children[nd->child_off + c], tg = raw & 3u, val = raw >> 2;
            uint8_t ch[32];
            if (!tg)
                safe_memcpy(ch, nh + (size_t)val * 32u, 32u);
            else if (tg == 1u) {
                tmp[0] = (uint8_t)OP_CONST;
                safe_memcpy(tmp + 1, s->imports[val].cid, 32u);
                wr_u16(tmp + 33, 0u);
                b3_keyed(s->k_node, tmp, 35u, ch);
            } else if (val >= 256u) {
                tmp[0] = (uint8_t)OP_VAR;
                wr_u32(tmp + 1, val - 256u);
                b3_keyed(s->k_node, tmp, 5u, ch);
            } else {
                uint8_t pop = inline_prim_op(val);
                b3_keyed(s->k_node, &pop, 1u, ch);
            }
            b3_update(&h, ch, 32u);
        }
        b3_final(&h, nh + (size_t)i * 32u);
    }
    uint8_t pre[82];
    wr_u64(pre, fr->caps);
    wr_u64(pre + 8, fr->axiom_mask);
    wr_u16(pre + 16, fr->univ_arity);
    safe_memcpy(pre + 18, nh + (size_t)fr->type_root * 32u, 32u);
    if (!fr->kind)
        b3_derive("SLIR3:THM", 9u, pre, 50u, out_cid);
    else {
        safe_memcpy(pre + 50, nh + (size_t)fr->body_root * 32u, 32u);
        b3_derive("SLIR3:DEF", 9u, pre, 82u, out_cid);
    }
    free(nh);
    return true;
}

/* === PURE_MATH_CORE_BEGIN === */
enum { V_INVALID = 0, V_EMPTY, V_UNIT, V_TT, V_BOOL, V_FALSE, V_TRUE, V_NAT, V_ZERO, V_WORD64 };
enum { V_WORD_SLICE = 10, V_VM_STATE, V_W64_LIT, V_SLICE_LIT, V_SORT, V_PI, V_LAM, V_SIGMA };
enum { V_PAIR = 18, V_LIFT, V_LIFT_INTRO, V_SUCC, V_IW, V_SUP, V_IDF, V_REFL_F, V_EQS, V_REFL_S };
enum { V_MK_VM_STATE = 28, V_DEF_LAZY, V_BUILTIN, V_NEUTRAL };
/* Module B semantic values */
enum { V_ITYPE = 32, V_FTYPE, V_IVAL, V_FACE, V_SYS, V_PATH, V_PLAM, V_GLUE, V_GLUE_INTRO };
enum { V_IDF_BOX = 41, V_HCOMP, V_PUSHOUT, V_PO_INL, V_PO_INR, V_PO_PUSH };
enum { V_SETQUOT = 47, V_QMK, V_QEQ, V_QTRUNC, V_PROPTRUNC, V_TMK, V_TSQUASH };
enum { V_IM = 54, V_IM_COREC, V_IM_BISIM, V_TRANSP_IM };

enum { CLO_AST = 1, CLO_LAM_COD, CLO_CONST, CLO_NAT_STEP, CLO_ID_MOTIVE, CLO_BINREC_STEP };
enum { CLO_W64_EXT = 7, CLO_IW_FAM1, CLO_IW_RINF_TY, CLO_IW_RINF, CLO_IW_MOTIVE, CLO_IHINF_BODY };
enum { CLO_IW_STEP = 13 };
/* Module B Clos kinds */
enum { CLO_IS_CONTR_COD = 14, CLO_CONST_PATH, CLO_FIBER_COD, CLO_IS_EQUIV_COD, CLO_EQUIV_COD };
enum { CLO_IS_PROP1 = 19, CLO_IS_SET1, CLO_IS_SET2 };
enum { CLO_PO_SIDE = 22, CLO_PO_FP, CLO_SQ_ISSET, CLO_SQ_F, CLO_SQ_FEQ1, CLO_SQ_FEQ2 };
enum { CLO_SQ_FEQ3 = 28, CLO_PT_ISPROP, CLO_PT_F };
enum { CLO_IM_B_TY = 31, CLO_IM_R_TY, CLO_IM_R_TY2, CLO_IM_TAIL_TY, CLO_IM_HSTEP };
enum { CLO_IM_TSTEP1 = 36, CLO_IM_TSTEP2, CLO_IM_TSTEP3, CLO_IM_REL1, CLO_IM_REL2 };
enum { CLO_IM_BH1 = 41, CLO_IM_BH2, CLO_IM_BH3, CLO_IM_BH4 };
enum { CLO_IM_BT1 = 45, CLO_IM_BT2, CLO_IM_BT3, CLO_IM_BT4, CLO_IM_BT5 };

enum { BI_CONST = 1, BI_CHFIN_STEP, BI_CHFIN_STEP2, BI_IHFIN_MOTIVE, BI_IHFIN_STEP };
enum { BI_IHFIN_STEP2 = 6, BI_IHFIN_STEP3, BI_IHINF_MOTIVE, BI_IHINF_TRUE, BI_INF_IH };
/* Module B BuiltIn lambdas */
enum { BI_ID = 11, BI_IDEQUIV_SND, BI_IDEQUIV_CONTR, BI_PI_TRANSP, BI_PI_HCOMP };
enum { BI_IM_COREC_TAIL = 16, BI_IM_HCOMP_TAIL, BI_IM_TRANSP_TAIL, BI_IM_BISIM_TAIL };

enum { ICLO_AST = 1, ICLO_THUNK_AST, ICLO_CONST, ICLO_REPARAM, ICLO_PAPP, ICLO_APP_VAL };
enum { ICLO_PROJ = 7, ICLO_PI_COD, ICLO_COMP_TUBE, ICLO_HFILL_TUBE, ICLO_HFILL_LINE };
enum { ICLO_SYS = 12, ICLO_PATH_TRANSP, ICLO_PATH_HCOMP, ICLO_IDEQUIV_R, ICLO_IDEQUIV_K };
enum { ICLO_LINE_EQUIV = 17, ICLO_EQUIV_LINE, ICLO_GLUE_PRES, ICLO_GLUE_TRANSP_FIB };
enum { ICLO_GLUE_HCOMP_T = 21, ICLO_SWAN_J, ICLO_PO_PUSH_LINE, ICLO_PO_TRANSP_AB };
enum { ICLO_HIT_REC_VAL = 25, ICLO_HIT_REC_TY, ICLO_HIT_TRANSP, ICLO_IW_LINE, ICLO_IW_A_LINE };
enum { ICLO_IW_CHFIN_LINE = 30, ICLO_IW_CHINF_LINE, ICLO_SQ_QEQ_LINE, ICLO_SQ_R_LINE };
enum { ICLO_SQ_QTRUNC_P = 34, ICLO_SQ_QTRUNC_C, ICLO_SQ_QTRUNC_WALL, ICLO_SQ_U1_ADJ };
enum { ICLO_SQ_S1_TUBE = 38, ICLO_PT_TSQUASH_P, ICLO_PT_WALL, ICLO_IM_B_LINE, ICLO_IM_IDX_LINE };
enum { ICLO_IM_TY_AT = 43, ICLO_IM_A_IDX_LINE, ICLO_IM_TAIL_COMP_TUBE, ICLO_IM_TAIL_TY_LINE };
enum { ICLO_IM_H_B_LINE = 47, ICLO_IM_BISIM_PATH_BK, ICLO_IM_BISIM_WALL, ICLO_IM_BISIM_T_LINE };
enum { ICLO_GLUE_A_LINE = 51, ICLO_GLUE_T_LINE, ICLO_GLUE_E_LINE, ICLO_PATH_A_LINE };
enum { ICLO_PATH_END_LINE = 55, ICLO_PI_DOM_LINE, ICLO_PI_X_FILL, ICLO_SIG_A_FILL };
enum { ICLO_LIFT_INNER = 59, ICLO_IDF_LINE, ICLO_PO_FIELD, ICLO_SQ_FIELD, ICLO_PT_FIELD };
enum { ICLO_IM_FIELD = 64, ICLO_IM_TAIL_TRANSP_B, ICLO_IM_BISIM_RES_LINE };

enum { N_VAR = 1, N_CONST, N_APP, N_FST, N_SND, N_LOWER, N_EMPTY_REC, N_BOOL_REC, N_NAT_REC };
enum { N_IW_REC = 10, N_IW_MAP_IH, N_IW_MAP_INF, N_J_F, N_J_S, N_K_S, N_W64_BIN_REC, N_ALU };
enum { N_SLICE = 18, N_VM_PROJ, N_SILVM_STEP, N_SILVM_EXEC, N_AX };
/* Module B Neutral heads */
enum { N_PAPP = 23, N_TRANSP, N_UNGLUE, N_IDF_UNBOX, N_PO_REC, N_SETQUOT_REC, N_PROPTRUNC_REC };
enum { N_IM_HEAD = 30, N_IM_TAIL };

enum { DNF_ZERO = 0u, DNF_ONE = 1u, DNF_ATOM_BASE = 2u, DNF_NATOM_BASE = 34u, DNF_PREALLOC = 66u };

typedef struct {
    uint32_t a, b;
} Cube32;
typedef struct {
    uint32_t len;
    Cube32 c[MAX_DNF_CLAUSES];
} Dnf;
typedef struct {
    uint32_t len, changed;
    uint32_t map[MAX_ICTX_LEN];
} ISub;
typedef struct {
    uint8_t tag, aux;
    uint16_t pad;
    uint32_t idx;
    uint64_t data;
} Val;
typedef struct {
    uint8_t kind, aux, under_bot, pad;
    uint32_t frame_id, node_idx, ty_env, val_env, ienv, ictx_len;
    LevelList env_levels;
    Level l0;
    Val v[5];
} Clos;
typedef struct {
    uint8_t kind, aux;
    uint16_t pad;
    uint32_t u0, u1, u2, u3, u4, u5, dmask;
    LevelList lvls;
    Level l0;
    Val v[5];
    uint32_t sf[4], sic[4];
} IClos;
typedef struct {
    Val ty;
    uint8_t count, pad[3];
    uint32_t dmask, phi[MAX_SYS_BRANCHES], th[MAX_SYS_BRANCHES];
} SysBox;
typedef struct {
    uint8_t stage, pad[3];
    Val I, A, k_fin, r_fin, has_inf, B, r_inf;
    Level u_A, u_B, u_W;
} IWParams;
typedef struct {
    Val I, A, B, r;
    Level u_A, u_B;
} IMParams;
typedef struct {
    Val A, B, C, f, g;
} POParams;
typedef struct {
    uint32_t dmask;
    Val pc, status, mem, r[16];
} VMStateBox;
typedef struct {
    uint8_t aux, pad[3];
    uint32_t u32, u32b, u32c, dmask;
    Level l0, l1;
    LevelList lvls;
    Val v[6];
    Clos clo;
} VBox;
typedef struct {
    uint8_t kind, op, aux, pad;
    uint32_t u32, u32b, n0;
    Level l0;
    LevelList lvls;
    Val v[6];
} Neut;
typedef struct {
    uint32_t prev, len, dmask;
    Val val;
} EnvNode;
typedef struct {
    uint32_t prev, len, iv, dmask;
} IEnvNode;
typedef struct {
    uint8_t cached, is_ground;
    Val val;
} CacheEntry;
typedef struct {
    uint32_t ty, val, len, ienv, ilen, fid;
    uint8_t under_bot;
    LevelList lvls;
} InferEnv;
typedef struct {
    Slab *slab;
    uint32_t owner_idx, cur_node, ictx_len, active_frame_id;
    bool is_import_check;
    uint32_t nbe_steps, arena_slots, stack_depth, live_slice_words;
    uint64_t slab_vm_steps;
    VBox *boxes;
    Neut *neuts;
    IWParams *iws;
    IMParams *ims;
    POParams *pos;
    VMStateBox *vms;
    EnvNode *envs, *spines;
    IEnvNode *ienvs;
    Dnf *dnfs;
    IClos *iclos;
    SysBox *syss;
    Level *elvl;
    LevelTerm *eterm;
    uint64_t *dyn_words;
    CacheEntry *closed_ty, *closed_vm;
    uint32_t boxes_len, boxes_cap, neuts_len, neuts_cap, iws_len, iws_cap, ims_len, ims_cap;
    uint32_t pos_len, pos_cap, vms_len, vms_cap, envs_len, envs_cap, spines_len, spines_cap;
    uint32_t ienvs_len, ienvs_cap, dnfs_len, dnfs_cap, iclos_len, iclos_cap, syss_len, syss_cap;
    uint32_t elvl_len, elvl_cap, eterm_len, eterm_cap, dyn_words_len, dyn_words_cap;
    uint32_t closed_ty_cap, closed_vm_cap;
} EvalCtx;

#define BX(v) (c->boxes[(v).idx])
#define IW(i) (c->iws[(i)])
#define IM(i) (c->ims[(i)])
#define PO(i) (c->pos[(i)])
#define ZV ((Val){0u, 0u, 0u, 0u, 0ULL})
#define VI(t) ((Val){(uint8_t)(t), 0u, 0u, 0u, 0ULL})
#define W64(x) ((Val){V_W64_LIT, 0u, 0u, 0u, (uint64_t)(x)})
#define L0 ((Level){0u, 0u, 0u, 0u})
#define V_IV(id) ((Val){V_IVAL, 0u, 0u, (uint32_t)(id), 0ULL})
#define V_FC(id) ((Val){V_FACE, 0u, 0u, (uint32_t)(id), 0ULL})

static bool ctx_ok(const EvalCtx *c) { return c->slab->err.phase == PH_NONE; }
static const DagFrame *get_fr(const EvalCtx *c, uint32_t fid) {
    return fid < c->slab->import_count ? &c->slab->imports[fid]
                                       : &c->slab->items[fid - c->slab->import_count];
}
static bool ctx_err(EvalCtx *c, uint8_t ph, uint32_t code) {
    if (c->slab->err.phase == PH_NONE) {
        bool im = c->is_import_check && (ph == PH_INFER || ph == PH_CONV);
        set_err(&c->slab->err, im ? PH_IMPORT : ph, im ? 408u : code, c->owner_idx, c->cur_node);
    }
    return false;
}
static bool enter_step(EvalCtx *c) {
    if (!ctx_ok(c))
        return false;
    if (c->nbe_steps >= MAX_NBE_STEPS)
        return ctx_err(c, PH_BUDGET, 801u);
    if (c->stack_depth >= MAX_STACK_DEPTH)
        return ctx_err(c, PH_BUDGET, 803u);
    c->nbe_steps++;
    c->stack_depth++;
    return true;
}
static void leave_st(EvalCtx *c) {
    if (c->stack_depth)
        c->stack_depth--;
}
static bool grow_slot(EvalCtx *c, void **p, uint32_t *cap, uint32_t *len, size_t esz, bool chg) {
    if (!ctx_ok(c))
        return false;
    if (chg) {
        if (c->arena_slots >= MAX_ARENA_SLOTS)
            return ctx_err(c, PH_BUDGET, 802u);
        c->arena_slots++;
    }
    if (!vec_grow(p, cap, *len + 1u, esz))
        return ctx_err(c, PH_IO, 105u);
    return (*len)++, true;
}
static uint32_t dmask_cur(const EvalCtx *c) {
    return c->ictx_len >= MAX_ICTX_LEN ? 0xFFFFFFFFu : ((1u << c->ictx_len) - 1u);
}
static uint32_t dnf_dmask(const EvalCtx *c, uint32_t id) {
    if (id <= DNF_ONE)
        return 0u;
    const Dnf *d = &c->dnfs[id];
    uint32_t m = 0u;
    for (uint32_t i = 0u; i < d->len; i++)
        m |= d->c[i].a | d->c[i].b;
    return m;
}
static uint32_t val_dmask(const EvalCtx *c, Val v) {
    if (!v.tag || v.tag < V_SORT || v.tag == V_ITYPE || v.tag == V_FTYPE)
        return 0u;
    if (v.tag == V_IVAL || v.tag == V_FACE)
        return dnf_dmask(c, v.idx);
    if (v.tag == V_SYS)
        return c->syss[v.idx].dmask;
    if (v.tag == V_MK_VM_STATE)
        return c->vms[v.idx].dmask;
    if (v.tag == V_DEF_LAZY)
        return c->boxes[v.idx].dmask | (v.data ? c->spines[(uint32_t)v.data].dmask : 0u);
    return c->boxes[v.idx].dmask;
}
static Val box_v(EvalCtx *c, uint8_t tg, VBox b) {
    if (!grow_slot(c, (void **)&c->boxes, &c->boxes_cap, &c->boxes_len, sizeof(VBox), true))
        return ZV;
    uint32_t dm = dmask_cur(c);
    for (uint32_t j = 0u; j < 6u; j++)
        dm |= val_dmask(c, b.v[j]);
    if (b.clo.kind) {
        if (b.clo.ty_env)
            dm |= c->envs[b.clo.ty_env].dmask;
        if (b.clo.val_env)
            dm |= c->envs[b.clo.val_env].dmask;
        if (b.clo.ienv)
            dm |= c->ienvs[b.clo.ienv].dmask;
        for (uint32_t j = 0u; j < 5u; j++)
            dm |= val_dmask(c, b.clo.v[j]);
    }
    b.dmask = dm;
    uint32_t idx = c->boxes_len - 1u;
    c->boxes[idx] = b;
    return (Val){tg, 0u, 0u, idx, 0ULL};
}
static Val mk_bx(EvalCtx *c, uint8_t tg, uint32_t u, Val a, Val b, Val d) {
    return box_v(c, tg, (VBox){.u32 = u, .v = {a, b, d, ZV, ZV, ZV}});
}
static Val neut_v(EvalCtx *c, Val ty, Neut n) {
    if (!grow_slot(c, (void **)&c->neuts, &c->neuts_cap, &c->neuts_len, sizeof(Neut), true))
        return ZV;
    uint32_t ni = c->neuts_len - 1u;
    c->neuts[ni] = n;
    return mk_bx(c, V_NEUTRAL, ni, ty, ZV, ZV);
}
static Val mk_nf(EvalCtx *c, Val ty, uint8_t k, uint8_t op, uint8_t aux, uint32_t u32, uint32_t n0,
                 Level l0, Val a, Val b, Val d, Val e, Val f) {
    return neut_v(c, ty,
                  (Neut){k, op, aux, 0u, u32, 0u, n0, l0, {0u, 0u, 0u}, {a, b, d, e, f, ZV}});
}
#define MK_N3(ty, k, n0, a, b, d) mk_nf(c, (ty), (k), 0u, 0u, 0u, (n0), L0, (a), (b), (d), ZV, ZV)
#define SORT(s, u) box_v(c, V_SORT, (VBox){.aux = (s), .l0 = (u)})
#define S0 SORT(STAGE_S, L0)
#define F0_S SORT(STAGE_F, L0)
#define REN(n, t) mk_bx(c, V_NEUTRAL, (n), (t), ZV, ZV)
#define MKIW(u, i) mk_bx(c, V_IW, (u), (i), ZV, ZV)
#define MKIM(u, i) mk_bx(c, V_IM, (u), (i), ZV, ZV)
#define NVAR(t, l) mk_nf(c, (t), N_VAR, 0u, 0u, (l), 0u, L0, (t), ZV, ZV, ZV, ZV)
#define IWPI(iw, k, ax, l, a) mk_pi_k(c, IW(iw).I, (k), (ax), (iw), (l), (a), ZV, ZV)
static Val mk_clo(EvalCtx *c, uint8_t tg, Val d, Clos cl) {
    return box_v(c, tg, (VBox){.v = {d}, .clo = cl});
}
static Val mk_arr(EvalCtx *c, Val a, Val b) {
    return mk_clo(c, V_PI, a, (Clos){.kind = CLO_CONST, .v = {b}});
}
static Val mk_cl_ast(EvalCtx *c, uint8_t tg, Val d, uint8_t k, uint32_t fid, uint32_t ni,
                     uint32_t te, uint32_t ve, uint32_t ie, uint32_t il, uint8_t ub, LevelList ll,
                     Val v0) {
    return mk_clo(c, tg, d,
                  (Clos){k, 0u, ub, 0u, fid, ni, te, ve, ie, il, ll, L0, {v0, ZV, ZV, ZV, ZV}});
}
static Val mk_pi_k(EvalCtx *c, Val d, uint8_t k, uint8_t aux, uint32_t fid, Level l, Val a, Val b,
                   Val g) {
    return mk_clo(
        c, V_PI, d,
        (Clos){k, aux, 0u, 0u, fid, 0u, 0u, 0u, 0u, 0u, {0u, 0u, 0u}, l, {a, b, g, ZV, ZV}});
}
static Val mk_pi_k5(EvalCtx *c, Val d, uint8_t k, uint8_t aux, uint32_t fid, Val a, Val b, Val g,
                    Val e, Val f) {
    return mk_clo(
        c, V_PI, d,
        (Clos){k, aux, 0u, 0u, fid, 0u, 0u, 0u, 0u, 0u, {0u, 0u, 0u}, L0, {a, b, g, e, f}});
}
static Val mk_bi(EvalCtx *c, uint8_t k, uint32_t u, Level l, Val a, Val b, Val d0, Val d1) {
    return box_v(c, V_BUILTIN, (VBox){.aux = k, .u32 = u, .l0 = l, .v = {a, b, d0, d1, ZV, ZV}});
}
static Val mk_bi_u2(EvalCtx *c, uint8_t k, uint32_t u, uint32_t u2, Val a, Val b, Val d0, Val d1) {
    return box_v(c, V_BUILTIN, (VBox){.aux = k, .u32 = u, .u32b = u2, .v = {a, b, d0, d1, ZV, ZV}});
}
#define BI(k, u, l, a, b, d) mk_bi(c, (k), (u), (l), (a), (b), (d), ZV)
static uint32_t push_iclo(EvalCtx *c, IClos ic) {
    if (!grow_slot(c, (void **)&c->iclos, &c->iclos_cap, &c->iclos_len, sizeof(IClos), false))
        return 0u;
    uint32_t dm = dmask_cur(c);
    for (uint32_t j = 0u; j < 5u; j++)
        dm |= val_dmask(c, ic.v[j]);
    if (ic.kind == ICLO_AST || ic.kind == ICLO_THUNK_AST) {
        if (ic.u2)
            dm |= c->envs[ic.u2].dmask;
        if (ic.u3)
            dm |= c->ienvs[ic.u3].dmask;
    }
    ic.dmask = dm;
    return (c->iclos[c->iclos_len - 1u] = ic), c->iclos_len - 1u;
}
static uint32_t mk_iclo_const(EvalCtx *c, Val v) {
    return push_iclo(c, (IClos){.kind = ICLO_CONST, .v = {v}});
}
static uint32_t mk_iclo_ast(EvalCtx *c, uint8_t k, uint32_t fid, uint32_t raw, uint32_t ve,
                            uint32_t ie, LevelList ll) {
    return push_iclo(c, (IClos){.kind = k, .u0 = fid, .u1 = raw, .u2 = ve, .u3 = ie, .lvls = ll});
}
static uint32_t mk_iclo_reparam(EvalCtx *c, uint32_t inner, uint8_t mode, uint32_t iv0,
                                uint32_t iv1) {
    return push_iclo(c,
                     (IClos){.kind = ICLO_REPARAM, .aux = mode, .u0 = inner, .u1 = iv0, .u2 = iv1});
}
static uint32_t push_iw(EvalCtx *c, IWParams p) {
    if (!grow_slot(c, (void **)&c->iws, &c->iws_cap, &c->iws_len, sizeof(IWParams), false))
        return 0u;
    return (c->iws[c->iws_len - 1u] = p), c->iws_len - 1u;
}
static uint32_t push_im(EvalCtx *c, IMParams p) {
    if (!grow_slot(c, (void **)&c->ims, &c->ims_cap, &c->ims_len, sizeof(IMParams), false))
        return 0u;
    return (c->ims[c->ims_len - 1u] = p), c->ims_len - 1u;
}
static uint32_t push_po(EvalCtx *c, POParams p) {
    if (!grow_slot(c, (void **)&c->pos, &c->pos_cap, &c->pos_len, sizeof(POParams), false))
        return 0u;
    return (c->pos[c->pos_len - 1u] = p), c->pos_len - 1u;
}
static Val mk_vm_box(EvalCtx *c, Val pc, Val st, const Val r[16], Val mem) {
    if (!grow_slot(c, (void **)&c->vms, &c->vms_cap, &c->vms_len, sizeof(VMStateBox), true))
        return ZV;
    uint32_t vi = c->vms_len - 1u;
    uint32_t dm = dmask_cur(c) | val_dmask(c, pc) | val_dmask(c, st) | val_dmask(c, mem);
    for (uint32_t k = 0u; k < 16u; k++)
        dm |= val_dmask(c, r[k]);
    c->vms[vi].dmask = dm;
    c->vms[vi].pc = pc;
    c->vms[vi].status = st;
    c->vms[vi].mem = mem;
    safe_memcpy(c->vms[vi].r, r, 16u * sizeof(Val));
    return (Val){V_MK_VM_STATE, 0u, 0u, vi, 0ULL};
}
static uint32_t list_push(EvalCtx *c, bool is_env, uint32_t prev, Val val) {
    EnvNode **arr = is_env ? &c->envs : &c->spines;
    uint32_t *cap = is_env ? &c->envs_cap : &c->spines_cap,
             *len = is_env ? &c->envs_len : &c->spines_len;
    if (!grow_slot(c, (void **)arr, cap, len, sizeof(EnvNode), true))
        return 0u;
    uint32_t idx = *len - 1u;
    uint32_t dm = (prev ? (*arr)[prev].dmask : 0u) | val_dmask(c, val);
    (*arr)[idx] = (EnvNode){prev, prev ? (*arr)[prev].len + 1u : 1u, dm, val};
    return idx;
}
static Val env_get(EvalCtx *c, uint32_t e, uint32_t db) {
    for (uint32_t i = 0u; i < db && e; i++)
        e = c->envs[e].prev;
    return e ? c->envs[e].val : ZV;
}
static uint32_t ienv_push(EvalCtx *c, uint32_t prev, uint32_t iv) {
    if (!grow_slot(c, (void **)&c->ienvs, &c->ienvs_cap, &c->ienvs_len, sizeof(IEnvNode), true))
        return 0u;
    uint32_t idx = c->ienvs_len - 1u;
    uint32_t dm = (prev ? c->ienvs[prev].dmask : 0u) | dnf_dmask(c, iv);
    c->ienvs[idx] = (IEnvNode){prev, prev ? c->ienvs[prev].len + 1u : 1u, iv, dm};
    return idx;
}
static uint32_t ienv_get(const EvalCtx *c, uint32_t ie, uint32_t db) {
    for (uint32_t i = 0u; i < db && ie; i++)
        ie = c->ienvs[ie].prev;
    return ie ? c->ienvs[ie].iv : DNF_ZERO;
}

/* De Morgan Interval Algebra & Face Lattice (Canonical DNF <= 64 cubes) */
static bool cube_subsumes(Cube32 x, Cube32 y) { return (x.a & y.a) == x.a && (x.b & y.b) == x.b; }
static bool cube_lt(Cube32 x, Cube32 y) { return x.a != y.a ? (x.a < y.a) : (x.b < y.b); }
static uint32_t ctz32_pow2(uint32_t m) {
    uint32_t k = 0u;
    while (k < 31u && !((m >> k) & 1u))
        k++;
    return k;
}
static uint32_t dnf_intern(EvalCtx *c, const Cube32 *raw, uint32_t n) {
    if (!ctx_ok(c))
        return DNF_ZERO;
    Cube32 tmp[MAX_DNF_CLAUSES];
    uint32_t m = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        Cube32 cur = raw[i];
        bool sub = false;
        for (uint32_t j = 0u; j < m; j++) {
            if (cube_subsumes(tmp[j], cur)) {
                sub = true;
                break;
            }
        }
        if (sub)
            continue;
        uint32_t w = 0u;
        for (uint32_t j = 0u; j < m; j++)
            if (!cube_subsumes(cur, tmp[j]))
                tmp[w++] = tmp[j];
        m = w;
        if (m >= MAX_DNF_CLAUSES)
            return ctx_err(c, PH_BUDGET, 802u), DNF_ZERO;
        tmp[m++] = cur;
    }
    for (uint32_t i = 1u; i < m; i++) {
        Cube32 key = tmp[i];
        uint32_t j = i;
        while (j > 0u && cube_lt(key, tmp[j - 1u])) {
            tmp[j] = tmp[j - 1u];
            j--;
        }
        tmp[j] = key;
    }
    if (!m)
        return DNF_ZERO;
    if (m == 1u) {
        uint32_t a = tmp[0].a, b = tmp[0].b;
        if (!a && !b)
            return DNF_ONE;
        if (a && !b && !(a & (a - 1u)))
            return DNF_ATOM_BASE + ctz32_pow2(a);
        if (!a && b && !(b & (b - 1u)))
            return DNF_NATOM_BASE + ctz32_pow2(b);
    }
    if (!grow_slot(c, (void **)&c->dnfs, &c->dnfs_cap, &c->dnfs_len, sizeof(Dnf), false))
        return DNF_ZERO;
    uint32_t id = c->dnfs_len - 1u;
    c->dnfs[id].len = m;
    safe_memcpy(c->dnfs[id].c, tmp, (size_t)m * sizeof(Cube32));
    return id;
}
static bool dnf_eq(const EvalCtx *c, uint32_t a, uint32_t b) {
    if (a == b)
        return true;
    const Dnf *da = &c->dnfs[a], *db = &c->dnfs[b];
    if (da->len != db->len)
        return false;
    for (uint32_t i = 0u; i < da->len; i++)
        if (da->c[i].a != db->c[i].a || da->c[i].b != db->c[i].b)
            return false;
    return true;
}
static bool dnf_is_bot(const EvalCtx *c, uint32_t id) { return !c->dnfs[id].len; }
static bool dnf_is_top(const EvalCtx *c, uint32_t id) {
    return c->dnfs[id].len == 1u && !c->dnfs[id].c[0].a && !c->dnfs[id].c[0].b;
}
static uint32_t dnf_or(EvalCtx *c, uint32_t a, uint32_t b) {
    if (dnf_is_top(c, a) || dnf_is_top(c, b))
        return DNF_ONE;
    if (dnf_is_bot(c, a))
        return b;
    if (dnf_is_bot(c, b))
        return a;
    Cube32 buf[MAX_DNF_CLAUSES * 2u];
    uint32_t la = c->dnfs[a].len, lb = c->dnfs[b].len;
    safe_memcpy(buf, c->dnfs[a].c, (size_t)la * sizeof(Cube32));
    safe_memcpy(buf + la, c->dnfs[b].c, (size_t)lb * sizeof(Cube32));
    return dnf_intern(c, buf, la + lb);
}
static uint32_t dnf_and_gen(EvalCtx *c, uint32_t a, uint32_t b, bool drop_incons) {
    if (dnf_is_bot(c, a) || dnf_is_bot(c, b))
        return DNF_ZERO;
    if (dnf_is_top(c, a))
        return b;
    if (dnf_is_top(c, b))
        return a;
    Dnf da = c->dnfs[a], db = c->dnfs[b];
    Cube32 cur[MAX_DNF_CLAUSES];
    uint32_t m = 0u;
    for (uint32_t i = 0u; i < da.len && ctx_ok(c); i++) {
        for (uint32_t j = 0u; j < db.len && ctx_ok(c); j++) {
            uint32_t na = da.c[i].a | db.c[j].a, nb = da.c[i].b | db.c[j].b;
            if (drop_incons && (na & nb))
                continue;
            Cube32 cc = {na, nb};
            bool sub = false;
            for (uint32_t k = 0u; k < m; k++)
                if (cube_subsumes(cur[k], cc)) {
                    sub = true;
                    break;
                }
            if (sub)
                continue;
            uint32_t w = 0u;
            for (uint32_t k = 0u; k < m; k++)
                if (!cube_subsumes(cc, cur[k]))
                    cur[w++] = cur[k];
            m = w;
            if (m >= MAX_DNF_CLAUSES)
                return ctx_err(c, PH_BUDGET, 802u), DNF_ZERO;
            cur[m++] = cc;
        }
    }
    return dnf_intern(c, cur, m);
}
static uint32_t iv_max(EvalCtx *c, uint32_t a, uint32_t b) { return dnf_or(c, a, b); }
static uint32_t iv_min(EvalCtx *c, uint32_t a, uint32_t b) { return dnf_and_gen(c, a, b, false); }
static uint32_t iv_rev(EvalCtx *c, uint32_t a) {
    if (dnf_is_bot(c, a))
        return DNF_ONE;
    if (dnf_is_top(c, a))
        return DNF_ZERO;
    Dnf da = c->dnfs[a];
    uint32_t acc = DNF_ONE;
    for (uint32_t i = 0u; i < da.len && ctx_ok(c); i++) {
        Cube32 lits[MAX_DNF_CLAUSES];
        uint32_t nl = 0u;
        for (uint32_t k = 0u; k < MAX_ICTX_LEN; k++) {
            if ((da.c[i].a >> k) & 1u)
                lits[nl++] = (Cube32){0u, 1u << k};
            if ((da.c[i].b >> k) & 1u)
                lits[nl++] = (Cube32){1u << k, 0u};
        }
        acc = iv_min(c, acc, dnf_intern(c, lits, nl));
    }
    return acc;
}
static uint32_t face_eq1(EvalCtx *c, uint32_t r) {
    Dnf dr = c->dnfs[r];
    Cube32 out[MAX_DNF_CLAUSES];
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < dr.len; i++) {
        if (!(dr.c[i].a & dr.c[i].b))
            out[n++] = (Cube32){dr.c[i].b, dr.c[i].a};
    }
    return dnf_intern(c, out, n);
}
static uint32_t face_eq0(EvalCtx *c, uint32_t r) { return face_eq1(c, iv_rev(c, r)); }
static uint32_t face_or(EvalCtx *c, uint32_t a, uint32_t b) { return dnf_or(c, a, b); }
static uint32_t face_and(EvalCtx *c, uint32_t a, uint32_t b) { return dnf_and_gen(c, a, b, true); }
static uint32_t face_forall_dim(EvalCtx *c, uint32_t f, uint32_t dim_lvl) {
    if (dim_lvl >= MAX_ICTX_LEN)
        return f;
    Dnf df = c->dnfs[f];
    Cube32 out[MAX_DNF_CLAUSES];
    uint32_t n = 0u, bit = 1u << dim_lvl;
    for (uint32_t i = 0u; i < df.len; i++)
        if (!((df.c[i].a | df.c[i].b) & bit))
            out[n++] = df.c[i];
    return dnf_intern(c, out, n);
}
static ISub isub_id(uint32_t len) {
    ISub s;
    s.len = len;
    s.changed = 0u;
    for (uint32_t k = 0u; k < MAX_ICTX_LEN; k++)
        s.map[k] = DNF_ATOM_BASE + k;
    return s;
}
static ISub isub_from_cube(uint32_t len, Cube32 fc) {
    ISub s = isub_id(len);
    s.changed = fc.a | fc.b;
    for (uint32_t k = 0u; k < MAX_ICTX_LEN; k++) {
        if ((fc.a >> k) & 1u)
            s.map[k] = DNF_ZERO;
        else if ((fc.b >> k) & 1u)
            s.map[k] = DNF_ONE;
    }
    return s;
}
static bool isub_is_id(const ISub *s) { return !s->changed; }
static uint32_t iv_act(EvalCtx *c, uint32_t r, const ISub *s) {
    if (dnf_is_bot(c, r) || dnf_is_top(c, r) || isub_is_id(s))
        return r;
    Dnf dr = c->dnfs[r];
    uint32_t acc = DNF_ZERO;
    for (uint32_t i = 0u; i < dr.len && ctx_ok(c); i++) {
        uint32_t term = DNF_ONE;
        for (uint32_t k = 0u; k < MAX_ICTX_LEN && ctx_ok(c); k++) {
            if ((dr.c[i].a >> k) & 1u)
                term = iv_min(c, term, s->map[k]);
            if ((dr.c[i].b >> k) & 1u)
                term = iv_min(c, term, iv_rev(c, s->map[k]));
        }
        acc = iv_max(c, acc, term);
    }
    return acc;
}
static uint32_t face_act(EvalCtx *c, uint32_t f, const ISub *s) {
    if (dnf_is_bot(c, f) || dnf_is_top(c, f) || isub_is_id(s))
        return f;
    Dnf df = c->dnfs[f];
    uint32_t acc = DNF_ZERO;
    for (uint32_t i = 0u; i < df.len && ctx_ok(c); i++) {
        uint32_t term = DNF_ONE;
        for (uint32_t k = 0u; k < MAX_ICTX_LEN && ctx_ok(c); k++) {
            if ((df.c[i].a >> k) & 1u)
                term = face_and(c, term, face_eq0(c, s->map[k]));
            if ((df.c[i].b >> k) & 1u)
                term = face_and(c, term, face_eq1(c, s->map[k]));
        }
        acc = face_or(c, acc, term);
    }
    return acc;
}

/* Canonical Level NF */
static bool lvl_eq(const EvalCtx *c, Level a, Level b) {
    if (a.c_eff != b.c_eff || a.k != b.k)
        return false;
    for (uint16_t i = 0u; i < a.k; i++)
        if (c->eterm[a.terms_off + i].param != c->eterm[b.terms_off + i].param ||
            c->eterm[a.terms_off + i].off != c->eterm[b.terms_off + i].off)
            return false;
    return true;
}
static uint32_t ladd_u(EvalCtx *c, uint32_t x, uint32_t d) {
    return (d > LEVEL_MAX || x > LEVEL_MAX - d) ? (ctx_err(c, PH_INFER, 601u), 0u) : (x + d);
}
static Level lvl_add(EvalCtx *c, Level sub, uint32_t d) {
    if (!ctx_ok(c) || !d)
        return sub;
    if (!sub.k)
        return (Level){ladd_u(c, sub.c_eff, d), 0u, 0u, 0u};
    uint32_t off = c->eterm_len, ce = sub.c_eff ? ladd_u(c, sub.c_eff, d) : 0u;
    if (!ctx_ok(c) || !vec_grow((void **)&c->eterm, &c->eterm_cap, off + sub.k, sizeof(LevelTerm)))
        return ctx_err(c, PH_IO, 105u), L0;
    for (uint16_t i = 0u; i < sub.k && ctx_ok(c); i++) {
        LevelTerm t = c->eterm[sub.terms_off + i];
        t.off = ladd_u(c, t.off, d);
        c->eterm[off + i] = t;
    }
    return (c->eterm_len = off + sub.k), (Level){ce, off, sub.k, 0u};
}
static Level lvl_max(EvalCtx *c, Level a, Level b) {
    if (!ctx_ok(c))
        return L0;
    uint32_t off = c->eterm_len, mo = 0u, ce = a.c_eff > b.c_eff ? a.c_eff : b.c_eff;
    if (!vec_grow((void **)&c->eterm, &c->eterm_cap, off + a.k + b.k, sizeof(LevelTerm)))
        return ctx_err(c, PH_IO, 105u), L0;
    uint16_t i = 0u, j = 0u, n = 0u;
    while (i < a.k || j < b.k) {
        LevelTerm t;
        if (j >= b.k ||
            (i < a.k && c->eterm[a.terms_off + i].param < c->eterm[b.terms_off + j].param))
            t = c->eterm[a.terms_off + i++];
        else if (i >= a.k || c->eterm[b.terms_off + j].param < c->eterm[a.terms_off + i].param)
            t = c->eterm[b.terms_off + j++];
        else {
            t = c->eterm[a.terms_off + i++];
            uint32_t o2 = c->eterm[b.terms_off + j++].off;
            if (o2 > t.off)
                t.off = o2;
        }
        if (t.off > mo)
            mo = t.off;
        c->eterm[off + n++] = t;
    }
    return (c->eterm_len = off + n), (Level){(n && ce <= mo) ? 0u : ce, off, n, 0u};
}
static Level lvl_subst_g(EvalCtx *c, Level l, const LevelTerm *src, LevelList env) {
    Level acc = {l.c_eff, 0u, 0u, 0u};
    for (uint16_t i = 0u; i < l.k && ctx_ok(c); i++) {
        LevelTerm t = src[l.terms_off + i];
        if (t.param >= env.len)
            return ctx_err(c, PH_INFER, 601u), L0;
        acc = lvl_max(c, acc, lvl_add(c, c->elvl[env.off + t.param], t.off));
    }
    return acc;
}
static Level lvl_sw(EvalCtx *c, uint32_t i, LevelList e) {
    return lvl_subst_g(c, c->slab->wire_levels[i], c->slab->wire_terms, e);
}
static Level lvl_siw(EvalCtx *c, uint32_t i, LevelList e) {
    return lvl_subst_g(c, c->slab->iw_meta_lvls[i], c->slab->iw_meta_terms, e);
}
static bool save_iw_lvl(EvalCtx *c, uint32_t mi, Level l) {
    Slab *s = c->slab;
    if (s->iw_meta_valid[mi])
        return true;
    uint32_t to = s->iw_meta_terms_len;
    if (l.k) {
        if (!vec_grow((void **)&s->iw_meta_terms, &s->iw_meta_terms_cap, to + l.k,
                      sizeof(LevelTerm)))
            return ctx_err(c, PH_IO, 105u);
        safe_memcpy(s->iw_meta_terms + to, c->eterm + l.terms_off, (size_t)l.k * sizeof(LevelTerm));
        s->iw_meta_terms_len = to + l.k;
    }
    return (l.terms_off = to), (s->iw_meta_lvls[mi] = l), (s->iw_meta_valid[mi] = 1u), true;
}
static LevelList make_id_levels(EvalCtx *c, uint16_t ar) {
    LevelList ll = {c->elvl_len, ar, 0u};
    if (!ar)
        return ll;
    if (!vec_grow((void **)&c->elvl, &c->elvl_cap, ll.off + ar, sizeof(Level)) ||
        !vec_grow((void **)&c->eterm, &c->eterm_cap, c->eterm_len + ar, sizeof(LevelTerm)))
        return ctx_err(c, PH_IO, 105u), (LevelList){0u, 0u, 0u};
    for (uint16_t i = 0u; i < ar; i++) {
        uint32_t ti = c->eterm_len++;
        c->eterm[ti] = (LevelTerm){i, 0u, 0u};
        c->elvl[ll.off + i] = (Level){0u, ti, 1u, 0u};
    }
    return (c->elvl_len = ll.off + ar), ll;
}

/* Portable 64-bit unsigned ALU & WordSlice pool */
static uint64_t alu_lit(uint8_t op, uint64_t x, uint64_t y, uint64_t z) {
    uint64_t c = z & 1ULL, rl = 0ULL, rh = 0ULL;
    if (op == OP_W64_MUL_LO || op == OP_W64_MUL_HI) {
        uint64_t M = 0xFFFFFFFFULL, p00 = (x & M) * (y & M), p01 = (x & M) * (y >> 32),
                 p10 = (x >> 32) * (y & M), m = (p00 >> 32) + (p01 & M) + (p10 & M);
        return op == OP_W64_MUL_LO
                   ? ((p00 & M) | (m << 32))
                   : ((x >> 32) * (y >> 32) + (p01 >> 32) + (p10 >> 32) + (m >> 32));
    }
    if (op == OP_W64_CLMUL_LO || op == OP_W64_CLMUL_HI) {
        for (uint32_t i = 0u; i < 64u; i++)
            if ((y >> i) & 1ULL) {
                rl ^= (x << i);
                rh ^= i ? (x >> (64u - i)) : 0ULL;
            }
        return op == OP_W64_CLMUL_LO ? rl : rh;
    }
    if (op == OP_W64_CLZ) {
        if (!x)
            return 64ULL;
        for (uint32_t s = 32u; s; s >>= 1)
            if (!(x >> (64u - s))) {
                rl += s;
                x <<= s;
            }
        return rl;
    }
    return op == OP_W64_ADD_LO     ? (x + y + c)
           : op == OP_W64_ADD_COUT ? (uint64_t)((x + y < x) | (x + y + c < x + y))
           : op == OP_W64_SUB_LO   ? (x - y - c)
           : op == OP_W64_SUB_BOUT ? (uint64_t)(x < y || (c && x == y))
           : op == OP_W64_SHL      ? (y >= 64ULL ? 0ULL : (x << (uint32_t)y))
           : op == OP_W64_SHR      ? (y >= 64ULL ? 0ULL : (x >> (uint32_t)y))
           : op == OP_W64_AND      ? (x & y)
           : op == OP_W64_OR       ? (x | y)
           : op == OP_W64_XOR      ? (x ^ y)
           : op == OP_W64_CMOV     ? (x ? y : z)
           : op == OP_W64_EQ       ? (uint64_t)(x == y)
           : op == OP_W64_LT
               ? (uint64_t)(x < y)
               : (uint64_t)(op == OP_W64_BIT && y < 64ULL && (((x >> (uint32_t)y) & 1ULL) == 1ULL));
}
static uint64_t slice_at(const EvalCtx *c, Val sv, uint32_t i) {
    return !sv.aux ? rd_u64(c->slab->word_slice_bytes + ((size_t)sv.data + (size_t)i) * 8u)
                   : c->dyn_words[(uint32_t)sv.data + i];
}
static bool slice_alloc(EvalCtx *c, uint32_t wlen, uint32_t *out) {
    if (!ctx_ok(c))
        return false;
    if ((uint64_t)c->live_slice_words + wlen > (uint64_t)MAX_LIVE_SLICE_WORDS)
        return ctx_err(c, PH_BUDGET, 804u);
    c->live_slice_words += wlen;
    uint32_t off = c->dyn_words_len;
    if (wlen) {
        if (!vec_grow((void **)&c->dyn_words, &c->dyn_words_cap, off + wlen, sizeof(uint64_t)))
            return ctx_err(c, PH_IO, 105u);
        c->dyn_words_len = off + wlen;
    }
    return (*out = off), true;
}
static const uint64_t VM_MASK[21] = {
    0x0000003FFFFFFFFFULL, 0x0000003FFFFFFFFFULL, 0x000003FFFFFFFFFFULL, 0x000003FFFFFFFFFFULL,
    0x003C3FFFFFFFFFFFULL, 0x003C03FFFFFFFFFFULL, 0x003C03FFFFFFFFFFULL, 0x003C03FFFFFFFFFFULL,
    0x003C03FFFFFFFFFFULL, 0x003C03FFFFFFFFFFULL, 0x003C003FFFFFFFFFULL, 0x003C03FFFFFFFFFFULL,
    0x003C03FFFFFFFFFFULL, 0x003C3FFFFFFFFFFFULL, 0x003C3FFFFFFFFFFFULL, 0x03FC03FFFFFFFFFFULL,
    0x003FFFFFFFFFFFFFULL, 0x003FFFFFFFFFFFFFULL, 0x003FFFC000000000ULL, 0x03FC3FC000000000ULL,
    0x03FFFFFFFFFFFFFFULL};
static const uint8_t VM_ALU[13] = {OP_W64_ADD_LO, OP_W64_SUB_LO, OP_W64_MUL_LO, OP_W64_CLMUL_LO,
                                   OP_W64_CLZ,    OP_W64_SHL,    OP_W64_SHR,    OP_W64_AND,
                                   OP_W64_OR,     OP_W64_XOR,    OP_W64_CMOV,   OP_W64_EQ,
                                   OP_W64_LT};

/* Forward declarations */
static Val eval_ref(EvalCtx *c, uint32_t venv, uint32_t ienv, LevelList lvls, uint32_t fid,
                    uint32_t raw);
static Val eval_node(EvalCtx *c, uint32_t venv, uint32_t ienv, LevelList lvls, uint32_t fid,
                     uint32_t ni);
static Val infer_ref(EvalCtx *c, const InferEnv *e, uint32_t raw);
static Val whnf(EvalCtx *c, Val v);
static Val apply_val(EvalCtx *c, Val fn, Val arg);
static Val apply_clo(EvalCtx *c, Clos cl, Val arg);
static Val apply_iclo(EvalCtx *c, uint32_t ic_id, uint32_t r_iv);
static Val act_val(EvalCtx *c, Val v, const ISub *s);
static uint32_t act_iclo(EvalCtx *c, uint32_t ic_id, const ISub *s);
static uint32_t act_im_params(EvalCtx *c, uint32_t im, const ISub *s);
static Clos act_clo(EvalCtx *c, Clos cl, const ISub *s);
static Val do_elim(EvalCtx *c, uint8_t op, uint8_t aux, const Val a[6]);
static Val do_iw_map_ih(EvalCtx *c, uint32_t iw, Val P, Level w, Val st, Val r, Val n, Val cf);
static Val do_iw_map_inf(EvalCtx *c, uint32_t iw, Val P, Level w, Val st, Val iv, Val av, Val hi,
                         Val ci);
static Val do_iw_rec(EvalCtx *c, Val P, Level w, Val step, Val wv);
static Val ax_res_ty(EvalCtx *c, uint8_t op, const Val v[5]);
static Val do_alu(EvalCtx *c, uint8_t op, Val a, Val b, Val d);
static Val do_slice(EvalCtx *c, uint8_t op, Val a, Val b, Val d);
static Val do_silvm(EvalCtx *c, Val prog, Val inp, Val st, bool is_exec, Val gas);
static Val do_sys(EvalCtx *c, Val ty, uint8_t cnt, const uint32_t phi[MAX_SYS_BRANCHES],
                  const uint32_t th[MAX_SYS_BRANCHES]);
static Val do_papp(EvalCtx *c, Val p, uint32_t r_iv);
static Val do_transp(EvalCtx *c, uint32_t a_iclo, uint32_t phi, Val u0);
static Val do_hcomp(EvalCtx *c, Val ty, uint32_t phi, uint32_t u_iclo, Val u0);
static Val do_comp(EvalCtx *c, uint32_t a_iclo, uint32_t phi_c, uint32_t phi_s, uint32_t u_iclo,
                   Val u0);
static Val do_hfill(EvalCtx *c, Val ty, uint32_t phi, uint32_t u_iclo, Val u0, uint32_t r_iv);
static Val do_glue_ty(EvalCtx *c, Val A, uint32_t phi, uint32_t t_th, uint32_t e_th);
static Val do_glue_intro(EvalCtx *c, Val A, uint32_t phi, uint32_t t_th, uint32_t e_th,
                         uint32_t tv_th, Val a);
static Val do_unglue(EvalCtx *c, Val g);
static Val do_id_box(EvalCtx *c, Val A, Val a, Val b, uint32_t phi, Val p);
static Val do_id_unbox(EvalCtx *c, Val q);
static Val do_po_push(EvalCtx *c, Val pty, Val cv, uint32_t r_iv);
static Val do_po_rec(EvalCtx *c, Val P, Val fl, Val fr, Val fp, Val x);
static Val do_qeq(EvalCtx *c, Val qty, Val a, Val b, Val rel, uint32_t r_iv);
static Val do_qtrunc(EvalCtx *c, Val qty, Val x, Val y, Val p, Val q, uint32_t r_iv, uint32_t s_iv);
static Val do_setquot_rec(EvalCtx *c, Val P, Val is_set_P, Val f, Val feq, Val x);
static Val do_tsquash(EvalCtx *c, Val tty, Val x, Val y, uint32_t r_iv);
static Val do_proptrunc_rec(EvalCtx *c, Val P, Val is_prop_P, Val f, Val x);
static Val do_im_head(EvalCtx *c, Val x);
static Val do_im_tail(EvalCtx *c, Val x);
static Val do_im_bisim_at(EvalCtx *c, Val mty, Val rel, Val bh, Val bt, Val x, Val y, Val rxy,
                          uint32_t k_iv);
static bool conv(EvalCtx *c, uint32_t cl, uint32_t icl, Val ty, Val v1, Val v2);
static bool conv_under_face(EvalCtx *c, uint32_t cl, uint32_t icl, uint32_t phi, Val ty, Val v1,
                            Val v2);

static Val app2(EvalCtx *c, Val f, Val a, Val b) { return apply_val(c, apply_val(c, f, a), b); }
static Val app3(EvalCtx *c, Val f, Val a, Val b, Val d) {
    return apply_val(c, app2(c, f, a, b), d);
}
static Val app4(EvalCtx *c, Val f, Val a, Val b, Val d, Val e) {
    return apply_val(c, app3(c, f, a, b, d), e);
}
static Val app5(EvalCtx *c, Val f, Val a, Val b, Val d, Val e, Val g) {
    return apply_val(c, app4(c, f, a, b, d, e), g);
}
static Val do_e1(EvalCtx *c, uint8_t o, uint8_t x, Val a) { return do_elim(c, o, x, (Val[6]){a}); }
static Val bool_ite(EvalCtx *c, Val ty, Val bf, Val bt, Val b) {
    return do_elim(c, OP_BOOL_REC, 0, (Val[6]){BI(BI_CONST, 0u, L0, ty, ZV, ZV), bf, bt, b});
}
static Val bool_to_w64(EvalCtx *c, Val b) { return bool_ite(c, VI(V_WORD64), W64(0), W64(1), b); }
static Val mk_unit_at(EvalCtx *c, uint8_t st, Level u, bool intro) {
    Val A = st == STAGE_F ? VI(V_UNIT) : mk_bx(c, V_EQS, 0u, VI(V_UNIT), VI(V_TT), VI(V_TT));
    Val x = st == STAGE_F ? VI(V_TT) : mk_bx(c, V_REFL_S, 0u, VI(V_UNIT), VI(V_TT), ZV);
    return box_v(c, intro ? V_LIFT_INTRO : V_LIFT,
                 (VBox){.l0 = L0, .l1 = u, .v = {A, intro ? x : ZV}});
}
static Val mk_ihinf_pi(EvalCtx *c, uint32_t iw, Val P, Val iv, Val av, Val ci) {
    Clos cl = {CLO_IHINF_BODY,     0u, 0u, 0u, iw, 0u, 0u, 0u, 0u, 0u, {0u, 0u, 0u}, L0,
               {P, iv, av, ci, ZV}};
    return mk_clo(c, V_PI, app2(c, IW(iw).B, iv, av), cl);
}
static bool chk_lu(EvalCtx *c, Level u) { return (void)lvl_add(c, u, 1u), ctx_ok(c); }

/* Canonical HoTT fibrant type formers (Path, isContr, Fiber, isEquiv, Equiv, isProp, isSet) */
static Val mk_path(EvalCtx *c, uint32_t a_iclo, Val a0, Val a1) {
    return mk_bx(c, V_PATH, a_iclo, a0, a1, ZV);
}
static Val mk_path_const(EvalCtx *c, Val A, Val a0, Val a1) {
    return mk_path(c, mk_iclo_const(c, A), a0, a1);
}
static Val mk_plam(EvalCtx *c, uint32_t a_iclo, uint32_t b_iclo) {
    return box_v(c, V_PLAM, (VBox){.u32 = a_iclo, .u32b = b_iclo});
}
static Val mk_refl_path(EvalCtx *c, Val A, Val a) {
    return mk_plam(c, mk_iclo_const(c, A), mk_iclo_const(c, a));
}
static Val mk_is_contr(EvalCtx *c, Val X) {
    return mk_clo(c, V_SIGMA, X, (Clos){.kind = CLO_IS_CONTR_COD, .v = {X}});
}
static Val mk_fiber(EvalCtx *c, Val T, Val A, Val f, Val a) {
    return mk_clo(c, V_SIGMA, T, (Clos){.kind = CLO_FIBER_COD, .v = {A, f, a}});
}
static Val mk_is_equiv(EvalCtx *c, Val T, Val A, Val f) {
    return mk_pi_k(c, A, CLO_IS_EQUIV_COD, 0u, 0u, L0, T, A, f);
}
static Val mk_equiv(EvalCtx *c, Val T, Val A) {
    return mk_clo(c, V_SIGMA, mk_arr(c, T, A), (Clos){.kind = CLO_EQUIV_COD, .v = {T, A}});
}
static Val mk_id_equiv(EvalCtx *c, Val X) {
    return mk_bx(c, V_PAIR, 0u, BI(BI_ID, 0u, L0, X, ZV, ZV), BI(BI_IDEQUIV_SND, 0u, L0, X, ZV, ZV),
                 ZV);
}
static Val mk_is_prop(EvalCtx *c, Val X) {
    return mk_pi_k(c, X, CLO_IS_PROP1, 0u, 0u, L0, X, ZV, ZV);
}
static Val mk_is_set(EvalCtx *c, Val X) {
    return mk_pi_k(c, X, CLO_IS_SET1, 0u, 0u, L0, X, ZV, ZV);
}
static uint32_t mk_sys_iclo(EvalCtx *c, Val ty, uint8_t cnt, const uint32_t sf[4],
                            const uint32_t sic[4]) {
    IClos ic = {.kind = ICLO_SYS, .aux = cnt, .v = {ty}};
    for (uint8_t k = 0u; k < cnt && k < 4u; k++) {
        ic.sf[k] = sf[k];
        ic.sic[k] = sic[k];
    }
    return push_iclo(c, ic);
}

/* Hybrid IW children & IH type formers */
static Val iw_chfin_at(EvalCtx *c, uint32_t iw, Val r, Val n) {
    Val wn = whnf(c, n);
    if (!ctx_ok(c))
        return ZV;
    uint8_t st = IW(iw).stage;
    Level uw = IW(iw).u_W;
    if (wn.tag == V_ZERO)
        return mk_unit_at(c, st, uw, false);
    if (wn.tag == V_SUCC) {
        Val m = BX(wn).v[0];
        return mk_clo(c, V_SIGMA, MKIW(iw, apply_val(c, r, m)),
                      (Clos){.kind = CLO_CONST, .v = {iw_chfin_at(c, iw, r, m)}});
    }
    if (wn.tag == V_NEUTRAL && chk_lu(c, uw)) {
        Val sw = SORT(st, uw);
        uint32_t nn = BX(wn).u32;
        return MK_N3(sw, N_NAT_REC, nn, BI(BI_CONST, 0u, L0, sw, ZV, ZV),
                     mk_unit_at(c, st, uw, false), BI(BI_CHFIN_STEP, iw, L0, r, ZV, ZV));
    }
    return ctx_ok(c) ? (ctx_err(c, PH_INFER, 606u), ZV) : ZV;
}
static Val iw_chfin(EvalCtx *c, uint32_t iw, Val iv, Val av) {
    IWParams ip = IW(iw);
    return iw_chfin_at(c, iw, app2(c, ip.r_fin, iv, av), app2(c, ip.k_fin, iv, av));
}
static Val iw_chinf_m(EvalCtx *c, uint32_t iw, Val iv, Val av, Val b0) {
    Val wb = whnf(c, b0);
    if (!ctx_ok(c))
        return ZV;
    IWParams ip = IW(iw);
    if (wb.tag == V_FALSE)
        return mk_unit_at(c, ip.stage, ip.u_W, false);
    Val tb = mk_pi_k(c, app2(c, ip.B, iv, av), CLO_IW_RINF, 0u, iw, L0, iv, av, ZV);
    if (wb.tag == V_TRUE)
        return tb;
    if (wb.tag == V_NEUTRAL && chk_lu(c, ip.u_W)) {
        Val sw = SORT(ip.stage, ip.u_W);
        uint32_t nb = BX(wb).u32;
        return MK_N3(sw, N_BOOL_REC, nb, BI(BI_CONST, 0u, L0, sw, ZV, ZV),
                     mk_unit_at(c, ip.stage, ip.u_W, false), tb);
    }
    return ctx_ok(c) ? (ctx_err(c, PH_INFER, 606u), ZV) : ZV;
}
static Val iw_chinf(EvalCtx *c, uint32_t iw, Val iv, Val av) {
    return iw_chinf_m(c, iw, iv, av, app2(c, IW(iw).has_inf, iv, av));
}
static Val iw_ihfin_at(EvalCtx *c, uint32_t iw, Val P, Level w, Val r, Val n, Val cf) {
    Val wn = whnf(c, n);
    if (!ctx_ok(c))
        return ZV;
    uint8_t st = IW(iw).stage;
    if (wn.tag == V_ZERO)
        return mk_unit_at(c, st, w, false);
    if (wn.tag == V_SUCC) {
        Val m = BX(wn).v[0], r2 = iw_ihfin_at(c, iw, P, w, r, m, do_e1(c, OP_SND, 0, cf));
        return mk_clo(c, V_SIGMA, app2(c, P, apply_val(c, r, m), do_e1(c, OP_FST, 0, cf)),
                      (Clos){.kind = CLO_CONST, .v = {r2}});
    }
    if (wn.tag == V_NEUTRAL && chk_lu(c, w)) {
        Val fty = mk_arr(c, iw_chfin_at(c, iw, r, wn), SORT(st, w));
        uint32_t nn = BX(wn).u32;
        return apply_val(c,
                         MK_N3(fty, N_NAT_REC, nn, BI(BI_IHFIN_MOTIVE, iw, w, r, ZV, ZV),
                               BI(BI_CONST, 0u, L0, mk_unit_at(c, st, w, false), ZV, ZV),
                               BI(BI_IHFIN_STEP, 0u, L0, P, r, ZV)),
                         cf);
    }
    return ctx_ok(c) ? (ctx_err(c, PH_INFER, 606u), ZV) : ZV;
}
static Val iw_ihinf(EvalCtx *c, uint32_t iw, Val P, Level w, Val iv, Val av, Val ci) {
    Val wh = whnf(c, app2(c, IW(iw).has_inf, iv, av));
    Level wi = lvl_max(c, IW(iw).u_B, w);
    if (!ctx_ok(c))
        return ZV;
    uint8_t st = IW(iw).stage;
    if (wh.tag == V_FALSE)
        return mk_unit_at(c, st, wi, false);
    if (wh.tag == V_TRUE)
        return mk_ihinf_pi(c, iw, P, iv, av, ci);
    if (wh.tag == V_NEUTRAL && chk_lu(c, wi)) {
        Val fty = mk_arr(c, iw_chinf_m(c, iw, iv, av, wh), SORT(st, wi));
        uint32_t nh = BX(wh).u32;
        return apply_val(c,
                         MK_N3(fty, N_BOOL_REC, nh, BI(BI_IHINF_MOTIVE, iw, wi, iv, av, ZV),
                               BI(BI_CONST, 0u, L0, mk_unit_at(c, st, wi, false), ZV, ZV),
                               BI(BI_IHINF_TRUE, iw, L0, P, iv, av)),
                         ci);
    }
    return ctx_ok(c) ? (ctx_err(c, PH_INFER, 606u), ZV) : ZV;
}

static Val unfold_def(EvalCtx *c, Val v) {
    if (!ctx_ok(c))
        return ZV;
    if (c->nbe_steps >= MAX_NBE_STEPS)
        return ctx_err(c, PH_BUDGET, 801u), ZV;
    c->nbe_steps++;
    uint32_t ii = BX(v).u32, sp = (uint32_t)v.data;
    Val cur = eval_node(c, 0u, 0u, BX(v).lvls, ii, c->slab->imports[ii].body_root);
    if (!ctx_ok(c) || !sp)
        return cur;
    uint32_t sl = c->spines[sp].len;
    Val *args = (Val *)malloc((size_t)sl * sizeof(Val));
    if (!args)
        return ctx_err(c, PH_IO, 105u), ZV;
    for (uint32_t k = sl, w = sp; k; k--, w = c->spines[w].prev)
        args[k - 1u] = c->spines[w].val;
    for (uint32_t k = 0u; k < sl && ctx_ok(c); k++)
        cur = apply_val(c, cur, args[k]);
    free(args);
    return cur;
}
static Val whnf(EvalCtx *c, Val v) {
    if (!ctx_ok(c))
        return ZV;
    if (c->stack_depth >= MAX_STACK_DEPTH)
        return ctx_err(c, PH_BUDGET, 803u), ZV;
    c->stack_depth++;
    while (ctx_ok(c) && v.tag == V_DEF_LAZY)
        v = unfold_def(c, v);
    leave_st(c);
    return v;
}

static Val apply_clo(EvalCtx *c, Clos cl, Val arg) {
    if (!enter_step(c))
        return ZV;
    Val res = ZV, B = VI(V_BOOL);
    uint8_t k = cl.kind;
    if (k == CLO_AST) {
        uint32_t nv = list_push(c, true, cl.val_env, arg);
        if (ctx_ok(c))
            res = eval_ref(c, nv, cl.ienv, cl.env_levels, cl.frame_id, cl.node_idx);
    } else if (k == CLO_LAM_COD) {
        uint32_t nt = list_push(c, true, cl.ty_env, cl.v[0]),
                 nv = list_push(c, true, cl.val_env, arg);
        uint32_t run_il = c->ictx_len > cl.ictx_len ? c->ictx_len : cl.ictx_len;
        InferEnv ie = {nt,           nv,           nt ? c->envs[nt].len : 0u,
                       cl.ienv,      run_il,       cl.frame_id,
                       cl.under_bot, cl.env_levels};
        uint32_t old_il = c->ictx_len;
        c->ictx_len = run_il;
        if (ctx_ok(c))
            res = infer_ref(c, &ie, cl.node_idx);
        c->ictx_len = old_il;
    } else if (k == CLO_CONST)
        res = cl.v[0];
    else if (k == CLO_NAT_STEP)
        res = mk_arr(c, apply_val(c, cl.v[0], arg),
                     apply_val(c, cl.v[0], mk_bx(c, V_SUCC, 0u, arg, ZV, ZV)));
    else if (k == CLO_ID_MOTIVE)
        res = mk_arr(c, mk_bx(c, cl.aux, 0u, cl.v[0], cl.v[1], arg), cl.v[2]);
    else if (k == CLO_BINREC_STEP)
        res = mk_arr(c, mk_bx(c, V_IDF, 0u, B, do_alu(c, OP_W64_EQ, arg, W64(0), ZV), VI(V_FALSE)),
                     mk_arr(c, apply_val(c, cl.v[0], do_alu(c, OP_W64_SHR, arg, W64(1), ZV)),
                            apply_val(c, cl.v[0], arg)));
    else if (k == CLO_W64_EXT)
        res = mk_arr(c, mk_bx(c, V_IDF, 0u, B, do_alu(c, OP_W64_LT, arg, W64(64), ZV), VI(V_TRUE)),
                     mk_bx(c, V_IDF, 0u, B, do_alu(c, OP_W64_BIT, cl.v[0], arg, ZV),
                           do_alu(c, OP_W64_BIT, cl.v[1], arg, ZV)));
    else if (k >= CLO_IW_FAM1 && k <= CLO_IW_STEP) {
        uint32_t iw = cl.frame_id;
        IWParams ip = IW(iw);
        if (k == CLO_IW_FAM1) {
            Val Ai = apply_val(c, ip.A, arg);
            Val r = cl.aux == 0u   ? VI(V_NAT)
                    : cl.aux == 1u ? mk_arr(c, VI(V_NAT), ip.I)
                    : cl.aux == 2u ? B
                                   : S0;
            res = cl.aux == 4u ? mk_pi_k(c, Ai, CLO_IW_RINF_TY, 0u, iw, L0, arg, ZV, ZV)
                               : mk_arr(c, Ai, r);
        } else if (k == CLO_IW_RINF_TY)
            res = mk_arr(c, app2(c, ip.B, cl.v[0], arg), ip.I);
        else if (k == CLO_IW_RINF)
            res = MKIW(iw, app3(c, ip.r_inf, cl.v[0], cl.v[1], arg));
        else if (k == CLO_IW_MOTIVE)
            res = mk_arr(c, MKIW(iw, arg), SORT(ip.stage, L0));
        else if (k == CLO_IHINF_BODY)
            res = app2(c, cl.v[0], app3(c, ip.r_inf, cl.v[1], cl.v[2], arg),
                       apply_val(c, cl.v[3], arg));
        else {
            Clos nc = cl;
            nc.aux++;
            if (cl.aux < 4u) {
                nc.v[cl.aux + 1u] = arg;
                Val dom =
                    cl.aux == 0u   ? apply_val(c, ip.A, arg)
                    : cl.aux == 1u ? iw_chfin(c, iw, cl.v[1], arg)
                    : cl.aux == 2u
                        ? iw_chinf(c, iw, cl.v[1], cl.v[2])
                        : iw_ihfin_at(c, iw, cl.v[0], cl.l0, app2(c, ip.r_fin, cl.v[1], cl.v[2]),
                                      app2(c, ip.k_fin, cl.v[1], cl.v[2]), cl.v[3]);
                res = mk_clo(c, V_PI, dom, nc);
            } else {
                Val sup =
                    box_v(c, V_SUP, (VBox){.u32 = iw, .v = {cl.v[1], cl.v[2], cl.v[3], cl.v[4]}});
                res = mk_arr(c, iw_ihinf(c, iw, cl.v[0], cl.l0, cl.v[1], cl.v[2], cl.v[4]),
                             app2(c, cl.v[0], cl.v[1], sup));
            }
        }
    } else if (k == CLO_IS_CONTR_COD)
        res = mk_pi_k(c, cl.v[0], CLO_CONST_PATH, 0u, 0u, L0, cl.v[0], arg, ZV);
    else if (k == CLO_CONST_PATH)
        res = mk_path_const(c, cl.v[0], cl.v[1], arg);
    else if (k == CLO_FIBER_COD)
        res = mk_path_const(c, cl.v[0], apply_val(c, cl.v[1], arg), cl.v[2]);
    else if (k == CLO_IS_EQUIV_COD)
        res = mk_is_contr(c, mk_fiber(c, cl.v[0], cl.v[1], cl.v[2], arg));
    else if (k == CLO_EQUIV_COD)
        res = mk_is_equiv(c, cl.v[0], cl.v[1], arg);
    else if (k == CLO_IS_PROP1)
        res = mk_pi_k(c, cl.v[0], CLO_CONST_PATH, 0u, 0u, L0, cl.v[0], arg, ZV);
    else if (k == CLO_IS_SET1)
        res = mk_pi_k(c, cl.v[0], CLO_IS_SET2, 0u, 0u, L0, cl.v[0], arg, ZV);
    else if (k == CLO_IS_SET2)
        res = mk_is_prop(c, mk_path_const(c, cl.v[0], cl.v[1], arg));
    else if (k == CLO_PO_SIDE) {
        Val ctor = mk_bx(c, cl.aux ? V_PO_INR : V_PO_INL, 0u, cl.v[0], arg, ZV);
        res = apply_val(c, cl.v[1], ctor);
    } else if (k == CLO_PO_FP) {
        uint32_t po = BX(cl.v[0]).u32;
        POParams pp = PO(po);
        uint32_t pl =
            push_iclo(c, (IClos){.kind = ICLO_PO_PUSH_LINE, .v = {cl.v[0], cl.v[1], arg}});
        res = mk_path(c, pl, apply_val(c, cl.v[2], apply_val(c, pp.f, arg)),
                      apply_val(c, cl.v[3], apply_val(c, pp.g, arg)));
    } else if (k == CLO_SQ_ISSET)
        res = mk_is_set(c, apply_val(c, cl.v[0], arg));
    else if (k == CLO_SQ_F)
        res = apply_val(c, cl.v[1], mk_bx(c, V_QMK, 0u, cl.v[0], arg, ZV));
    else if (k == CLO_SQ_FEQ1)
        res =
            mk_pi_k5(c, BX(cl.v[0]).v[0], CLO_SQ_FEQ2, 0u, 0u, cl.v[0], cl.v[1], cl.v[2], arg, ZV);
    else if (k == CLO_SQ_FEQ2)
        res = mk_pi_k5(c, app2(c, BX(cl.v[0]).v[1], cl.v[3], arg), CLO_SQ_FEQ3, 0u, 0u, cl.v[0],
                       cl.v[1], cl.v[2], cl.v[3], arg);
    else if (k == CLO_SQ_FEQ3) {
        uint32_t ql = push_iclo(
            c, (IClos){.kind = ICLO_SQ_QEQ_LINE, .v = {cl.v[0], cl.v[1], cl.v[3], cl.v[4], arg}});
        res = mk_path(c, ql, apply_val(c, cl.v[2], cl.v[3]), apply_val(c, cl.v[2], cl.v[4]));
    } else if (k == CLO_PT_ISPROP)
        res = mk_is_prop(c, apply_val(c, cl.v[0], arg));
    else if (k == CLO_PT_F)
        res = apply_val(c, cl.v[1], mk_bx(c, V_TMK, 0u, cl.v[0], arg, ZV));
    else if (k >= CLO_IM_B_TY && k <= CLO_IM_BT5) {
        uint32_t im = cl.frame_id;
        IMParams mp = IM(im);
        if (k == CLO_IM_B_TY)
            res = mk_arr(c, apply_val(c, mp.A, arg), F0_S);
        else if (k == CLO_IM_R_TY)
            res = mk_pi_k(c, apply_val(c, mp.A, arg), CLO_IM_R_TY2, 0u, im, L0, arg, ZV, ZV);
        else if (k == CLO_IM_R_TY2)
            res = mk_arr(c, app2(c, mp.B, cl.v[0], arg), mp.I);
        else if (k == CLO_IM_TAIL_TY)
            res = MKIM(im, app3(c, mp.r, cl.v[0], cl.v[1], arg));
        else if (k == CLO_IM_HSTEP)
            res = mk_arr(c, apply_val(c, cl.v[0], arg), apply_val(c, mp.A, arg));
        else if (k == CLO_IM_TSTEP1)
            res = mk_pi_k(c, apply_val(c, cl.v[0], arg), CLO_IM_TSTEP2, 0u, im, L0, cl.v[0],
                          cl.v[1], arg);
        else if (k == CLO_IM_TSTEP2)
            res = mk_pi_k5(c, app2(c, mp.B, cl.v[2], app2(c, cl.v[1], cl.v[2], arg)), CLO_IM_TSTEP3,
                           0u, im, cl.v[0], cl.v[1], cl.v[2], arg, ZV);
        else if (k == CLO_IM_TSTEP3)
            res = apply_val(c, cl.v[0],
                            app3(c, mp.r, cl.v[2], app2(c, cl.v[1], cl.v[2], cl.v[3]), arg));
        else if (k == CLO_IM_REL1)
            res = mk_arr(c, MKIM(im, arg), mk_arr(c, MKIM(im, arg), F0_S));
        else if (k == CLO_IM_BH1)
            res = mk_pi_k(c, MKIM(im, arg), CLO_IM_BH2, 0u, im, L0, cl.v[0], arg, ZV);
        else if (k == CLO_IM_BH2)
            res = mk_pi_k(c, MKIM(im, cl.v[1]), CLO_IM_BH3, 0u, im, L0, cl.v[0], cl.v[1], arg);
        else if (k == CLO_IM_BH3)
            res = mk_arr(c, app3(c, cl.v[0], cl.v[1], cl.v[2], arg),
                         mk_path_const(c, apply_val(c, mp.A, cl.v[1]), do_im_head(c, cl.v[2]),
                                       do_im_head(c, arg)));
        else if (k == CLO_IM_BT1)
            res = mk_pi_k(c, MKIM(im, arg), CLO_IM_BT2, 0u, im, L0, cl.v[0], cl.v[1], arg);
        else if (k == CLO_IM_BT2)
            res = mk_pi_k5(c, MKIM(im, cl.v[2]), CLO_IM_BT3, 0u, im, cl.v[0], cl.v[1], cl.v[2], arg,
                           ZV);
        else if (k == CLO_IM_BT3)
            res = mk_pi_k5(c, app3(c, cl.v[0], cl.v[2], cl.v[3], arg), CLO_IM_BT4, 0u, im, cl.v[0],
                           cl.v[1], cl.v[2], cl.v[3], arg);
        else if (k == CLO_IM_BT4) {
            Val hp = app4(c, cl.v[1], cl.v[2], cl.v[3], cl.v[4], arg);
            res = mk_pi_k5(c, app2(c, mp.B, cl.v[2], do_im_head(c, cl.v[3])), CLO_IM_BT5, 0u, im,
                           cl.v[0], hp, cl.v[2], cl.v[3], cl.v[4]);
        } else {
            /* CLO_IM_BT5: v[0]=Rel, v[1]=hp, v[2]=i, v[3]=x0, v[4]=y0; arg = b0 */
            uint32_t bl = push_iclo(
                c, (IClos){.kind = ICLO_IM_B_LINE, .u0 = im, .v = {cl.v[2], cl.v[1], arg}});
            uint32_t il = push_iclo(
                c, (IClos){.kind = ICLO_IM_IDX_LINE, .u0 = im, .u1 = bl, .v = {cl.v[2], cl.v[1]}});
            uint32_t im_ln = push_iclo(c, (IClos){.kind = ICLO_IM_TY_AT, .u0 = im, .u1 = il});
            Val idx1 = apply_iclo(c, il, DNF_ONE), b1 = apply_iclo(c, bl, DNF_ONE);
            Val tx = do_transp(c, im_ln, DNF_ZERO, apply_val(c, do_im_tail(c, cl.v[3]), arg));
            Val ty_v = apply_val(c, do_im_tail(c, cl.v[4]), b1);
            res = app3(c, cl.v[0], idx1, tx, ty_v);
        }
    }
    leave_st(c);
    return res;
}

static Val apply_val(EvalCtx *c, Val fn, Val arg) {
    if (!enter_step(c))
        return ZV;
    Val res = ZV;
    if (fn.tag == V_DEF_LAZY) {
        uint32_t ns = list_push(c, false, (uint32_t)fn.data, arg);
        if (ctx_ok(c))
            res = (Val){V_DEF_LAZY, 0u, 0u, fn.idx, (uint64_t)ns};
    } else if (fn.tag == V_LAM)
        res = apply_clo(c, BX(fn).clo, arg);
    else if (fn.tag == V_BUILTIN) {
        VBox b = BX(fn);
        uint8_t k = b.aux;
        if (k <= BI_INF_IH) {
            uint8_t ist = (k == BI_IHFIN_MOTIVE || k == BI_IHINF_MOTIVE) ? IW(b.u32).stage : 0u;
            if (k == BI_CHFIN_STEP2)
                res = mk_clo(c, V_SIGMA, MKIW(b.u32, apply_val(c, b.v[0], b.v[1])),
                             (Clos){.kind = CLO_CONST, .v = {arg}});
            else if (k == BI_IHFIN_STEP3) {
                Val r2 = apply_val(c, b.v[3], do_e1(c, OP_SND, 0, arg));
                res =
                    mk_clo(c, V_SIGMA,
                           app2(c, b.v[0], apply_val(c, b.v[1], b.v[2]), do_e1(c, OP_FST, 0, arg)),
                           (Clos){.kind = CLO_CONST, .v = {r2}});
            } else
                res = k == BI_CONST        ? b.v[0]
                      : k == BI_CHFIN_STEP ? BI(BI_CHFIN_STEP2, b.u32, b.l0, b.v[0], arg, ZV)
                      : k == BI_IHFIN_MOTIVE
                          ? mk_arr(c, iw_chfin_at(c, b.u32, b.v[0], arg), SORT(ist, b.l0))
                      : k == BI_IHFIN_STEP ? BI(BI_IHFIN_STEP2, 0u, L0, b.v[0], b.v[1], arg)
                      : k == BI_IHFIN_STEP2
                          ? mk_bi(c, BI_IHFIN_STEP3, 0u, L0, b.v[0], b.v[1], b.v[2], arg)
                      : k == BI_IHINF_MOTIVE
                          ? mk_arr(c, iw_chinf_m(c, b.u32, b.v[0], b.v[1], arg), SORT(ist, b.l0))
                      : k == BI_IHINF_TRUE
                          ? mk_ihinf_pi(c, b.u32, b.v[0], b.v[1], b.v[2], arg)
                          : do_iw_rec(c, b.v[0], b.l0, b.v[1], apply_val(c, b.v[2], arg));
        } else if (k == BI_ID)
            res = arg;
        else if (k == BI_IDEQUIV_SND) {
            Val ctr = mk_bx(c, V_PAIR, 0u, arg, mk_refl_path(c, b.v[0], arg), ZV);
            res = mk_bx(c, V_PAIR, 0u, ctr, BI(BI_IDEQUIV_CONTR, 0u, L0, b.v[0], arg, ZV), ZV);
        } else if (k == BI_IDEQUIV_CONTR) {
            Val fty = mk_fiber(c, b.v[0], b.v[0], BI(BI_ID, 0u, L0, b.v[0], ZV, ZV), b.v[1]);
            uint32_t rc = push_iclo(
                c, (IClos){.kind = ICLO_IDEQUIV_R, .v = {b.v[0], do_e1(c, OP_SND, 0, arg)}});
            res = mk_plam(c, mk_iclo_const(c, fty), rc);
        } else if (k == BI_PI_TRANSP) {
            /* u32 = A_iclo (line of VPi), u32b = phi, v[0] = f0 */
            uint32_t dom_ic = push_iclo(c, (IClos){.kind = ICLO_PI_DOM_LINE, .u0 = b.u32});
            uint32_t x_fill = push_iclo(
                c, (IClos){.kind = ICLO_PI_X_FILL, .u0 = dom_ic, .u1 = b.u32b, .v = {arg}});
            uint32_t cod_ic = push_iclo(c, (IClos){.kind = ICLO_PI_COD, .u0 = b.u32, .u1 = x_fill});
            Val x0 = apply_iclo(c, x_fill, DNF_ZERO);
            res = do_transp(c, cod_ic, b.u32b, apply_val(c, b.v[0], x0));
        } else if (k == BI_PI_HCOMP) {
            /* u32 = phi, u32b = u_iclo, v[0] = VPi(D, C), v[1] = u0 */
            Val cod_x = apply_clo(c, BX(b.v[0]).clo, arg);
            uint32_t ux = push_iclo(c, (IClos){.kind = ICLO_APP_VAL, .u0 = b.u32b, .v = {arg}});
            res = do_hcomp(c, cod_x, b.u32, ux, apply_val(c, b.v[1], arg));
        } else if (k == BI_IM_COREC_TAIL) {
            /* u32 = im, v[0]=idx, v[1]=S, v[2]=h_step, v[3]=t_step, v[4]=seed */
            Val hv = app2(c, b.v[2], b.v[0], b.v[4]);
            Val nidx = app3(c, IM(b.u32).r, b.v[0], hv, arg);
            Val nseed = app3(c, b.v[3], b.v[0], b.v[4], arg);
            res = box_v(c, V_IM_COREC,
                        (VBox){.u32 = b.u32, .v = {nidx, b.v[1], b.v[2], b.v[3], nseed, ZV}});
        } else if (k == BI_IM_HCOMP_TAIL) {
            /* u32 = im, u32b = phi, u32c = u_iclo, v[0]=idx, v[1]=u0, v[2]=A(idx) */
            uint32_t hu = push_iclo(c, (IClos){.kind = ICLO_PROJ, .aux = OP_IM_HEAD, .u0 = b.u32c});
            uint32_t hf = push_iclo(c, (IClos){.kind = ICLO_HFILL_LINE,
                                               .u0 = b.u32b,
                                               .u1 = hu,
                                               .v = {b.v[2], do_im_head(c, b.v[1])}});
            uint32_t bf = push_iclo(
                c, (IClos){.kind = ICLO_IM_H_B_LINE, .u0 = b.u32, .u1 = hf, .v = {b.v[0], arg}});
            uint32_t ty_ln = push_iclo(
                c,
                (IClos){
                    .kind = ICLO_IM_TAIL_TY_LINE, .u0 = b.u32, .u1 = hf, .u2 = bf, .v = {b.v[0]}});
            uint32_t tb =
                push_iclo(c, (IClos){.kind = ICLO_IM_TAIL_COMP_TUBE, .u0 = b.u32c, .u1 = bf});
            Val b0 = apply_iclo(c, bf, DNF_ZERO);
            res = do_comp(c, ty_ln, DNF_ZERO, b.u32b, tb, apply_val(c, do_im_tail(c, b.v[1]), b0));
        } else if (k == BI_IM_TRANSP_TAIL) {
            /* u32 = im_iclo, u32b = phi, v[0] = x0 */
            uint32_t a_ic = push_iclo(c, (IClos){.kind = ICLO_IM_A_IDX_LINE, .u0 = b.u32});
            uint32_t hf = push_iclo(c, (IClos){.kind = ICLO_SIG_A_FILL,
                                               .u0 = a_ic,
                                               .u1 = b.u32b,
                                               .v = {do_im_head(c, b.v[0])}});
            uint32_t bf = push_iclo(c, (IClos){.kind = ICLO_IM_TAIL_TRANSP_B,
                                               .u0 = b.u32,
                                               .u1 = b.u32b,
                                               .u2 = hf,
                                               .v = {arg}});
            uint32_t next_im = push_iclo(
                c, (IClos){.kind = ICLO_IM_FIELD, .aux = 5u, .u0 = b.u32, .u1 = hf, .u2 = bf});
            Val b0 = apply_iclo(c, bf, DNF_ZERO);
            res = do_transp(c, next_im, b.u32b, apply_val(c, do_im_tail(c, b.v[0]), b0));
        } else if (k == BI_IM_BISIM_TAIL) {
            /* u32 = im, u32b = k_iv, v[0]=idx, v[1]=Rel, v[2]=bh, v[3]=bt, v[4]=x, v[5]=y */
            /* rxy stored in v[5] via pair? Use VBox.v[0..5] + clo.v[0] for rxy! */
            Val idx = b.v[0], Rel = b.v[1], bh = b.v[2], bt = b.v[3], x = b.v[4], y = b.v[5];
            Val rxy = b.clo.v[0];
            uint32_t kv = b.u32b;
            Val hp = app4(c, bh, idx, x, y, rxy);
            uint32_t b_raw = push_iclo(
                c, (IClos){.kind = ICLO_IM_B_LINE, .aux = 1u, .u0 = b.u32, .v = {idx, hp}});
            Val b0 = do_transp(c, mk_iclo_reparam(c, b_raw, 4u /* k /\ ~l */, kv, 0u),
                               face_eq0(c, kv), arg);
            uint32_t bf =
                push_iclo(c, (IClos){.kind = ICLO_IM_B_LINE, .u0 = b.u32, .v = {idx, hp, b0}});
            uint32_t il = push_iclo(
                c, (IClos){.kind = ICLO_IM_IDX_LINE, .u0 = b.u32, .u1 = bf, .v = {idx, hp}});
            uint32_t im_ln = push_iclo(c, (IClos){.kind = ICLO_IM_TY_AT, .u0 = b.u32, .u1 = il});
            Val idx1 = apply_iclo(c, il, DNF_ONE), b1 = apply_iclo(c, bf, DNF_ONE);
            Val tx = do_transp(c, im_ln, DNF_ZERO, apply_val(c, do_im_tail(c, x), b0));
            Val ty_v = apply_val(c, do_im_tail(c, y), b1);
            Val rn = app5(c, bt, idx, x, y, rxy, b0);
            Val q_mid = do_im_bisim_at(c, MKIM(b.u32, idx1), Rel, bh, bt, tx, ty_v, rn, kv);
            /* Transport q_mid back from idx_ln(1) to idx_ln(k) matching k=0 -> tail x bk, k=1 ->
             * tail y b1 */
            uint32_t back_ty = mk_iclo_reparam(c, im_ln, 3u /* k \/ ~l */, kv, 0u);
            uint32_t w0 = push_iclo(c, (IClos){.kind = ICLO_IM_BISIM_WALL,
                                               .u0 = im_ln,
                                               .v = {apply_val(c, do_im_tail(c, x), arg)}});
            uint32_t sf2[4] = {face_eq0(c, kv), face_eq1(c, kv), 0u, 0u};
            uint32_t sic2[4] = {w0, mk_iclo_const(c, ty_v), 0u, 0u};
            Val q_k = do_comp(c, back_ty, DNF_ZERO, face_or(c, sf2[0], sf2[1]),
                              mk_sys_iclo(c, ZV, 2u, sf2, sic2), q_mid);
            /* Transport q_k along path_bk(t) from bf(k) to bk matching k=0 -> tail x bk, k=1 ->
             * tail y bk */
            uint32_t pbk = push_iclo(
                c, (IClos){.kind = ICLO_IM_BISIM_PATH_BK, .u0 = b_raw, .u1 = kv, .v = {arg}});
            uint32_t t_ty = push_iclo(c, (IClos){.kind = ICLO_IM_BISIM_T_LINE,
                                                 .u0 = b.u32,
                                                 .u1 = pbk,
                                                 .u2 = kv,
                                                 .v = {idx, hp}});
            uint32_t w1_t = push_iclo(
                c, (IClos){.kind = ICLO_IM_BISIM_RES_LINE, .u0 = pbk, .v = {do_im_tail(c, y)}});
            uint32_t sic_t[4] = {mk_iclo_const(c, apply_val(c, do_im_tail(c, x), arg)), w1_t, 0u,
                                 0u};
            res = do_comp(c, t_ty, DNF_ZERO, face_or(c, sf2[0], sf2[1]),
                          mk_sys_iclo(c, ZV, 2u, sf2, sic_t), q_k);
        }
    } else if (fn.tag == V_NEUTRAL) {
        VBox fb = BX(fn);
        Val fty = whnf(c, fb.v[0]);
        if (ctx_ok(c) && fty.tag == V_PI) {
            Val rty = apply_clo(c, BX(fty).clo, arg);
            if (ctx_ok(c))
                res = MK_N3(rty, N_APP, fb.u32, arg, ZV, ZV);
        }
    }
    leave_st(c);
    return res;
}

/* Helper: dimension-substituting IClos (binds dim_i -> r) */
static uint32_t mk_iclo_dim_val(EvalCtx *c, uint32_t dim_i, Val v) {
    return push_iclo(c, (IClos){.kind = ICLO_PO_FIELD, .aux = 0u, .u0 = dim_i, .v = {v}});
}
static uint32_t mk_iclo_dim_th(EvalCtx *c, uint32_t dim_i, uint32_t th) {
    return push_iclo(c, (IClos){.kind = ICLO_PO_FIELD, .aux = 1u, .u0 = dim_i, .u1 = th});
}
static ISub isub_single(uint32_t dim_i, uint32_t r_iv) {
    ISub s = isub_id(MAX_ICTX_LEN);
    if (dim_i < MAX_ICTX_LEN && r_iv != DNF_ATOM_BASE + dim_i) {
        s.map[dim_i] = r_iv;
        s.changed = 1u << dim_i;
    }
    return s;
}
static uint32_t act_env(EvalCtx *c, uint32_t e, const ISub *s) {
    if (!e || !s->changed || !(c->envs[e].dmask & s->changed) || !ctx_ok(c))
        return e;
    uint32_t len = c->envs[e].len;
    Val *tmp = (Val *)malloc((size_t)len * sizeof(Val));
    if (!tmp)
        return ctx_err(c, PH_IO, 105u), 0u;
    for (uint32_t k = len, w = e; k; k--, w = c->envs[w].prev)
        tmp[k - 1u] = c->envs[w].val;
    uint32_t ne = 0u;
    for (uint32_t k = 0u; k < len && ctx_ok(c); k++)
        ne = list_push(c, true, ne, act_val(c, tmp[k], s));
    free(tmp);
    return ne;
}
static uint32_t act_ienv(EvalCtx *c, uint32_t ie, const ISub *s) {
    if (!ie || !s->changed || !(c->ienvs[ie].dmask & s->changed) || !ctx_ok(c))
        return ie;
    uint32_t len = c->ienvs[ie].len;
    uint32_t *tmp = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
    if (!tmp)
        return ctx_err(c, PH_IO, 105u), 0u;
    for (uint32_t k = len, w = ie; k; k--, w = c->ienvs[w].prev)
        tmp[k - 1u] = c->ienvs[w].iv;
    uint32_t nie = 0u;
    for (uint32_t k = 0u; k < len && ctx_ok(c); k++)
        nie = ienv_push(c, nie, iv_act(c, tmp[k], s));
    free(tmp);
    return nie;
}
static Clos act_clo(EvalCtx *c, Clos cl, const ISub *s) {
    if (isub_is_id(s) || !ctx_ok(c))
        return cl;
    if (cl.kind == CLO_AST || cl.kind == CLO_LAM_COD) {
        cl.ty_env = act_env(c, cl.ty_env, s);
        cl.val_env = act_env(c, cl.val_env, s);
        cl.ienv = act_ienv(c, cl.ienv, s);
    }
    for (uint32_t i = 0u; i < 5u && ctx_ok(c); i++)
        if (cl.v[i].tag)
            cl.v[i] = act_val(c, cl.v[i], s);
    return cl;
}
static uint32_t mk_sys_iclo_n(EvalCtx *c, Val ty, uint8_t n, const uint32_t *sf,
                              const uint32_t *sic) {
    if (n <= 4u)
        return mk_sys_iclo(c, ty, n, sf, sic);
    if (!grow_slot(c, (void **)&c->syss, &c->syss_cap, &c->syss_len, sizeof(SysBox), true))
        return 0u;
    uint32_t si = c->syss_len - 1u;
    if (n > MAX_SYS_BRANCHES) {
        ctx_err(c, PH_BUDGET, 804u);
        return 0u;
    }
    SysBox sb = {.ty = ty, .count = n};
    for (uint8_t j = 0u; j < sb.count; j++) {
        sb.phi[j] = sf[j];
        sb.th[j] = sic[j];
    }
    c->syss[si] = sb;
    return push_iclo(c, (IClos){.kind = ICLO_SYS, .aux = 0xFFu, .u0 = si, .v = {ty}});
}

static uint32_t act_iclo(EvalCtx *c, uint32_t ic_id, const ISub *s) {
    if (!ic_id || !s->changed || !(c->iclos[ic_id].dmask & s->changed) || !ctx_ok(c))
        return ic_id;
    IClos ic = c->iclos[ic_id];
    uint8_t k = ic.kind;
    if (k == ICLO_AST || k == ICLO_THUNK_AST) {
        ic.u2 = act_env(c, ic.u2, s);
        ic.u3 = act_ienv(c, ic.u3, s);
    } else if (k == ICLO_PO_FIELD) {
        ISub s2 = *s;
        if (ic.u0 < MAX_ICTX_LEN) {
            s2.map[ic.u0] = DNF_ATOM_BASE + ic.u0;
            s2.changed &= ~(1u << ic.u0);
        }
        if (ic.aux)
            ic.u1 = act_iclo(c, ic.u1, &s2);
        else
            ic.v[0] = act_val(c, ic.v[0], &s2);
        return push_iclo(c, ic);
    } else if (k == ICLO_REPARAM) {
        ic.u0 = act_iclo(c, ic.u0, s);
        if (ic.aux >= 1u)
            ic.u1 = iv_act(c, ic.u1, s);
        if (ic.aux >= 5u)
            ic.u2 = iv_act(c, ic.u2, s);
    } else if (k == ICLO_APP_VAL || k == ICLO_PROJ || k == ICLO_PI_DOM_LINE ||
               k == ICLO_LIFT_INNER || k == ICLO_IDF_LINE || k == ICLO_LINE_EQUIV ||
               k == ICLO_EQUIV_LINE || k == ICLO_IM_A_IDX_LINE || k == ICLO_PATH_END_LINE ||
               k == ICLO_IM_BISIM_WALL || k == ICLO_IM_BISIM_RES_LINE) {
        ic.u0 = act_iclo(c, ic.u0, s);
    } else if (k == ICLO_PI_COD || k == ICLO_IM_TAIL_COMP_TUBE) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = act_iclo(c, ic.u1, s);
    } else if (k == ICLO_PI_X_FILL || k == ICLO_SIG_A_FILL || k == ICLO_PATH_TRANSP) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = face_act(c, ic.u1, s);
    } else if (k == ICLO_PATH_A_LINE) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = iv_act(c, ic.u1, s);
    } else if (k == ICLO_COMP_TUBE) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = face_act(c, ic.u1, s);
        ic.u2 = act_iclo(c, ic.u2, s);
    } else if (k == ICLO_HFILL_TUBE) {
        ic.u0 = face_act(c, ic.u0, s);
        ic.u1 = act_iclo(c, ic.u1, s);
        ic.u2 = iv_act(c, ic.u2, s);
    } else if (k == ICLO_HFILL_LINE) {
        ic.u0 = face_act(c, ic.u0, s);
        ic.u1 = act_iclo(c, ic.u1, s);
    } else if (k == ICLO_SYS) {
        if (ic.aux == 0xFFu) {
            SysBox sb = c->syss[ic.u0];
            uint32_t nf[MAX_SYS_BRANCHES], ni[MAX_SYS_BRANCHES];
            for (uint8_t j = 0u; j < sb.count && ctx_ok(c); j++) {
                nf[j] = face_act(c, sb.phi[j], s);
                ni[j] = act_iclo(c, sb.th[j], s);
            }
            return mk_sys_iclo_n(c, act_val(c, sb.ty, s), sb.count, nf, ni);
        }
        for (uint8_t j = 0u; j < ic.aux && j < 4u && ctx_ok(c); j++) {
            ic.sf[j] = face_act(c, ic.sf[j], s);
            ic.sic[j] = act_iclo(c, ic.sic[j], s);
        }
    } else if (k == ICLO_PATH_HCOMP) {
        ic.u0 = act_iclo(c, ic.u0, s);
        if (ic.aux == 1u)
            ic.u1 = iv_act(c, ic.u1, s);
        else {
            ic.u1 = face_act(c, ic.u1, s);
            ic.u2 = act_iclo(c, ic.u2, s);
        }
    } else if (k == ICLO_IDEQUIV_K) {
        ic.u0 = iv_act(c, ic.u0, s);
    } else if (k == ICLO_GLUE_PRES) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = act_iclo(c, ic.u1, s);
        ic.u2 = act_iclo(c, ic.u2, s);
        ic.u3 = face_act(c, ic.u3, s);
    } else if (k == ICLO_GLUE_TRANSP_FIB) {
        ic.u0 = face_act(c, ic.u0, s);
        ic.u1 = face_act(c, ic.u1, s);
    } else if (k == ICLO_GLUE_HCOMP_T) {
        ic.u0 = act_iclo(c, ic.u0, s);
    } else if (k == ICLO_SWAN_J) {
        ic.u0 = face_act(c, ic.u0, s);
    } else if (k == ICLO_PO_TRANSP_AB) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = act_iclo(c, ic.u1, s);
        ic.u2 = act_iclo(c, ic.u2, s);
        ic.u3 = face_act(c, ic.u3, s);
    } else if (k == ICLO_HIT_REC_VAL || k == ICLO_HIT_REC_TY) {
        ic.u0 = act_iclo(c, ic.u0, s);
    } else if (k == ICLO_HIT_TRANSP) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = face_act(c, ic.u1, s);
        ic.u2 = act_iclo(c, ic.u2, s);
    } else if (k == ICLO_IW_A_LINE) {
        ic.u0 = act_iclo(c, ic.u0, s);
    } else if (k == ICLO_IW_CHFIN_LINE || k == ICLO_IW_CHINF_LINE) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = act_iclo(c, ic.u1, s);
    } else if (k == ICLO_SQ_R_LINE) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = act_iclo(c, ic.u1, s);
        ic.u2 = act_iclo(c, ic.u2, s);
    } else if (k == ICLO_SQ_QTRUNC_P || k == ICLO_PT_TSQUASH_P) {
        ic.u0 = iv_act(c, ic.u0, s);
    } else if (k == ICLO_SQ_QTRUNC_C || k == ICLO_SQ_QTRUNC_WALL) {
        ic.u0 = iv_act(c, ic.u0, s);
        ic.u1 = iv_act(c, ic.u1, s);
        if (k == ICLO_SQ_QTRUNC_WALL)
            ic.u3 = act_val(c, (Val){V_PAIR, 0u, 0u, ic.u3, 0ULL}, s).idx;
    } else if (k == ICLO_SQ_U1_ADJ) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = act_iclo(c, ic.u1, s);
    } else if (k == ICLO_SQ_S1_TUBE) {
        ic.u0 = iv_act(c, ic.u0, s);
        ic.u1 = iv_act(c, ic.u1, s);
        ic.u2 = act_iclo(c, ic.u2, s);
        ic.u3 = act_iclo(c, ic.u3, s);
        ic.u4 = act_iclo(c, ic.u4, s);
    } else if (k == ICLO_PT_WALL) {
        ic.u0 = act_iclo(c, ic.u0, s);
    } else if (k == ICLO_IM_B_LINE) {
        ic.u0 = act_im_params(c, ic.u0, s);
    } else if (k == ICLO_IM_IDX_LINE || k == ICLO_IM_TY_AT || k == ICLO_IM_H_B_LINE) {
        ic.u0 = act_im_params(c, ic.u0, s);
        ic.u1 = act_iclo(c, ic.u1, s);
    } else if (k == ICLO_IM_TAIL_TY_LINE || k == ICLO_IM_FIELD) {
        ic.u1 = act_iclo(c, ic.u1, s);
        ic.u2 = act_iclo(c, ic.u2, s);
        ic.u0 = k == ICLO_IM_FIELD ? act_iclo(c, ic.u0, s) : act_im_params(c, ic.u0, s);
    } else if (k == ICLO_IM_TAIL_TRANSP_B) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = face_act(c, ic.u1, s);
        ic.u2 = act_iclo(c, ic.u2, s);
    } else if (k == ICLO_IM_BISIM_PATH_BK) {
        ic.u0 = act_iclo(c, ic.u0, s);
        ic.u1 = iv_act(c, ic.u1, s);
    } else if (k == ICLO_IM_BISIM_T_LINE) {
        ic.u0 = act_im_params(c, ic.u0, s);
        ic.u1 = act_iclo(c, ic.u1, s);
        ic.u2 = iv_act(c, ic.u2, s);
    }
    for (uint32_t i = 0u; i < 5u && ctx_ok(c); i++)
        if (ic.v[i].tag)
            ic.v[i] = act_val(c, ic.v[i], s);
    return push_iclo(c, ic);
}

static Val apply_iclo(EvalCtx *c, uint32_t ic_id, uint32_t r_iv) {
    if (!enter_step(c))
        return ZV;
    IClos ic = c->iclos[ic_id];
    uint8_t k = ic.kind;
    Val res = ZV;
    if (k == ICLO_AST) {
        uint32_t nie = ienv_push(c, ic.u3, r_iv);
        if (ctx_ok(c))
            res = eval_ref(c, ic.u2, nie, ic.lvls, ic.u0, ic.u1);
    } else if (k == ICLO_THUNK_AST) {
        res = eval_ref(c, ic.u2, ic.u3, ic.lvls, ic.u0, ic.u1);
    } else if (k == ICLO_CONST) {
        res = ic.v[0];
    } else if (k == ICLO_PO_FIELD) {
        ISub sr = isub_single(ic.u0, r_iv);
        res = ic.aux ? apply_iclo(c, act_iclo(c, ic.u1, &sr), DNF_ZERO) : act_val(c, ic.v[0], &sr);
    } else if (k == ICLO_REPARAM) {
        uint32_t nr = ic.aux == 0u   ? iv_rev(c, r_iv)
                      : ic.aux == 1u ? iv_min(c, ic.u1, r_iv)
                      : ic.aux == 2u ? iv_max(c, ic.u1, r_iv)
                      : ic.aux == 3u ? iv_max(c, ic.u1, iv_rev(c, r_iv))
                      : ic.aux == 4u ? iv_min(c, ic.u1, iv_rev(c, r_iv))
                      : ic.aux == 5u ? iv_max(c, ic.u1, iv_min(c, ic.u2, r_iv))
                      : ic.aux == 6u ? iv_min(c, ic.u1, iv_max(c, ic.u2, r_iv))
                                     : iv_min(c, ic.u1, iv_max(c, ic.u2, iv_rev(c, r_iv)));
        res = apply_iclo(c, ic.u0, nr);
    } else if (k == ICLO_PAPP) {
        res = do_papp(c, ic.v[0], r_iv);
    } else if (k == ICLO_APP_VAL) {
        res = apply_val(c, apply_iclo(c, ic.u0, r_iv), ic.v[0]);
    } else if (k == ICLO_PROJ) {
        Val x = apply_iclo(c, ic.u0, r_iv);
        res = ic.aux == OP_FST          ? do_e1(c, OP_FST, 0, x)
              : ic.aux == OP_SND        ? do_e1(c, OP_SND, 0, x)
              : ic.aux == OP_LIFT_LOWER ? do_e1(c, OP_LIFT_LOWER, 0, x)
              : ic.aux == OP_UNGLUE     ? do_unglue(c, x)
              : ic.aux == OP_IDF_UNBOX  ? do_id_unbox(c, x)
                                        : do_im_head(c, x);
    } else if (k == ICLO_PI_DOM_LINE) {
        Val t = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && (t.tag == V_PI || t.tag == V_SIGMA))
            res = BX(t).v[0];
    } else if (k == ICLO_PI_COD) {
        Val t = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && (t.tag == V_PI || t.tag == V_SIGMA))
            res = apply_clo(c, BX(t).clo, apply_iclo(c, ic.u1, r_iv));
    } else if (k == ICLO_PI_X_FILL) {
        res = do_transp(c, mk_iclo_reparam(c, ic.u0, 3u, r_iv, 0u),
                        face_or(c, ic.u1, face_eq1(c, r_iv)), ic.v[0]);
    } else if (k == ICLO_SIG_A_FILL) {
        res = do_transp(c, mk_iclo_reparam(c, ic.u0, 1u, r_iv, 0u),
                        face_or(c, ic.u1, face_eq0(c, r_iv)), ic.v[0]);
    } else if (k == ICLO_COMP_TUBE) {
        res = do_transp(c, mk_iclo_reparam(c, ic.u0, 2u, r_iv, 0u),
                        face_or(c, ic.u1, face_eq1(c, r_iv)), apply_iclo(c, ic.u2, r_iv));
    } else if (k == ICLO_HFILL_TUBE) {
        uint32_t f1 = face_eq0(c, ic.u2);
        if (dnf_is_top(c, ic.u0))
            res = apply_iclo(c, ic.u1, iv_min(c, ic.u2, r_iv));
        else if (dnf_is_top(c, f1))
            res = ic.v[1];
        else {
            uint32_t phis[MAX_SYS_BRANCHES] = {ic.u0, f1};
            uint32_t ths[MAX_SYS_BRANCHES] = {
                mk_iclo_reparam(c, ic.u1, 2u, iv_min(c, ic.u2, r_iv), 0u),
                mk_iclo_const(c, ic.v[1])};
            res = do_sys(c, ic.v[0], 2u, phis, ths);
        }
    } else if (k == ICLO_HFILL_LINE) {
        res = do_hfill(c, ic.v[0], ic.u0, ic.u1, ic.v[1], r_iv);
    } else if (k == ICLO_SYS) {
        uint8_t cnt = ic.aux == 0xFFu ? c->syss[ic.u0].count : ic.aux;
        const uint32_t *sf = ic.aux == 0xFFu ? c->syss[ic.u0].phi : ic.sf;
        const uint32_t *sic = ic.aux == 0xFFu ? c->syss[ic.u0].th : ic.sic;
        bool hit = false;
        for (uint8_t j = 0u; j < cnt; j++) {
            if (dnf_is_top(c, sf[j])) {
                res = apply_iclo(c, sic[j], r_iv);
                hit = true;
                break;
            }
        }
        if (!hit && ctx_ok(c)) {
            uint32_t phis[MAX_SYS_BRANCHES] = {0}, ths[MAX_SYS_BRANCHES] = {0};
            for (uint8_t j = 0u; j < cnt; j++) {
                phis[j] = sf[j];
                ths[j] = mk_iclo_reparam(c, sic[j], 2u /* r_iv \/ 0 == r_iv */, r_iv, 0u);
            }
            res = do_sys(c, ic.v[0], cnt, phis, ths);
        }
    } else if (k == ICLO_PATH_A_LINE) {
        Val t = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && t.tag == V_PATH)
            res = apply_iclo(c, BX(t).u32, ic.u1);
    } else if (k == ICLO_PATH_END_LINE) {
        Val t = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && t.tag == V_PATH)
            res = BX(t).v[ic.aux];
    } else if (k == ICLO_PATH_TRANSP) {
        uint32_t a_j = push_iclo(c, (IClos){.kind = ICLO_PATH_A_LINE, .u0 = ic.u0, .u1 = r_iv});
        uint32_t b0_ln = push_iclo(c, (IClos){.kind = ICLO_PATH_END_LINE, .aux = 0u, .u0 = ic.u0});
        uint32_t b1_ln = push_iclo(c, (IClos){.kind = ICLO_PATH_END_LINE, .aux = 1u, .u0 = ic.u0});
        Val p0j = do_papp(c, ic.v[0], r_iv);
        uint32_t f0 = face_eq0(c, r_iv), f1 = face_eq1(c, r_iv);
        uint32_t sf[4] = {ic.u1, f0, f1, 0u};
        uint32_t sic[4] = {mk_iclo_const(c, p0j), b0_ln, b1_ln, 0u};
        uint32_t sys_u = mk_sys_iclo(c, ZV, 3u, sf, sic);
        res = do_comp(c, a_j, ic.u1, face_or(c, ic.u1, face_or(c, f0, f1)), sys_u, p0j);
    } else if (k == ICLO_PATH_HCOMP) {
        if (ic.aux == 1u) {
            res = do_papp(c, apply_iclo(c, ic.u0, r_iv), ic.u1);
        } else {
            Val Aj = apply_iclo(c, ic.u0, r_iv);
            Val u0j = do_papp(c, ic.v[2], r_iv);
            uint32_t f0 = face_eq0(c, r_iv), f1 = face_eq1(c, r_iv);
            uint32_t uj =
                push_iclo(c, (IClos){.kind = ICLO_PATH_HCOMP, .aux = 1u, .u0 = ic.u2, .u1 = r_iv});
            uint32_t sf[4] = {ic.u1, f0, f1, 0u};
            uint32_t sic[4] = {uj, mk_iclo_const(c, ic.v[0]), mk_iclo_const(c, ic.v[1]), 0u};
            res = do_hcomp(c, Aj, face_or(c, ic.u1, face_or(c, f0, f1)),
                           mk_sys_iclo(c, Aj, 3u, sf, sic), u0j);
        }
    } else if (k == ICLO_LIFT_INNER) {
        Val t = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && t.tag == V_LIFT)
            res = BX(t).v[0];
    } else if (k == ICLO_IDF_LINE) {
        Val t = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && t.tag == V_IDF)
            res = ic.aux < 3u ? BX(t).v[ic.aux]
                              : mk_path_const(c, BX(t).v[0], BX(t).v[1], BX(t).v[2]);
    } else if (k == ICLO_IDEQUIV_R) {
        uint32_t nr = iv_rev(c, r_iv);
        uint32_t kc = push_iclo(c, (IClos){.kind = ICLO_IDEQUIV_K, .u0 = nr, .v = {ic.v[1]}});
        res = mk_bx(c, V_PAIR, 0u, do_papp(c, ic.v[1], nr),
                    mk_plam(c, mk_iclo_const(c, ic.v[0]), kc), ZV);
    } else if (k == ICLO_IDEQUIV_K) {
        res = do_papp(c, ic.v[0], iv_max(c, ic.u0, r_iv));
    } else if (k == ICLO_LINE_EQUIV) {
        Val b0 = apply_iclo(c, ic.u0, DNF_ZERO);
        uint32_t eq_ln = push_iclo(c, (IClos){.kind = ICLO_EQUIV_LINE, .u0 = ic.u0, .v = {b0}});
        res = do_transp(c, eq_ln, DNF_ZERO, mk_id_equiv(c, b0));
    } else if (k == ICLO_EQUIV_LINE) {
        res = mk_equiv(c, ic.v[0], apply_iclo(c, ic.u0, r_iv));
    } else if (k == ICLO_GLUE_PRES) {
        /* u0=A_iclo, u1=T_iclo, u2=e_iclo, u3=psi, v[0]=u0 */
        Val tj = do_transp(c, mk_iclo_reparam(c, ic.u1, 1u /* j /\ k */, r_iv, 0u),
                           face_or(c, ic.u3, face_eq0(c, r_iv)), ic.v[0]);
        Val ej = apply_iclo(c, ic.u2, r_iv);
        Val img = apply_val(c, do_e1(c, OP_FST, 0, ej), tj);
        res = do_transp(c, mk_iclo_reparam(c, ic.u0, 2u /* j \/ k */, r_iv, 0u),
                        face_or(c, ic.u3, face_eq1(c, r_iv)), img);
    } else if (k == ICLO_GLUE_TRANSP_FIB) {
        /* u0=psi, u1=phi_all, v[0]=contr, v[1]=u0, v[2]=a0, v[3]=t1p, v[4]=fe1_t1p */
        Val f_psi = mk_bx(c, V_PAIR, 0u, ic.v[1], mk_refl_path(c, ZV, ic.v[2]), ZV);
        Val f_all = mk_bx(c, V_PAIR, 0u, ic.v[3], mk_refl_path(c, ZV, ic.v[4]), ZV);
        uint32_t phis[MAX_SYS_BRANCHES] = {ic.u0, ic.u1};
        uint32_t ths[MAX_SYS_BRANCHES] = {mk_iclo_const(c, f_psi), mk_iclo_const(c, f_all)};
        Val bfib = do_sys(c, ZV, 2u, phis, ths);
        res = do_papp(c, apply_val(c, ic.v[0], bfib), r_iv);
    } else if (k == ICLO_GLUE_HCOMP_T) {
        res = apply_val(c, do_e1(c, OP_FST, 0, ic.v[0]), apply_iclo(c, ic.u0, r_iv));
    } else if (k == ICLO_SWAN_J) {
        /* u0=phi, v[0]=A, v[1]=a, v[2]=P, v[3]=p */
        Val pi = do_papp(c, ic.v[3], r_iv);
        uint32_t pk = mk_iclo_reparam(c, push_iclo(c, (IClos){.kind = ICLO_PAPP, .v = {ic.v[3]}}),
                                      1u /* i /\ k */, r_iv, 0u);
        Val qf = do_id_box(c, ic.v[0], ic.v[1], pi, face_or(c, ic.u0, face_eq0(c, r_iv)),
                           mk_plam(c, mk_iclo_const(c, ic.v[0]), pk));
        res = app2(c, ic.v[2], pi, qf);
    } else if (k == ICLO_PO_PUSH_LINE) {
        res = apply_val(c, ic.v[1], do_po_push(c, ic.v[0], ic.v[2], r_iv));
    } else if (k == ICLO_PO_TRANSP_AB) {
        /* aux=0 for inl(a_f(~j)), aux=1 for inr(b_f(~j)); u0=AB_iclo, u1=fg_iclo, u2=cf_iclo,
         * u3=phi, v[0]=P1 */
        uint32_t nr = iv_rev(c, r_iv);
        Val fv = apply_val(c, apply_iclo(c, ic.u1, nr), apply_iclo(c, ic.u2, nr));
        Val tv = do_transp(c, mk_iclo_reparam(c, ic.u0, 2u /* nr \/ k */, nr, 0u),
                           face_or(c, ic.u3, face_eq1(c, nr)), fv);
        res = mk_bx(c, ic.aux ? V_PO_INR : V_PO_INL, 0u, ic.v[0], tv, ZV);
    } else if (k == ICLO_HIT_REC_VAL) {
        Val xi = apply_iclo(c, ic.u0, r_iv);
        res = ic.aux == 0u   ? do_po_rec(c, ic.v[0], ic.v[1], ic.v[2], ic.v[3], xi)
              : ic.aux == 1u ? do_setquot_rec(c, ic.v[0], ic.v[1], ic.v[2], ic.v[3], xi)
              : ic.aux == 2u ? do_proptrunc_rec(c, ic.v[0], ic.v[1], ic.v[2], xi)
                             : do_iw_rec(c, ic.v[0], ic.l0, ic.v[1], xi);
    } else if (k == ICLO_HIT_REC_TY) {
        Val xi = apply_iclo(c, ic.u0, r_iv);
        res = ic.aux == 1u ? app2(c, ic.v[0], ic.v[1], xi) : apply_val(c, ic.v[0], xi);
    } else if (k == ICLO_HIT_TRANSP) {
        res = do_transp(c, ic.u0, ic.u1, apply_iclo(c, ic.u2, r_iv));
    } else if (k == ICLO_IW_LINE) {
        /* IM_BISIM plam body: v[0]=mty, v[1]=Rel, v[2]=pair(bh,bt), v[3]=pair(x,y), v[4]=rxy */
        res = do_im_bisim_at(c, ic.v[0], ic.v[1], BX(ic.v[2]).v[0], BX(ic.v[2]).v[1],
                             BX(ic.v[3]).v[0], BX(ic.v[3]).v[1], ic.v[4], r_iv);
    } else if (k == ICLO_IW_A_LINE) {
        Val t = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && t.tag == V_IW)
            res = apply_val(c, IW(BX(t).u32).A, BX(t).v[0]);
    } else if (k == ICLO_IW_CHFIN_LINE || k == ICLO_IW_CHINF_LINE) {
        Val t = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && t.tag == V_IW) {
            Val av = apply_iclo(c, ic.u1, r_iv);
            res = k == ICLO_IW_CHFIN_LINE ? iw_chfin(c, BX(t).u32, BX(t).v[0], av)
                                          : iw_chinf(c, BX(t).u32, BX(t).v[0], av);
        }
    } else if (k == ICLO_SQ_QEQ_LINE) {
        res = apply_val(c, ic.v[1], do_qeq(c, ic.v[0], ic.v[2], ic.v[3], ic.v[4], r_iv));
    } else if (k == ICLO_SQ_R_LINE) {
        Val qt = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && qt.tag == V_SETQUOT)
            res = app2(c, BX(qt).v[1], apply_iclo(c, ic.u1, r_iv), apply_iclo(c, ic.u2, r_iv));
    } else if (k == ICLO_SQ_QTRUNC_P) {
        /* aux=0: rec(p@s); aux=1: rec(q@s); aux=2: transp (k. P(sq(r0, s))) */
        Val z = do_qtrunc(c, ic.v[0], ic.v[1], ic.v[2], ic.v[3], ic.v[4],
                          ic.aux == 0u ? DNF_ZERO : (ic.aux == 1u ? DNF_ONE : ic.u0), r_iv);
        res = apply_val(c, ic.v[0], z); /* unused directly — see ICLO_SQ_QTRUNC_C */
    } else if (k == ICLO_SQ_QTRUNC_C) {
        /* aux=0: C(u0, r); aux=1: C(r, u0); aux=2: C(u0, u1 \/ ~r); aux=3: C(u0, u1 \/ (u2 /\ r))
         */
        uint32_t rv = ic.aux == 1u ? r_iv : ic.u0;
        uint32_t sv = ic.aux == 0u   ? r_iv
                      : ic.aux == 1u ? ic.u0
                      : ic.aux == 2u ? iv_max(c, ic.u1, iv_rev(c, r_iv))
                                     : iv_max(c, ic.u1, iv_min(c, ic.u2, r_iv));
        /* Q is stored in v[0], P in v[1], x in v[2], y in v[3], pair(p,q) in v[4] */
        Val z = do_qtrunc(c, ic.v[0], ic.v[2], ic.v[3], BX(ic.v[4]).v[0], BX(ic.v[4]).v[1], rv, sv);
        res = apply_val(c, ic.v[1], z);
    } else if (k == ICLO_SQ_QTRUNC_WALL) {
        /* pfwd(r0=u0, s0=u1, t=~r, val=v[0]) over C(r0, s0 \/ (t /\ k)) */
        uint32_t nt = iv_rev(c, r_iv);
        uint32_t cln = push_iclo(c, (IClos){.kind = ICLO_SQ_QTRUNC_C,
                                            .aux = 3u,
                                            .u0 = ic.u0,
                                            .u1 = ic.u1,
                                            .u2 = nt,
                                            .v = {ic.v[1], ic.v[2], ic.v[3], ic.v[4], ZV}});
        /* Note: pair(p,q) packed via u3=box_idx of V_PAIR(p,q) */
        c->iclos[cln].v[4] = (Val){V_PAIR, 0u, 0u, ic.u3, 0ULL};
        res = do_transp(c, cln, face_or(c, face_eq1(c, ic.u1), face_eq0(c, nt)), ic.v[0]);
    } else if (k == ICLO_SQ_U1_ADJ) {
        /* u0 = ubot_iclo, u1 = u1_iclo, v[0] = Py, v[1] = rec_y */
        uint32_t f0 = face_eq0(c, r_iv), f1 = face_eq1(c, r_iv);
        uint32_t sf[4] = {f0, f1, 0u, 0u};
        uint32_t sic[4] = {mk_iclo_reparam(c, ic.u0, 0u, 0u, 0u), mk_iclo_const(c, ic.v[1]), 0u,
                           0u};
        res = do_hcomp(c, ic.v[0], face_or(c, f0, f1), mk_sys_iclo(c, ic.v[0], 2u, sf, sic),
                       apply_iclo(c, ic.u1, r_iv));
    } else if (k == ICLO_SQ_S1_TUBE) {
        /* aux=0: hfill_u1_adj(s=u1, ~t); aux=1: ubot(r /\ t) */
        if (ic.aux == 1u)
            res = apply_iclo(c, ic.u2, iv_min(c, ic.u0, r_iv));
        else {
            uint32_t f0 = face_eq0(c, ic.u1), f1 = face_eq1(c, ic.u1);
            uint32_t sf[4] = {f0, f1, 0u, 0u};
            uint32_t sic[4] = {mk_iclo_reparam(c, ic.u2, 0u, 0u, 0u), mk_iclo_const(c, ic.v[1]), 0u,
                               0u};
            res = do_hfill(c, ic.v[0], face_or(c, f0, f1), mk_sys_iclo(c, ic.v[0], 2u, sf, sic),
                           apply_iclo(c, ic.u3, ic.u1), iv_rev(c, r_iv));
        }
    } else if (k == ICLO_PT_TSQUASH_P) {
        /* aux=0: P(sq(r)); aux=1: P(sq(u0 \/ ~r)) */
        uint32_t rv = ic.aux ? iv_max(c, ic.u0, iv_rev(c, r_iv)) : r_iv;
        res = apply_val(c, ic.v[1], do_tsquash(c, ic.v[0], ic.v[2], ic.v[3], rv));
    } else if (k == ICLO_PT_WALL) {
        uint32_t nk = iv_rev(c, r_iv);
        res = do_transp(c, mk_iclo_reparam(c, ic.u0, 1u /* ~k /\ j */, nk, 0u), face_eq1(c, r_iv),
                        ic.v[0]);
    } else if (k == ICLO_IM_B_LINE) {
        /* aux=1: B(i, hp@r); aux=0: transp (j. B(i, hp@(r/\j))) (r=0) b0 */
        Val hpr = do_papp(c, ic.v[1], r_iv);
        if (ic.aux == 1u)
            res = app2(c, IM(ic.u0).B, ic.v[0], hpr);
        else {
            uint32_t b_raw = push_iclo(
                c,
                (IClos){.kind = ICLO_IM_B_LINE, .aux = 1u, .u0 = ic.u0, .v = {ic.v[0], ic.v[1]}});
            res = do_transp(c, mk_iclo_reparam(c, b_raw, 1u, r_iv, 0u), face_eq0(c, r_iv), ic.v[2]);
        }
    } else if (k == ICLO_IM_IDX_LINE) {
        res = app3(c, IM(ic.u0).r, ic.v[0], do_papp(c, ic.v[1], r_iv), apply_iclo(c, ic.u1, r_iv));
    } else if (k == ICLO_IM_TY_AT) {
        res = MKIM(ic.u0, apply_iclo(c, ic.u1, r_iv));
    } else if (k == ICLO_IM_A_IDX_LINE) {
        Val t = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && t.tag == V_IM)
            res = apply_val(c, IM(BX(t).u32).A, BX(t).v[0]);
    } else if (k == ICLO_IM_H_B_LINE) {
        /* aux=1: B(idx, hf(r)); aux=0: transp (l. B(idx, hf(r \/ ~l))) (r=1) b1 */
        if (ic.aux == 1u)
            res = app2(c, IM(ic.u0).B, ic.v[0], apply_iclo(c, ic.u1, r_iv));
        else {
            uint32_t b_raw = push_iclo(
                c,
                (IClos){
                    .kind = ICLO_IM_H_B_LINE, .aux = 1u, .u0 = ic.u0, .u1 = ic.u1, .v = {ic.v[0]}});
            res = do_transp(c, mk_iclo_reparam(c, b_raw, 3u, r_iv, 0u), face_eq1(c, r_iv), ic.v[1]);
        }
    } else if (k == ICLO_IM_TAIL_TY_LINE) {
        Val nidx =
            app3(c, IM(ic.u0).r, ic.v[0], apply_iclo(c, ic.u1, r_iv), apply_iclo(c, ic.u2, r_iv));
        res = MKIM(ic.u0, nidx);
    } else if (k == ICLO_IM_TAIL_COMP_TUBE) {
        res = apply_val(c, do_im_tail(c, apply_iclo(c, ic.u0, r_iv)), apply_iclo(c, ic.u1, r_iv));
    } else if (k == ICLO_IM_FIELD) {
        Val t = whnf(c, apply_iclo(c, ic.u0, r_iv));
        if (ctx_ok(c) && t.tag == V_IM) {
            uint32_t im = BX(t).u32;
            Val idx = BX(t).v[0], hv = apply_iclo(c, ic.u1, r_iv);
            if (ic.aux == 4u)
                res = app2(c, IM(im).B, idx, hv);
            else
                res = MKIM(im, app3(c, IM(im).r, idx, hv, apply_iclo(c, ic.u2, r_iv)));
        }
    } else if (k == ICLO_IM_TAIL_TRANSP_B) {
        uint32_t b_ln =
            push_iclo(c, (IClos){.kind = ICLO_IM_FIELD, .aux = 4u, .u0 = ic.u0, .u1 = ic.u2});
        res = do_transp(c, mk_iclo_reparam(c, b_ln, 3u, r_iv, 0u),
                        face_or(c, ic.u1, face_eq1(c, r_iv)), ic.v[0]);
    } else if (k == ICLO_IM_BISIM_PATH_BK) {
        Val mid = do_transp(c, mk_iclo_reparam(c, ic.u0, 7u, ic.u1, r_iv),
                            face_or(c, face_eq0(c, ic.u1), face_eq1(c, r_iv)), ic.v[0]);
        res = do_transp(c, mk_iclo_reparam(c, ic.u0, 6u, ic.u1, r_iv),
                        face_or(c, face_eq0(c, ic.u1), face_eq1(c, r_iv)), mid);
    } else if (k == ICLO_IM_BISIM_WALL) {
        uint32_t nk = iv_rev(c, r_iv);
        res = do_transp(c, mk_iclo_reparam(c, ic.u0, 1u /* ~k /\ j */, nk, 0u), face_eq1(c, r_iv),
                        ic.v[0]);
    } else if (k == ICLO_IM_BISIM_T_LINE) {
        Val b_t = apply_iclo(c, ic.u1, r_iv);
        res = MKIM(ic.u0, app3(c, IM(ic.u0).r, ic.v[0], do_papp(c, ic.v[1], ic.u2), b_t));
    } else if (k == ICLO_IM_BISIM_RES_LINE) {
        res = apply_val(c, ic.v[0], apply_iclo(c, ic.u0, r_iv));
    }
    leave_st(c);
    return res;
}

static uint32_t act_iw_params(EvalCtx *c, uint32_t iw, const ISub *s) {
    IWParams p = IW(iw);
    p.I = act_val(c, p.I, s);
    p.A = act_val(c, p.A, s);
    p.k_fin = act_val(c, p.k_fin, s);
    p.r_fin = act_val(c, p.r_fin, s);
    p.has_inf = act_val(c, p.has_inf, s);
    p.B = act_val(c, p.B, s);
    p.r_inf = act_val(c, p.r_inf, s);
    return push_iw(c, p);
}
static uint32_t act_im_params(EvalCtx *c, uint32_t im, const ISub *s) {
    IMParams p = IM(im);
    p.I = act_val(c, p.I, s);
    p.A = act_val(c, p.A, s);
    p.B = act_val(c, p.B, s);
    p.r = act_val(c, p.r, s);
    return push_im(c, p);
}
static uint32_t act_po_params(EvalCtx *c, uint32_t po, const ISub *s) {
    POParams p = PO(po);
    p.A = act_val(c, p.A, s);
    p.B = act_val(c, p.B, s);
    p.C = act_val(c, p.C, s);
    p.f = act_val(c, p.f, s);
    p.g = act_val(c, p.g, s);
    return push_po(c, p);
}

static Val act_neut(EvalCtx *c, uint32_t ni, Val ty, const ISub *s) {
    Neut n = c->neuts[ni];
    uint8_t k = n.kind;
    if (k == N_VAR)
        return NVAR(act_val(c, n.v[0], s), n.u32);
    if (k == N_CONST) {
        Val cty = ty.tag ? act_val(c, ty, s)
                         : eval_node(c, 0u, 0u, n.lvls, n.u32, c->slab->imports[n.u32].type_root);
        return neut_v(c, cty, n);
    }
    if (k == N_APP)
        return apply_val(c, act_neut(c, n.n0, ZV, s), act_val(c, n.v[0], s));
    if (k == N_FST || k == N_SND)
        return do_e1(c, k == N_FST ? OP_FST : OP_SND, 0, act_neut(c, n.n0, ZV, s));
    if (k == N_LOWER)
        return do_e1(c, OP_LIFT_LOWER, 0, act_neut(c, n.n0, ZV, s));
    if (k == N_EMPTY_REC || k == N_BOOL_REC || k == N_NAT_REC || k == N_W64_BIN_REC) {
        Val sc = n.aux ? act_val(c, n.v[3], s) : act_neut(c, n.n0, ZV, s);
        uint8_t op = k == N_EMPTY_REC  ? OP_EMPTY_REC
                     : k == N_BOOL_REC ? OP_BOOL_REC
                     : k == N_NAT_REC  ? OP_NAT_REC
                                       : OP_W64_BIN_REC;
        Val a[6] = {act_val(c, n.v[0], s),
                    k == N_EMPTY_REC ? sc : act_val(c, n.v[1], s),
                    k == N_EMPTY_REC ? ZV : act_val(c, n.v[2], s),
                    k == N_EMPTY_REC ? ZV : sc,
                    ZV,
                    ZV};
        return do_elim(c, op, 0u, a);
    }
    if (k == N_IW_REC)
        return do_iw_rec(c, act_val(c, n.v[0], s), n.l0, act_val(c, n.v[1], s),
                         act_neut(c, n.n0, ZV, s));
    if (k == N_J_F || k == N_J_S || k == N_K_S) {
        Val sc = n.aux ? act_val(c, n.v[5], s) : act_neut(c, n.n0, ZV, s);
        uint8_t op = k == N_J_F ? OP_J_F : (k == N_J_S ? OP_J_S : OP_K_S);
        Val a[6] = {act_val(c, n.v[0], s),
                    act_val(c, n.v[1], s),
                    act_val(c, n.v[2], s),
                    act_val(c, n.v[3], s),
                    k == N_K_S ? sc : act_val(c, n.v[4], s),
                    k == N_K_S ? ZV : sc};
        return do_elim(c, op, 0u, a);
    }
    if (k == N_ALU)
        return do_alu(c, n.op, act_val(c, n.v[0], s), act_val(c, n.v[1], s), act_val(c, n.v[2], s));
    if (k == N_SLICE)
        return do_slice(c, n.op, act_val(c, n.v[0], s), act_val(c, n.v[1], s),
                        act_val(c, n.v[2], s));
    if (k == N_VM_PROJ)
        return do_e1(c, n.op, n.aux, act_val(c, n.v[0], s));
    if (k == N_SILVM_STEP || k == N_SILVM_EXEC)
        return do_silvm(c, act_val(c, n.v[0], s), act_val(c, n.v[1], s), act_val(c, n.v[2], s),
                        k == N_SILVM_EXEC, act_val(c, n.v[3], s));
    if (k == N_PAPP)
        return do_papp(c, act_neut(c, n.n0, n.v[0], s), iv_act(c, n.u32, s));
    if (k == N_TRANSP)
        return do_transp(c, act_iclo(c, n.u32, s), face_act(c, n.u32b, s), act_val(c, n.v[0], s));
    if (k == N_UNGLUE) {
        uint32_t npv = face_act(c, n.u32, s);
        uint32_t ne = act_iclo(c, n.u32b, s);
        Val ng = act_neut(c, n.n0, n.v[0], s);
        if (dnf_is_top(c, npv))
            return apply_val(c, do_e1(c, OP_FST, 0, apply_iclo(c, ne, DNF_ZERO)), ng);
        return do_unglue(c, ng);
    }
    if (k == N_IDF_UNBOX)
        return do_id_unbox(c, act_neut(c, n.n0, n.v[0], s));
    if (k == N_PO_REC)
        return do_po_rec(c, act_val(c, n.v[0], s), act_val(c, n.v[1], s), act_val(c, n.v[2], s),
                         act_val(c, n.v[3], s), act_neut(c, n.n0, ZV, s));
    if (k == N_SETQUOT_REC)
        return do_setquot_rec(c, act_val(c, n.v[0], s), act_val(c, n.v[1], s),
                              act_val(c, n.v[2], s), act_val(c, n.v[3], s),
                              act_neut(c, n.n0, ZV, s));
    if (k == N_PROPTRUNC_REC)
        return do_proptrunc_rec(c, act_val(c, n.v[0], s), act_val(c, n.v[1], s),
                                act_val(c, n.v[2], s), act_neut(c, n.n0, ZV, s));
    if (k == N_IM_HEAD)
        return do_im_head(c, act_neut(c, n.n0, n.v[0], s));
    if (k == N_IM_TAIL)
        return do_im_tail(c, act_neut(c, n.n0, n.v[0], s));
    if (k == N_IW_MAP_IH)
        return do_iw_map_ih(c, act_iw_params(c, n.u32, s), act_val(c, n.v[0], s), n.l0,
                            act_val(c, n.v[1], s), act_val(c, n.v[2], s),
                            act_neut(c, n.n0, VI(V_NAT), s), act_val(c, n.v[3], s));
    if (k == N_IW_MAP_INF)
        return do_iw_map_inf(c, act_iw_params(c, n.u32, s), act_val(c, n.v[0], s), n.l0,
                             act_val(c, n.v[1], s), act_val(c, n.v[2], s), act_val(c, n.v[3], s),
                             act_neut(c, n.n0, VI(V_BOOL), s), act_val(c, n.v[4], s));
    /* N_AX: update premises and recompute type if needed */
    Neut nn = n;
    for (uint32_t j = 0u; j < 6u && ctx_ok(c); j++)
        if (nn.v[j].tag)
            nn.v[j] = act_val(c, nn.v[j], s);
    Val nty = ty.tag ? act_val(c, ty, s) : ax_res_ty(c, nn.op, nn.v);
    return neut_v(c, nty, nn);
}

static Val act_val(EvalCtx *c, Val v, const ISub *s) {
    if (!v.tag || !s->changed || !(val_dmask(c, v) & s->changed) || !ctx_ok(c))
        return v;
    if (!enter_step(c))
        return ZV;
    Val res = v;
    uint8_t tg = v.tag;
    if (tg <= V_SORT || tg == V_ITYPE || tg == V_FTYPE) {
        res = v;
    } else if (tg == V_IVAL) {
        res = V_IV(iv_act(c, v.idx, s));
    } else if (tg == V_FACE) {
        res = V_FC(face_act(c, v.idx, s));
    } else if (tg == V_PI || tg == V_LAM || tg == V_SIGMA) {
        VBox b = BX(v);
        b.v[0] = act_val(c, b.v[0], s);
        b.clo = act_clo(c, b.clo, s);
        res = box_v(c, tg, b);
    } else if (tg == V_PAIR || tg == V_SUCC || tg == V_IDF || tg == V_REFL_F || tg == V_EQS ||
               tg == V_REFL_S || tg == V_LIFT || tg == V_LIFT_INTRO || tg == V_PO_INL ||
               tg == V_PO_INR || tg == V_SETQUOT || tg == V_QMK || tg == V_PROPTRUNC ||
               tg == V_TMK) {
        VBox b = BX(v);
        for (uint32_t j = 0u; j < 4u && ctx_ok(c); j++)
            if (b.v[j].tag)
                b.v[j] = act_val(c, b.v[j], s);
        res = box_v(c, tg, b);
    } else if (tg == V_IW) {
        VBox b = BX(v);
        res = MKIW(act_iw_params(c, b.u32, s), act_val(c, b.v[0], s));
    } else if (tg == V_SUP) {
        VBox b = BX(v);
        b.u32 = act_iw_params(c, b.u32, s);
        for (uint32_t j = 0u; j < 4u && ctx_ok(c); j++)
            b.v[j] = act_val(c, b.v[j], s);
        res = box_v(c, V_SUP, b);
    } else if (tg == V_MK_VM_STATE) {
        VMStateBox m = c->vms[v.idx];
        Val nr[16];
        for (uint32_t k = 0u; k < 16u && ctx_ok(c); k++)
            nr[k] = act_val(c, m.r[k], s);
        res = mk_vm_box(c, act_val(c, m.pc, s), act_val(c, m.status, s), nr, act_val(c, m.mem, s));
    } else if (tg == V_DEF_LAZY) {
        VBox b = BX(v);
        uint32_t sp = (uint32_t)v.data, nsp = 0u;
        if (sp) {
            uint32_t sl = c->spines[sp].len;
            Val *args = (Val *)malloc((size_t)sl * sizeof(Val));
            if (!args) {
                leave_st(c);
                return ctx_err(c, PH_IO, 105u), ZV;
            }
            for (uint32_t k = sl, w = sp; k; k--, w = c->spines[w].prev)
                args[k - 1u] = c->spines[w].val;
            for (uint32_t k = 0u; k < sl && ctx_ok(c); k++)
                nsp = list_push(c, false, nsp, act_val(c, args[k], s));
            free(args);
        }
        Val nv = box_v(c, V_DEF_LAZY, b);
        nv.data = (uint64_t)nsp;
        res = nv;
    } else if (tg == V_BUILTIN) {
        VBox b = BX(v);
        uint8_t k = b.aux;
        if (k == BI_PI_TRANSP) {
            b.u32 = act_iclo(c, b.u32, s);
            b.u32b = face_act(c, b.u32b, s);
        } else if (k == BI_PI_HCOMP) {
            b.u32 = face_act(c, b.u32, s);
            b.u32b = act_iclo(c, b.u32b, s);
        } else if (k == BI_IM_COREC_TAIL) {
            b.u32 = act_im_params(c, b.u32, s);
        } else if (k == BI_IM_HCOMP_TAIL) {
            b.u32 = act_im_params(c, b.u32, s);
            b.u32b = face_act(c, b.u32b, s);
            b.u32c = act_iclo(c, b.u32c, s);
        } else if (k == BI_IM_TRANSP_TAIL) {
            b.u32 = act_iclo(c, b.u32, s);
            b.u32b = face_act(c, b.u32b, s);
        } else if (k == BI_IM_BISIM_TAIL) {
            b.u32 = act_im_params(c, b.u32, s);
            b.u32b = iv_act(c, b.u32b, s);
            b.clo.v[0] = act_val(c, b.clo.v[0], s);
        } else if (k == BI_CHFIN_STEP || k == BI_CHFIN_STEP2 || k == BI_IHFIN_MOTIVE ||
                   k == BI_IHINF_MOTIVE || k == BI_IHINF_TRUE || k == BI_INF_IH) {
            b.u32 = act_iw_params(c, b.u32, s);
        }
        for (uint32_t j = 0u; j < 6u && ctx_ok(c); j++)
            if (b.v[j].tag)
                b.v[j] = act_val(c, b.v[j], s);
        res = box_v(c, V_BUILTIN, b);
    } else if (tg == V_NEUTRAL) {
        VBox b = BX(v);
        res = act_neut(c, b.u32, b.v[0], s);
    } else if (tg == V_PATH) {
        VBox b = BX(v);
        res = mk_path(c, act_iclo(c, b.u32, s), act_val(c, b.v[0], s), act_val(c, b.v[1], s));
    } else if (tg == V_PLAM) {
        VBox b = BX(v);
        res = mk_plam(c, act_iclo(c, b.u32, s), act_iclo(c, b.u32b, s));
    } else if (tg == V_SYS) {
        SysBox sb = c->syss[v.idx];
        uint32_t nphi[MAX_SYS_BRANCHES], nth[MAX_SYS_BRANCHES];
        for (uint8_t j = 0u; j < sb.count && ctx_ok(c); j++) {
            nphi[j] = face_act(c, sb.phi[j], s);
            nth[j] = act_iclo(c, sb.th[j], s);
        }
        res = do_sys(c, act_val(c, sb.ty, s), sb.count, nphi, nth);
    } else if (tg == V_GLUE) {
        VBox b = BX(v);
        res = do_glue_ty(c, act_val(c, b.v[0], s), face_act(c, b.u32, s), act_iclo(c, b.u32b, s),
                         act_iclo(c, b.u32c, s));
    } else if (tg == V_GLUE_INTRO) {
        VBox b = BX(v);
        res = do_glue_intro(c, act_val(c, b.v[0], s), face_act(c, b.u32, s), act_iclo(c, b.u32b, s),
                            act_iclo(c, b.u32c, s), act_iclo(c, b.clo.node_idx, s),
                            act_val(c, b.v[1], s));
    } else if (tg == V_IDF_BOX) {
        VBox b = BX(v);
        res = do_id_box(c, act_val(c, b.v[0], s), act_val(c, b.v[1], s), act_val(c, b.v[2], s),
                        face_act(c, b.u32, s), act_val(c, b.v[3], s));
    } else if (tg == V_HCOMP) {
        VBox b = BX(v);
        res = do_hcomp(c, act_val(c, b.v[0], s), face_act(c, b.u32, s), act_iclo(c, b.u32b, s),
                       act_val(c, b.v[1], s));
    } else if (tg == V_PUSHOUT) {
        res = mk_bx(c, V_PUSHOUT, act_po_params(c, BX(v).u32, s), ZV, ZV, ZV);
    } else if (tg == V_PO_PUSH) {
        VBox b = BX(v);
        res = do_po_push(c, act_val(c, b.v[0], s), act_val(c, b.v[1], s), iv_act(c, b.u32, s));
    } else if (tg == V_QEQ) {
        VBox b = BX(v);
        res = do_qeq(c, act_val(c, b.v[0], s), act_val(c, b.v[1], s), act_val(c, b.v[2], s),
                     act_val(c, b.v[3], s), iv_act(c, b.u32, s));
    } else if (tg == V_QTRUNC) {
        VBox b = BX(v);
        res = do_qtrunc(c, act_val(c, b.v[0], s), act_val(c, b.v[1], s), act_val(c, b.v[2], s),
                        act_val(c, b.v[3], s), act_val(c, b.v[4], s), iv_act(c, b.u32, s),
                        iv_act(c, b.u32b, s));
    } else if (tg == V_TSQUASH) {
        VBox b = BX(v);
        res = do_tsquash(c, act_val(c, b.v[0], s), act_val(c, b.v[1], s), act_val(c, b.v[2], s),
                         iv_act(c, b.u32, s));
    } else if (tg == V_IM) {
        VBox b = BX(v);
        res = MKIM(act_im_params(c, b.u32, s), act_val(c, b.v[0], s));
    } else if (tg == V_IM_COREC) {
        VBox b = BX(v);
        b.u32 = act_im_params(c, b.u32, s);
        for (uint32_t j = 0u; j < 5u && ctx_ok(c); j++)
            b.v[j] = act_val(c, b.v[j], s);
        res = box_v(c, V_IM_COREC, b);
    } else if (tg == V_IM_BISIM) {
        VBox b = BX(v);
        uint32_t im = act_im_params(c, b.u32, s);
        res =
            do_im_bisim_at(c, MKIM(im, act_val(c, b.v[0], s)), act_val(c, b.v[1], s),
                           act_val(c, b.v[2], s), act_val(c, b.v[3], s), act_val(c, b.v[4], s),
                           act_val(c, b.v[5], s), act_val(c, b.clo.v[0], s), iv_act(c, b.u32b, s));
    } else if (tg == V_TRANSP_IM) {
        VBox b = BX(v);
        res = do_transp(c, act_iclo(c, b.u32, s), face_act(c, b.u32b, s), act_val(c, b.v[0], s));
    }
    leave_st(c);
    return res;
}

/* Module A eliminators (with Swan IdBox J_f & IW^f VHComp extensions) */
static Val do_elim(EvalCtx *c, uint8_t op, uint8_t aux, const Val a[6]) {
    if (!enter_step(c))
        return ZV;
    Val res = ZV;
    if (op == OP_FST || op == OP_SND) {
        Val wp = whnf(c, a[0]);
        if (ctx_ok(c) && wp.tag == V_PAIR)
            res = BX(wp).v[op == OP_SND];
        else if (ctx_ok(c) && wp.tag == V_NEUTRAL) {
            VBox wb = BX(wp);
            Val pt = whnf(c, wb.v[0]);
            if (ctx_ok(c) && pt.tag == V_SIGMA) {
                VBox pb = BX(pt);
                res = MK_N3(op == OP_FST ? pb.v[0] : apply_clo(c, pb.clo, do_e1(c, OP_FST, 0, wp)),
                            op == OP_FST ? N_FST : N_SND, wb.u32, ZV, ZV, ZV);
            }
        }
    } else if (op == OP_LIFT_LOWER) {
        Val we = whnf(c, a[0]);
        if (ctx_ok(c) && we.tag == V_LIFT_INTRO)
            res = BX(we).v[1];
        else if (ctx_ok(c) && we.tag == V_NEUTRAL) {
            VBox wb = BX(we);
            Val et = whnf(c, wb.v[0]);
            if (ctx_ok(c) && et.tag == V_LIFT)
                res = MK_N3(BX(et).v[0], N_LOWER, wb.u32, ZV, ZV, ZV);
        }
    } else if (op == OP_EMPTY_REC || op == OP_BOOL_REC || op == OP_NAT_REC ||
               op == OP_W64_BIN_REC) {
        Val w = whnf(c, a[op == OP_EMPTY_REC ? 1 : 3]);
        if (!ctx_ok(c))
            res = ZV;
        else if (op == OP_BOOL_REC && (w.tag == V_FALSE || w.tag == V_TRUE))
            res = a[w.tag == V_FALSE ? 1 : 2];
        else if (op == OP_NAT_REC && w.tag == V_ZERO)
            res = a[1];
        else if (op == OP_NAT_REC && w.tag == V_SUCC) {
            Val k = BX(w).v[0];
            res = app2(c, a[2], k, do_elim(c, OP_NAT_REC, 0, (Val[6]){a[0], a[1], a[2], k}));
        } else if (op == OP_W64_BIN_REC && w.tag == V_W64_LIT)
            res = !w.data ? a[1]
                          : app3(c, a[2], w, mk_bx(c, V_REFL_F, 0u, VI(V_BOOL), VI(V_FALSE), ZV),
                                 do_elim(c, OP_W64_BIN_REC, 0,
                                         (Val[6]){a[0], a[1], a[2], W64(w.data >> 1)}));
        else if (w.tag == V_NEUTRAL || w.tag == V_HCOMP) {
            uint32_t wn = w.tag == V_NEUTRAL ? BX(w).u32 : 0u;
            uint8_t nk = op == OP_EMPTY_REC  ? N_EMPTY_REC
                         : op == OP_BOOL_REC ? N_BOOL_REC
                         : op == OP_NAT_REC  ? N_NAT_REC
                                             : N_W64_BIN_REC;
            res = mk_nf(c, apply_val(c, a[0], w), nk, 0u, w.tag == V_HCOMP ? 1u : 0u, 0u, wn, L0,
                        a[0], op == OP_EMPTY_REC ? ZV : a[1], op == OP_EMPTY_REC ? ZV : a[2],
                        w.tag == V_HCOMP ? w : ZV, ZV);
        }
    } else if (op == OP_J_F || op == OP_J_S || op == OP_K_S) {
        Val wp = whnf(c, a[op == OP_K_S ? 4 : 5]);
        uint8_t nk = op == OP_J_F ? N_J_F : (op == OP_J_S ? N_J_S : N_K_S);
        if (ctx_ok(c) && wp.tag == (op == OP_J_F ? V_REFL_F : V_REFL_S))
            res = a[3];
        else if (ctx_ok(c) && op == OP_J_F && wp.tag == V_IDF_BOX) {
            /* R-B-SWAN-J-BETA */
            VBox wb = BX(wp);
            uint32_t sj = push_iclo(
                c, (IClos){.kind = ICLO_SWAN_J, .u0 = wb.u32, .v = {a[0], a[1], a[2], wb.v[3]}});
            res = do_transp(c, sj, wb.u32, a[3]);
        } else if (ctx_ok(c) && (wp.tag == V_NEUTRAL || wp.tag == V_HCOMP)) {
            uint32_t wn = wp.tag == V_NEUTRAL ? BX(wp).u32 : 0u;
            res = mk_nf(c, op == OP_K_S ? apply_val(c, a[2], wp) : app2(c, a[2], a[4], wp), nk, 0u,
                        wp.tag == V_HCOMP ? 1u : 0u, 0u, wn, L0, a[0], a[1], a[2], a[3],
                        op == OP_K_S ? ZV : a[4]);
            if (ctx_ok(c) && wp.tag == V_HCOMP)
                c->neuts[BX(res).u32].v[5] = wp;
        }
    } else {
        Val ws = whnf(c, a[0]);
        if (ctx_ok(c) && ws.tag == V_MK_VM_STATE) {
            VMStateBox vb = c->vms[ws.idx];
            res = op == OP_VM_PC       ? vb.pc
                  : op == OP_VM_STATUS ? vb.status
                  : op == OP_VM_REG    ? vb.r[aux]
                                       : vb.mem;
        } else if (ctx_ok(c))
            res = mk_nf(c, VI(op == OP_VM_MEM ? V_WORD_SLICE : V_WORD64), N_VM_PROJ, op, aux, 0u,
                        0u, L0, ws, ZV, ZV, ZV, ZV);
    }
    leave_st(c);
    return res;
}

static Val do_iw_map_ih(EvalCtx *c, uint32_t iw, Val P, Level w, Val st, Val r, Val n, Val cf) {
    if (!enter_step(c))
        return ZV;
    Val wn = whnf(c, n), res = ZV;
    if (ctx_ok(c) && wn.tag == V_ZERO)
        res = mk_unit_at(c, IW(iw).stage, w, true);
    else if (ctx_ok(c) && wn.tag == V_SUCC) {
        Val m = BX(wn).v[0], f = do_iw_rec(c, P, w, st, do_e1(c, OP_FST, 0, cf));
        res = mk_bx(c, V_PAIR, 0u, f, do_iw_map_ih(c, iw, P, w, st, r, m, do_e1(c, OP_SND, 0, cf)),
                    ZV);
    } else if (ctx_ok(c) && wn.tag == V_NEUTRAL) {
        uint32_t nn = BX(wn).u32;
        res = mk_nf(c, iw_ihfin_at(c, iw, P, w, r, wn, cf), N_IW_MAP_IH, 0u, 0u, iw, nn, w, P, st,
                    r, cf, ZV);
    }
    leave_st(c);
    return res;
}
static Val do_iw_map_inf(EvalCtx *c, uint32_t iw, Val P, Level w, Val st, Val iv, Val av, Val hi,
                         Val ci) {
    if (!enter_step(c))
        return ZV;
    Val wh = whnf(c, hi), res = ZV;
    if (ctx_ok(c)) {
        Level wi = lvl_max(c, IW(iw).u_B, w);
        if (wh.tag == V_FALSE)
            res = mk_unit_at(c, IW(iw).stage, wi, true);
        else if (wh.tag == V_TRUE)
            res = BI(BI_INF_IH, iw, w, P, st, ci);
        else if (wh.tag == V_NEUTRAL) {
            uint32_t nh = BX(wh).u32;
            res = mk_nf(c, iw_ihinf(c, iw, P, w, iv, av, ci), N_IW_MAP_INF, 0u, 0u, iw, nh, w, P,
                        st, iv, av, ci);
        }
    }
    leave_st(c);
    return res;
}
static Val do_iw_rec(EvalCtx *c, Val P, Level w, Val st, Val wv) {
    if (!enter_step(c))
        return ZV;
    Val ww = whnf(c, wv), res = ZV;
    if (ctx_ok(c) && ww.tag == V_SUP) {
        VBox sb = BX(ww);
        uint32_t iw = sb.u32;
        IWParams ip = IW(iw);
        Val iv = sb.v[0], av = sb.v[1], cf = sb.v[2], ci = sb.v[3];
        Val ihf =
            do_iw_map_ih(c, iw, P, w, st, app2(c, ip.r_fin, iv, av), app2(c, ip.k_fin, iv, av), cf);
        Val ihi = do_iw_map_inf(c, iw, P, w, st, iv, av, app2(c, ip.has_inf, iv, av), ci);
        res = app3(c, app3(c, st, iv, av, cf), ci, ihf, ihi);
    } else if (ctx_ok(c) && ww.tag == V_HCOMP && BX(ww).v[0].tag == V_IW) {
        VBox hb = BX(ww);
        Val wt = hb.v[0], idx = BX(wt).v[0];
        uint32_t hf = push_iclo(
            c, (IClos){.kind = ICLO_HFILL_LINE, .u0 = hb.u32, .u1 = hb.u32b, .v = {wt, hb.v[1]}});
        uint32_t ty_ln =
            push_iclo(c, (IClos){.kind = ICLO_HIT_REC_TY, .aux = 1u, .u0 = hf, .v = {P, idx}});
        uint32_t tb = push_iclo(
            c, (IClos){.kind = ICLO_HIT_REC_VAL, .aux = 3u, .u0 = hb.u32b, .l0 = w, .v = {P, st}});
        res = do_comp(c, ty_ln, DNF_ZERO, hb.u32, tb, do_iw_rec(c, P, w, st, hb.v[1]));
    } else if (ctx_ok(c) && ww.tag == V_NEUTRAL) {
        VBox wb = BX(ww);
        Val wt = whnf(c, wb.v[0]);
        if (ctx_ok(c) && wt.tag == V_IW) {
            VBox tb = BX(wt);
            res = mk_nf(c, app2(c, P, tb.v[0], ww), N_IW_REC, 0u, 0u, tb.u32, wb.u32, w, P, st, ZV,
                        ZV, ZV);
        }
    }
    leave_st(c);
    return res;
}

static Val do_alu(EvalCtx *c, uint8_t op, Val a, Val b, Val d) {
    if (!enter_step(c))
        return ZV;
    uint8_t ar = op_arity(op);
    Val wa = whnf(c, a), wb = ar >= 2u ? whnf(c, b) : ZV, wd = ar >= 3u ? whnf(c, d) : ZV, res = ZV;
    if (ctx_ok(c)) {
        if (wa.tag == V_W64_LIT && (ar < 2u || wb.tag == V_W64_LIT) &&
            (ar < 3u || wd.tag == V_W64_LIT)) {
            uint64_t r = alu_lit(op, wa.data, wb.data, wd.data);
            res = op >= OP_W64_EQ ? VI(r ? V_TRUE : V_FALSE) : W64(r);
        } else
            res = mk_nf(c, VI(op >= OP_W64_EQ ? V_BOOL : V_WORD64), N_ALU, op, 0u, 0u, 0u, L0, wa,
                        wb, wd, ZV, ZV);
    }
    leave_st(c);
    return res;
}
static Val do_slice(EvalCtx *c, uint8_t op, Val a, Val b, Val d) {
    if (!enter_step(c))
        return ZV;
    Val wa = whnf(c, a), wb = (op == OP_SLICE_GET || op == OP_SLICE_SET) ? whnf(c, b) : ZV;
    Val wd = op == OP_SLICE_SET ? whnf(c, d) : ZV, res = ZV;
    if (ctx_ok(c)) {
        if (op == OP_SLICE_LEN && wa.tag == V_SLICE_LIT)
            res = W64(wa.idx);
        else if (op == OP_SLICE_GET && wa.tag == V_SLICE_LIT && wb.tag == V_W64_LIT)
            res = W64(wb.data < (uint64_t)wa.idx ? slice_at(c, wa, (uint32_t)wb.data) : 0ULL);
        else if (op == OP_SLICE_SET && wa.tag == V_SLICE_LIT && wb.tag == V_W64_LIT &&
                 wd.tag == V_W64_LIT) {
            uint32_t doff = 0u;
            if (wb.data >= (uint64_t)wa.idx)
                res = wa;
            else if (slice_alloc(c, wa.idx, &doff)) {
                for (uint32_t k = 0u; k < wa.idx; k++)
                    c->dyn_words[doff + k] = slice_at(c, wa, k);
                c->dyn_words[doff + (uint32_t)wb.data] = wd.data;
                res = (Val){V_SLICE_LIT, 1u, 0u, wa.idx, (uint64_t)doff};
            }
        } else if (op == OP_SLICE_ZERO && wa.tag == V_W64_LIT) {
            uint32_t m = wa.data > MAX_SLICE_WORDS ? MAX_SLICE_WORDS : (uint32_t)wa.data, doff = 0u;
            if (slice_alloc(c, m, &doff)) {
                if (m)
                    safe_memset(c->dyn_words + doff, 0, (size_t)m * sizeof(uint64_t));
                res = (Val){V_SLICE_LIT, 1u, 0u, m, (uint64_t)doff};
            }
        } else
            res = mk_nf(c, VI((op == OP_SLICE_LEN || op == OP_SLICE_GET) ? V_WORD64 : V_WORD_SLICE),
                        N_SLICE, op, 0u, 0u, 0u, L0, wa, wb, wd, ZV, ZV);
    }
    leave_st(c);
    return res;
}

static bool get_gnd_vm(EvalCtx *c, Val wst, uint64_t *pc, uint64_t *st, uint64_t r[16], Val *mem) {
    if (wst.tag != V_MK_VM_STATE)
        return false;
    VMStateBox vb = c->vms[wst.idx];
    Val wpc = whnf(c, vb.pc), ws = whnf(c, vb.status), wm = whnf(c, vb.mem);
    if (!ctx_ok(c) || wpc.tag != V_W64_LIT || ws.tag != V_W64_LIT || wm.tag != V_SLICE_LIT)
        return false;
    for (uint32_t k = 0u; k < 16u; k++) {
        Val wr = whnf(c, vb.r[k]);
        if (!ctx_ok(c) || wr.tag != V_W64_LIT)
            return false;
        r[k] = wr.data;
    }
    return (*pc = wpc.data), (*st = ws.data), (*mem = wm), true;
}
static bool silvm_native_step(EvalCtx *c, Val wp, Val wi, uint64_t *pc, uint64_t *st,
                              uint64_t r[16], Val *mem, bool *mm, uint32_t *doff) {
    uint64_t w = *pc < (uint64_t)wp.idx ? slice_at(c, wp, (uint32_t)(*pc)) : 0ULL,
             imm = w & 0x3FFFFFFFFFULL;
    uint32_t op = (uint32_t)(w >> 58), rd1 = (uint32_t)((w >> 54) & 15u),
             rd2 = (uint32_t)((w >> 50) & 15u);
    if (*pc >= (uint64_t)wp.idx || op >= 21u || (w & VM_MASK[op]))
        return (*st = 2ULL), true;
    uint64_t v1 = r[(w >> 46) & 15u], v2 = r[(w >> 42) & 15u], v3 = r[(w >> 38) & 15u];
    if (op <= 12u) {
        r[rd1] = alu_lit(VM_ALU[op], v1, v2, v3);
        (*pc)++;
        if (op < 4u)
            r[rd2] = alu_lit((uint8_t)(VM_ALU[op] + 1u), v1, v2, v3);
    } else if (op == 13u || op == 14u) {
        Val src = op == 13u ? wi : *mem;
        if (v1 < (uint64_t)src.idx) {
            r[rd1] = slice_at(c, src, (uint32_t)v1);
            (*pc)++;
        } else
            *st = 2ULL;
    } else if (op == 15u) {
        if (v1 >= (uint64_t)mem->idx)
            *st = 2ULL;
        else {
            if (!(*mm)) {
                if (!slice_alloc(c, mem->idx, doff))
                    return false;
                for (uint32_t k = 0u; k < mem->idx; k++)
                    c->dyn_words[*doff + k] = slice_at(c, *mem, k);
                *mem = (Val){V_SLICE_LIT, 1u, 0u, mem->idx, (uint64_t)(*doff)};
                *mm = true;
            }
            c->dyn_words[*doff + (uint32_t)v1] = v2;
            (*pc)++;
        }
    } else if (op <= 18u) {
        r[rd1] = op == 16u ? (uint64_t)wi.idx : op == 17u ? (uint64_t)mem->idx : imm;
        (*pc)++;
    } else if (op == 19u)
        *pc = v1 ? imm : (*pc + 1ULL);
    else
        *st = 1ULL;
    return true;
}
static Val silvm_sym_step(EvalCtx *c, Val wp, Val inp, Val wst, uint64_t pcv) {
    VMStateBox vb = c->vms[wst.idx];
    Val r[16], mem = vb.mem;
    safe_memcpy(r, vb.r, sizeof(r));
    uint64_t w = pcv < (uint64_t)wp.idx ? slice_at(c, wp, (uint32_t)pcv) : 0ULL;
    uint32_t op = (uint32_t)(w >> 58), rd1 = (uint32_t)((w >> 54) & 15u),
             rd2 = (uint32_t)((w >> 50) & 15u);
    if (pcv >= (uint64_t)wp.idx || op >= 21u || (w & VM_MASK[op]))
        return mk_vm_box(c, W64(pcv), W64(2), r, mem);
    Val v1 = r[(w >> 46) & 15u], v2 = r[(w >> 42) & 15u], v3 = r[(w >> 38) & 15u];
    Val pcn = W64(pcv + 1ULL), stn = W64(0);
    if (op <= 12u) {
        Val d1 = do_alu(c, VM_ALU[op], v1, v2, v3);
        r[rd1] = op >= 11u ? bool_to_w64(c, d1) : d1;
        if (op < 4u)
            r[rd2] = do_alu(c, (uint8_t)(VM_ALU[op] + 1u), v1, v2, v3);
    } else if (op <= 15u) {
        Val src = op == 13u ? inp : mem;
        Val ok =
            bool_to_w64(c, do_alu(c, OP_W64_LT, v1, do_slice(c, OP_SLICE_LEN, src, ZV, ZV), ZV));
        pcn = do_alu(c, OP_W64_CMOV, ok, pcn, W64(pcv));
        stn = do_alu(c, OP_W64_CMOV, ok, stn, W64(2));
        if (op == 15u)
            mem = do_slice(c, OP_SLICE_SET, mem, v1, v2);
        else
            r[rd1] = do_alu(c, OP_W64_CMOV, ok, do_slice(c, OP_SLICE_GET, src, v1, ZV), r[rd1]);
    } else if (op <= 18u)
        r[rd1] = op == 18u ? W64(w & 0x3FFFFFFFFFULL)
                           : do_slice(c, OP_SLICE_LEN, op == 16u ? inp : mem, ZV, ZV);
    else if (op == 19u)
        pcn = do_alu(c, OP_W64_CMOV, v1, W64(w & 0x3FFFFFFFFFULL), pcn);
    else {
        pcn = W64(pcv);
        stn = W64(1);
    }
    return mk_vm_box(c, pcn, stn, r, mem);
}
static Val do_silvm(EvalCtx *c, Val prog, Val inp, Val st, bool is_exec, Val gas) {
    if (!enter_step(c))
        return ZV;
    Val wg = is_exec ? whnf(c, gas) : W64(1), res = ZV;
    if (is_exec && ctx_ok(c) && wg.tag == V_W64_LIT && !wg.data)
        res = st;
    else if (ctx_ok(c)) {
        Val wst = whnf(c, st),
            ws = (ctx_ok(c) && wst.tag == V_MK_VM_STATE) ? whnf(c, c->vms[wst.idx].status) : ZV;
        bool done = false;
        if (ctx_ok(c) && ws.tag == V_W64_LIT && ws.data) {
            res = wst;
            done = true;
        } else if (ctx_ok(c) && (!is_exec || wg.tag == V_W64_LIT)) {
            Val wp = (!is_exec || !c->ictx_len) ? whnf(c, prog) : ZV,
                wi = !c->ictx_len ? whnf(c, inp) : ZV, mem = ZV;
            uint64_t pc = 0ULL, sn = 0ULL, rr[16];
            if (!c->ictx_len && ctx_ok(c) && wp.tag == V_SLICE_LIT && wi.tag == V_SLICE_LIT &&
                get_gnd_vm(c, wst, &pc, &sn, rr, &mem)) {
                bool mm = false;
                uint32_t doff = 0u;
                for (uint64_t rem = wg.data; rem && !sn && ctx_ok(c); rem--)
                    if (c->slab_vm_steps >= MAX_SLAB_VM_STEPS)
                        ctx_err(c, PH_BUDGET, 805u);
                    else {
                        c->slab_vm_steps++;
                        silvm_native_step(c, wp, wi, &pc, &sn, rr, &mem, &mm, &doff);
                    }
                Val vr[16];
                for (uint32_t k = 0u; k < 16u; k++)
                    vr[k] = W64(rr[k]);
                res = ctx_ok(c) ? mk_vm_box(c, W64(pc), W64(sn), vr, mem) : ZV;
                done = true;
            } else if (is_exec && ctx_ok(c)) {
                Val h = W64(wg.data >> 1),
                    s2 = do_silvm(c, prog, inp, do_silvm(c, prog, inp, st, true, h), true, h);
                res = (wg.data & 1ULL) ? do_silvm(c, prog, inp, s2, false, ZV) : s2;
                done = true;
            } else if (!is_exec && ctx_ok(c) && wp.tag == V_SLICE_LIT && wst.tag == V_MK_VM_STATE) {
                Val wpc = whnf(c, c->vms[wst.idx].pc);
                if (ctx_ok(c) && wpc.tag == V_W64_LIT && ws.tag == V_W64_LIT && !ws.data) {
                    res = silvm_sym_step(c, wp, inp, wst, wpc.data);
                    done = true;
                }
            }
        }
        if (!done && ctx_ok(c))
            res = mk_nf(c, VI(V_VM_STATE), is_exec ? N_SILVM_EXEC : N_SILVM_STEP,
                        is_exec ? OP_SILVM_EXEC : OP_SILVM_STEP, 0u, 0u, 0u, L0, prog, inp, st, wg,
                        ZV);
    }
    leave_st(c);
    return res;
}

/* Module B Cubical Operations: Systems, Path, hfill, comp, transp, hcomp, Glue, Swan, HITs, IM */
static Val do_sys(EvalCtx *c, Val ty, uint8_t cnt, const uint32_t phi[MAX_SYS_BRANCHES],
                  const uint32_t th[MAX_SYS_BRANCHES]) {
    if (!enter_step(c))
        return ZV;
    Val res = ZV;
    bool hit = false;
    for (uint8_t k = 0u; k < cnt && ctx_ok(c); k++) {
        if (dnf_is_top(c, phi[k])) {
            res = apply_iclo(c, th[k], DNF_ZERO);
            hit = true;
            break;
        }
    }
    if (!hit && ctx_ok(c)) {
        SysBox sb = {.ty = ty, .count = 0u, .dmask = dmask_cur(c) | val_dmask(c, ty)};
        for (uint8_t k = 0u; k < cnt; k++) {
            if (!dnf_is_bot(c, phi[k])) {
                sb.phi[sb.count] = phi[k];
                sb.th[sb.count] = th[k];
                sb.dmask |= dnf_dmask(c, phi[k]) | c->iclos[th[k]].dmask;
                sb.count++;
            }
        }
        if (grow_slot(c, (void **)&c->syss, &c->syss_cap, &c->syss_len, sizeof(SysBox), true)) {
            uint32_t si = c->syss_len - 1u;
            c->syss[si] = sb;
            res = (Val){V_SYS, 0u, 0u, si, 0ULL};
        }
    }
    leave_st(c);
    return res;
}
static Val do_papp(EvalCtx *c, Val p, uint32_t r_iv) {
    if (!enter_step(c))
        return ZV;
    Val wp = whnf(c, p), res = ZV;
    if (!ctx_ok(c))
        res = ZV;
    else if (wp.tag == V_PLAM)
        res = apply_iclo(c, BX(wp).u32b, r_iv);
    else if (wp.tag == V_NEUTRAL) {
        VBox wb = BX(wp);
        Val pt = whnf(c, wb.v[0]);
        if (ctx_ok(c) && pt.tag == V_PATH) {
            if (dnf_is_bot(c, r_iv))
                res = BX(pt).v[0];
            else if (dnf_is_top(c, r_iv))
                res = BX(pt).v[1];
            else
                res = mk_nf(c, apply_iclo(c, BX(pt).u32, r_iv), N_PAPP, 0u, 0u, r_iv, wb.u32, L0,
                            pt, ZV, ZV, ZV, ZV);
        }
    } else if (wp.tag == V_SYS) {
        SysBox sb = c->syss[wp.idx];
        uint32_t nth[MAX_SYS_BRANCHES];
        for (uint8_t k = 0u; k < sb.count && ctx_ok(c); k++)
            nth[k] = push_iclo(
                c, (IClos){.kind = ICLO_PATH_HCOMP, .aux = 1u, .u0 = sb.th[k], .u1 = r_iv});
        res = do_sys(c, ZV, sb.count, sb.phi, nth);
    }
    leave_st(c);
    return res;
}
static Val do_hfill(EvalCtx *c, Val ty, uint32_t phi, uint32_t u_iclo, Val u0, uint32_t r_iv) {
    if (dnf_is_bot(c, r_iv))
        return u0;
    if (dnf_is_top(c, r_iv))
        return do_hcomp(c, ty, phi, u_iclo, u0);
    if (dnf_is_top(c, phi))
        return apply_iclo(c, u_iclo, r_iv);
    uint32_t ft = push_iclo(
        c, (IClos){.kind = ICLO_HFILL_TUBE, .u0 = phi, .u1 = u_iclo, .u2 = r_iv, .v = {ty, u0}});
    return do_hcomp(c, ty, face_or(c, phi, face_eq0(c, r_iv)), ft, u0);
}
static Val do_comp(EvalCtx *c, uint32_t a_iclo, uint32_t phi_c, uint32_t phi_s, uint32_t u_iclo,
                   Val u0) {
    if (dnf_is_top(c, phi_s))
        return apply_iclo(c, u_iclo, DNF_ONE);
    Val a1 = apply_iclo(c, a_iclo, DNF_ONE);
    Val b0 = do_transp(c, a_iclo, phi_c, u0);
    uint32_t tb =
        push_iclo(c, (IClos){.kind = ICLO_COMP_TUBE, .u0 = a_iclo, .u1 = phi_c, .u2 = u_iclo});
    return do_hcomp(c, a1, phi_s, tb, b0);
}
static Val do_glue_ty(EvalCtx *c, Val A, uint32_t phi, uint32_t t_th, uint32_t e_th) {
    if (!enter_step(c))
        return ZV;
    Val res = dnf_is_top(c, phi)
                  ? apply_iclo(c, t_th, DNF_ZERO)
                  : box_v(c, V_GLUE, (VBox){.u32 = phi, .u32b = t_th, .u32c = e_th, .v = {A}});
    leave_st(c);
    return res;
}
static Val do_glue_intro(EvalCtx *c, Val A, uint32_t phi, uint32_t t_th, uint32_t e_th,
                         uint32_t tv_th, Val a) {
    if (!enter_step(c))
        return ZV;
    Val res = dnf_is_top(c, phi) ? apply_iclo(c, tv_th, DNF_ZERO)
                                 : box_v(c, V_GLUE_INTRO,
                                         (VBox){.u32 = phi,
                                                .u32b = t_th,
                                                .u32c = e_th,
                                                .v = {A, a},
                                                .clo = {.node_idx = tv_th}});
    leave_st(c);
    return res;
}
static Val do_unglue(EvalCtx *c, Val g) {
    if (!enter_step(c))
        return ZV;
    Val wg = whnf(c, g), res = ZV;
    if (ctx_ok(c) && wg.tag == V_GLUE_INTRO)
        res = BX(wg).v[1];
    else if (ctx_ok(c) && wg.tag == V_NEUTRAL) {
        VBox wb = BX(wg);
        Val gt = whnf(c, wb.v[0]);
        if (ctx_ok(c) && gt.tag == V_GLUE) {
            VBox gb = BX(gt);
            if (dnf_is_top(c, gb.u32))
                res = apply_val(c, do_e1(c, OP_FST, 0, apply_iclo(c, gb.u32c, DNF_ZERO)), wg);
            else {
                res = mk_nf(c, gb.v[0], N_UNGLUE, 0u, 0u, gb.u32, wb.u32, L0, gt, ZV, ZV, ZV, ZV);
                if (ctx_ok(c))
                    c->neuts[BX(res).u32].u32b = gb.u32c;
            }
        }
    }
    leave_st(c);
    return res;
}
static Val do_id_box(EvalCtx *c, Val A, Val a, Val b, uint32_t phi, Val p) {
    if (!enter_step(c))
        return ZV;
    Val res = dnf_is_top(c, phi) ? mk_bx(c, V_REFL_F, 0u, A, a, ZV)
                                 : box_v(c, V_IDF_BOX, (VBox){.u32 = phi, .v = {A, a, b, p}});
    leave_st(c);
    return res;
}
static Val do_id_unbox(EvalCtx *c, Val q) {
    if (!enter_step(c))
        return ZV;
    Val wq = whnf(c, q), res = ZV;
    if (ctx_ok(c) && wq.tag == V_REFL_F)
        res = mk_refl_path(c, BX(wq).v[0], BX(wq).v[1]);
    else if (ctx_ok(c) && wq.tag == V_IDF_BOX)
        res = BX(wq).v[3];
    else if (ctx_ok(c) && wq.tag == V_NEUTRAL) {
        VBox wb = BX(wq);
        Val qt = whnf(c, wb.v[0]);
        if (ctx_ok(c) && qt.tag == V_IDF)
            res = mk_nf(c, mk_path_const(c, BX(qt).v[0], BX(qt).v[1], BX(qt).v[2]), N_IDF_UNBOX, 0u,
                        0u, 0u, wb.u32, L0, qt, ZV, ZV, ZV, ZV);
    }
    leave_st(c);
    return res;
}

static bool is_flat_base_tag(uint8_t tg) {
    return tg == V_EMPTY || tg == V_BOOL || tg == V_NAT || tg == V_WORD64 || tg == V_WORD_SLICE ||
           tg == V_VM_STATE;
}
static Val do_glue_transp_cube(EvalCtx *c, Val A1, Val T1, Val e1, Val a0, Val a1p, uint32_t psi,
                               uint32_t phi_all, Val u0, Val t1p, Val *out_alpha) {
    Val fe1 = do_e1(c, OP_FST, 0, e1);
    Val cf = apply_val(c, do_e1(c, OP_SND, 0, e1), a1p);
    Val center = do_e1(c, OP_FST, 0, cf), contr = do_e1(c, OP_SND, 0, cf);
    uint32_t p_or = face_or(c, psi, phi_all);
    Val fe1_t1p = dnf_is_bot(c, phi_all) ? ZV : apply_val(c, fe1, t1p);
    uint32_t ft = push_iclo(c, (IClos){.kind = ICLO_GLUE_TRANSP_FIB,
                                       .u0 = psi,
                                       .u1 = phi_all,
                                       .v = {contr, u0, a0, t1p, fe1_t1p}});
    Val fib_res = do_hcomp(c, mk_fiber(c, T1, A1, fe1, a1p), p_or, ft, center);
    *out_alpha = do_e1(c, OP_SND, 0, fib_res);
    return do_e1(c, OP_FST, 0, fib_res);
}
static Val do_transp(EvalCtx *c, uint32_t a_iclo, uint32_t phi, Val u0) {
    if (!enter_step(c))
        return ZV;
    Val res = ZV;
    if (dnf_is_top(c, phi)) {
        leave_st(c);
        return u0;
    }
    if (c->ictx_len >= MAX_ICTX_LEN) {
        leave_st(c);
        return ctx_err(c, PH_INFER, 612u), ZV;
    }
    uint32_t dim_i = c->ictx_len++;
    Val Ai = whnf(c, apply_iclo(c, a_iclo, DNF_ATOM_BASE + dim_i));
    if (!ctx_ok(c)) {
        c->ictx_len = dim_i;
        leave_st(c);
        return ZV;
    }
    uint8_t tg = Ai.tag;
    if (tg == V_SORT || tg == V_UNIT || is_flat_base_tag(tg)) {
        res = u0;
    } else if (tg == V_PI) {
        res = mk_bi_u2(c, BI_PI_TRANSP, a_iclo, phi, u0, ZV, ZV, ZV);
    } else if (tg == V_SIGMA) {
        uint32_t dom_ic = push_iclo(c, (IClos){.kind = ICLO_PI_DOM_LINE, .u0 = a_iclo});
        uint32_t af = push_iclo(c, (IClos){.kind = ICLO_SIG_A_FILL,
                                           .u0 = dom_ic,
                                           .u1 = phi,
                                           .v = {do_e1(c, OP_FST, 0, u0)}});
        uint32_t cod_ic = push_iclo(c, (IClos){.kind = ICLO_PI_COD, .u0 = a_iclo, .u1 = af});
        res = mk_bx(c, V_PAIR, 0u, apply_iclo(c, af, DNF_ONE),
                    do_transp(c, cod_ic, phi, do_e1(c, OP_SND, 0, u0)), ZV);
    } else if (tg == V_LIFT) {
        VBox lb = BX(Ai);
        uint32_t in_ic = push_iclo(c, (IClos){.kind = ICLO_LIFT_INNER, .u0 = a_iclo});
        Val A1 = apply_iclo(c, in_ic, DNF_ONE);
        Val x1 = do_transp(c, in_ic, phi, do_e1(c, OP_LIFT_LOWER, 0, u0));
        res = box_v(c, V_LIFT_INTRO, (VBox){.l0 = lb.l0, .l1 = lb.l1, .v = {A1, x1}});
    } else if (tg == V_PATH) {
        Val P1 = whnf(c, apply_iclo(c, a_iclo, DNF_ONE));
        if (ctx_ok(c) && P1.tag == V_PATH) {
            uint32_t body_ic =
                push_iclo(c, (IClos){.kind = ICLO_PATH_TRANSP, .u0 = a_iclo, .u1 = phi, .v = {u0}});
            res = mk_plam(c, BX(P1).u32, body_ic);
        }
    } else if (tg == V_GLUE) {
        VBox gb = BX(Ai);
        uint32_t phi_i = gb.u32, T_th_i = gb.u32b, e_th_i = gb.u32c;
        uint32_t a_ln = mk_iclo_dim_val(c, dim_i, gb.v[0]);
        uint32_t t_ln = mk_iclo_dim_th(c, dim_i, T_th_i);
        uint32_t e_ln = mk_iclo_dim_th(c, dim_i, e_th_i);
        uint32_t phi_all = face_forall_dim(c, phi_i, dim_i);
        if (dnf_is_top(c, phi_all)) {
            res = do_transp(c, t_ln, phi, u0);
        } else {
            ISub s0 = isub_single(dim_i, DNF_ZERO), s1 = isub_single(dim_i, DNF_ONE);
            uint32_t phi_0 = face_act(c, phi_i, &s0), phi_1 = face_act(c, phi_i, &s1);
            Val A1 = act_val(c, gb.v[0], &s1);
            uint32_t T1_th = act_iclo(c, T_th_i, &s1), e1_th = act_iclo(c, e_th_i, &s1);
            Val a0 =
                dnf_is_top(c, phi_0)
                    ? apply_val(
                          c, do_e1(c, OP_FST, 0, apply_iclo(c, act_iclo(c, e_th_i, &s0), DNF_ZERO)),
                          u0)
                    : do_unglue(c, u0);
            Val a1 = do_transp(c, a_ln, phi, a0);
            uint32_t p_or = face_or(c, phi, phi_all);
            uint32_t pr = push_iclo(c, (IClos){.kind = ICLO_GLUE_PRES,
                                               .u0 = a_ln,
                                               .u1 = t_ln,
                                               .u2 = e_ln,
                                               .u3 = phi,
                                               .v = {u0}});
            uint32_t sf_a[4] = {phi, phi_all, 0u, 0u};
            uint32_t sic_a[4] = {mk_iclo_const(c, a0), pr, 0u, 0u};
            Val a1p = do_hcomp(c, A1, p_or, mk_sys_iclo(c, A1, 2u, sf_a, sic_a), a1);
            if (dnf_is_top(c, phi_1)) {
                Val T1 = apply_iclo(c, T1_th, DNF_ZERO), e1 = apply_iclo(c, e1_th, DNF_ZERO);
                Val t1p = dnf_is_bot(c, phi_all) ? ZV : do_transp(c, t_ln, phi, u0);
                Val alpha = ZV;
                res = do_glue_transp_cube(c, A1, T1, e1, a0, a1p, phi, phi_all, u0, t1p, &alpha);
            } else if (dnf_is_bot(c, phi_1)) {
                Val a1pp = do_hcomp(c, A1, phi, mk_iclo_const(c, a0), a1p);
                res = do_glue_intro(c, A1, DNF_ZERO, T1_th, e1_th, 0u, a1pp);
            } else {
                /* Open phi_1: evaluate per cube of phi_1 */
                Dnf d1 = c->dnfs[phi_1];
                uint32_t phis_t[MAX_SYS_BRANCHES] = {0}, ths_t[MAX_SYS_BRANCHES] = {0};
                uint32_t phis_a[MAX_SYS_BRANCHES] = {0}, ths_a[MAX_SYS_BRANCHES] = {0};
                uint8_t nc = d1.len < MAX_SYS_BRANCHES ? (uint8_t)d1.len : MAX_SYS_BRANCHES;
                for (uint8_t m = 0u; m < nc && ctx_ok(c); m++) {
                    ISub sc = isub_from_cube(MAX_ICTX_LEN, d1.c[m]);
                    Val A1c = act_val(c, A1, &sc);
                    Val T1c = apply_iclo(c, act_iclo(c, T1_th, &sc), DNF_ZERO);
                    Val e1c = apply_iclo(c, act_iclo(c, e1_th, &sc), DNF_ZERO);
                    uint32_t psic = face_act(c, phi, &sc), pallc = face_act(c, phi_all, &sc);
                    Val t1pc = dnf_is_bot(c, pallc) ? ZV
                                                    : do_transp(c, act_iclo(c, t_ln, &sc), psic,
                                                                act_val(c, u0, &sc));
                    Val alc = ZV;
                    Val t1c = do_glue_transp_cube(c, A1c, T1c, e1c, act_val(c, a0, &sc),
                                                  act_val(c, a1p, &sc), psic, pallc,
                                                  act_val(c, u0, &sc), t1pc, &alc);
                    uint32_t cf = dnf_intern(c, &d1.c[m], 1u);
                    phis_t[m] = cf;
                    ths_t[m] = mk_iclo_const(c, t1c);
                    phis_a[m] = cf;
                    ths_a[m] = mk_iclo_reparam(
                        c, push_iclo(c, (IClos){.kind = ICLO_PAPP, .v = {alc}}), 0u, 0u, 0u);
                }
                uint32_t t1_th_res = mk_iclo_const(c, do_sys(c, ZV, nc, phis_t, ths_t));
                uint32_t sf_f[4] = {phi_1, phi, 0u, 0u};
                uint32_t sic_f[4] = {nc == 1u ? ths_a[0] : mk_sys_iclo_n(c, A1, nc, phis_a, ths_a),
                                     mk_iclo_const(c, a0), 0u, 0u};
                Val a1pp = do_hcomp(c, A1, face_or(c, phi_1, phi),
                                    mk_sys_iclo(c, A1, 2u, sf_f, sic_f), a1p);
                res = do_glue_intro(c, A1, phi_1, T1_th, e1_th, t1_th_res, a1pp);
            }
        }
    } else if (tg == V_IDF) {
        Val wu = whnf(c, u0);
        if (ctx_ok(c) && (wu.tag == V_REFL_F || wu.tag == V_IDF_BOX)) {
            uint32_t psi0 = wu.tag == V_REFL_F ? DNF_ONE : BX(wu).u32;
            Val p0 = wu.tag == V_REFL_F ? mk_refl_path(c, BX(wu).v[0], BX(wu).v[1]) : BX(wu).v[3];
            uint32_t pln = push_iclo(c, (IClos){.kind = ICLO_IDF_LINE, .aux = 3u, .u0 = a_iclo});
            Val p1 = do_transp(c, pln, phi, p0);
            Val id1 = whnf(c, apply_iclo(c, a_iclo, DNF_ONE));
            if (ctx_ok(c) && id1.tag == V_IDF)
                res = do_id_box(c, BX(id1).v[0], BX(id1).v[1], BX(id1).v[2], face_and(c, phi, psi0),
                                p1);
        } else if (ctx_ok(c))
            res = mk_nf(c, apply_iclo(c, a_iclo, DNF_ONE), N_TRANSP, 0u, 0u, a_iclo, 0u, L0, u0, ZV,
                        ZV, ZV, ZV),
            c->neuts[BX(res).u32].u32b = phi;
    } else if (tg == V_IW) {
        Val wu = whnf(c, u0);
        if (ctx_ok(c) && wu.tag == V_SUP) {
            VBox sb = BX(wu);
            uint32_t a_ln = push_iclo(c, (IClos){.kind = ICLO_IW_A_LINE, .u0 = a_iclo});
            uint32_t af = push_iclo(
                c, (IClos){.kind = ICLO_SIG_A_FILL, .u0 = a_ln, .u1 = phi, .v = {sb.v[1]}});
            uint32_t cf_ln =
                push_iclo(c, (IClos){.kind = ICLO_IW_CHFIN_LINE, .u0 = a_iclo, .u1 = af});
            uint32_t ci_ln =
                push_iclo(c, (IClos){.kind = ICLO_IW_CHINF_LINE, .u0 = a_iclo, .u1 = af});
            Val w1 = whnf(c, apply_iclo(c, a_iclo, DNF_ONE));
            if (ctx_ok(c) && w1.tag == V_IW)
                res = box_v(c, V_SUP,
                            (VBox){.u32 = BX(w1).u32,
                                   .v = {BX(w1).v[0], apply_iclo(c, af, DNF_ONE),
                                         do_transp(c, cf_ln, phi, sb.v[2]),
                                         do_transp(c, ci_ln, phi, sb.v[3])}});
        } else if (ctx_ok(c) && wu.tag == V_HCOMP) {
            VBox hb = BX(wu);
            uint32_t ht = push_iclo(
                c, (IClos){.kind = ICLO_HIT_TRANSP, .u0 = a_iclo, .u1 = phi, .u2 = hb.u32b});
            res = do_hcomp(c, apply_iclo(c, a_iclo, DNF_ONE), hb.u32, ht,
                           do_transp(c, a_iclo, phi, hb.v[1]));
        } else if (ctx_ok(c))
            res = mk_nf(c, apply_iclo(c, a_iclo, DNF_ONE), N_TRANSP, 0u, 0u, a_iclo, 0u, L0, u0, ZV,
                        ZV, ZV, ZV),
            c->neuts[BX(res).u32].u32b = phi;
    } else if (tg == V_PUSHOUT) {
        Val wu = whnf(c, u0), P1 = apply_iclo(c, a_iclo, DNF_ONE);
        POParams ppi = PO(BX(Ai).u32);
        if (ctx_ok(c) && wu.tag == V_PO_INL)
            res = mk_bx(c, V_PO_INL, 0u, P1,
                        do_transp(c, mk_iclo_dim_val(c, dim_i, ppi.A), phi, BX(wu).v[1]), ZV);
        else if (ctx_ok(c) && wu.tag == V_PO_INR)
            res = mk_bx(c, V_PO_INR, 0u, P1,
                        do_transp(c, mk_iclo_dim_val(c, dim_i, ppi.B), phi, BX(wu).v[1]), ZV);
        else if (ctx_ok(c) && wu.tag == V_PO_PUSH) {
            Val c0 = BX(wu).v[1];
            uint32_t rv = BX(wu).u32;
            uint32_t a_ln = mk_iclo_dim_val(c, dim_i, ppi.A);
            uint32_t b_ln = mk_iclo_dim_val(c, dim_i, ppi.B);
            uint32_t c_ln = mk_iclo_dim_val(c, dim_i, ppi.C);
            uint32_t f_ln = mk_iclo_dim_val(c, dim_i, ppi.f);
            uint32_t g_ln = mk_iclo_dim_val(c, dim_i, ppi.g);
            uint32_t cf =
                push_iclo(c, (IClos){.kind = ICLO_SIG_A_FILL, .u0 = c_ln, .u1 = phi, .v = {c0}});
            uint32_t wa = push_iclo(c, (IClos){.kind = ICLO_PO_TRANSP_AB,
                                               .aux = 0u,
                                               .u0 = a_ln,
                                               .u1 = f_ln,
                                               .u2 = cf,
                                               .u3 = phi,
                                               .v = {P1}});
            uint32_t wb = push_iclo(c, (IClos){.kind = ICLO_PO_TRANSP_AB,
                                               .aux = 1u,
                                               .u0 = b_ln,
                                               .u1 = g_ln,
                                               .u2 = cf,
                                               .u3 = phi,
                                               .v = {P1}});
            uint32_t f0 = face_eq0(c, rv), f1 = face_eq1(c, rv);
            uint32_t sf[4] = {phi, f0, f1, 0u};
            uint32_t sic[4] = {mk_iclo_const(c, wu), wa, wb, 0u};
            res = do_hcomp(c, P1, face_or(c, phi, face_or(c, f0, f1)),
                           mk_sys_iclo(c, P1, 3u, sf, sic),
                           do_po_push(c, P1, apply_iclo(c, cf, DNF_ONE), rv));
        } else if (ctx_ok(c) && wu.tag == V_HCOMP) {
            VBox hb = BX(wu);
            uint32_t ht = push_iclo(
                c, (IClos){.kind = ICLO_HIT_TRANSP, .u0 = a_iclo, .u1 = phi, .u2 = hb.u32b});
            res = do_hcomp(c, P1, hb.u32, ht, do_transp(c, a_iclo, phi, hb.v[1]));
        } else if (ctx_ok(c))
            res = mk_nf(c, P1, N_TRANSP, 0u, 0u, a_iclo, 0u, L0, u0, ZV, ZV, ZV, ZV),
            c->neuts[BX(res).u32].u32b = phi;
    } else if (tg == V_SETQUOT) {
        Val wu = whnf(c, u0), Q1 = apply_iclo(c, a_iclo, DNF_ONE);
        uint32_t a_ln = mk_iclo_dim_val(c, dim_i, BX(Ai).v[0]);
        if (ctx_ok(c) && wu.tag == V_QMK)
            res = mk_bx(c, V_QMK, 0u, Q1, do_transp(c, a_ln, phi, BX(wu).v[1]), ZV);
        else if (ctx_ok(c) && wu.tag == V_QEQ) {
            VBox qb = BX(wu);
            uint32_t af = push_iclo(
                c, (IClos){.kind = ICLO_SIG_A_FILL, .u0 = a_ln, .u1 = phi, .v = {qb.v[1]}});
            uint32_t bf = push_iclo(
                c, (IClos){.kind = ICLO_SIG_A_FILL, .u0 = a_ln, .u1 = phi, .v = {qb.v[2]}});
            uint32_t r_ln =
                push_iclo(c, (IClos){.kind = ICLO_SQ_R_LINE, .u0 = a_iclo, .u1 = af, .u2 = bf});
            res = do_qeq(c, Q1, apply_iclo(c, af, DNF_ONE), apply_iclo(c, bf, DNF_ONE),
                         do_transp(c, r_ln, phi, qb.v[3]), qb.u32);
        } else if (ctx_ok(c) && wu.tag == V_QTRUNC) {
            VBox qb = BX(wu);
            Val tx = do_transp(c, a_iclo, phi, qb.v[1]), ty = do_transp(c, a_iclo, phi, qb.v[2]);
            uint32_t tp_ic = push_iclo(
                c, (IClos){.kind = ICLO_HIT_TRANSP,
                           .u0 = a_iclo,
                           .u1 = phi,
                           .u2 = push_iclo(c, (IClos){.kind = ICLO_PAPP, .v = {qb.v[3]}})});
            uint32_t tq_ic = push_iclo(
                c, (IClos){.kind = ICLO_HIT_TRANSP,
                           .u0 = a_iclo,
                           .u1 = phi,
                           .u2 = push_iclo(c, (IClos){.kind = ICLO_PAPP, .v = {qb.v[4]}})});
            Val tp = mk_plam(c, mk_iclo_const(c, Q1), tp_ic);
            Val tq = mk_plam(c, mk_iclo_const(c, Q1), tq_ic);
            res = do_qtrunc(c, Q1, tx, ty, tp, tq, qb.u32, qb.u32b);
        } else if (ctx_ok(c) && wu.tag == V_HCOMP) {
            VBox hb = BX(wu);
            uint32_t ht = push_iclo(
                c, (IClos){.kind = ICLO_HIT_TRANSP, .u0 = a_iclo, .u1 = phi, .u2 = hb.u32b});
            res = do_hcomp(c, Q1, hb.u32, ht, do_transp(c, a_iclo, phi, hb.v[1]));
        } else if (ctx_ok(c))
            res = mk_nf(c, Q1, N_TRANSP, 0u, 0u, a_iclo, 0u, L0, u0, ZV, ZV, ZV, ZV),
            c->neuts[BX(res).u32].u32b = phi;
    } else if (tg == V_PROPTRUNC) {
        Val wu = whnf(c, u0), T1 = apply_iclo(c, a_iclo, DNF_ONE);
        uint32_t a_ln = mk_iclo_dim_val(c, dim_i, BX(Ai).v[0]);
        if (ctx_ok(c) && wu.tag == V_TMK)
            res = mk_bx(c, V_TMK, 0u, T1, do_transp(c, a_ln, phi, BX(wu).v[1]), ZV);
        else if (ctx_ok(c) && wu.tag == V_TSQUASH)
            res = do_tsquash(c, T1, do_transp(c, a_iclo, phi, BX(wu).v[1]),
                             do_transp(c, a_iclo, phi, BX(wu).v[2]), BX(wu).u32);
        else if (ctx_ok(c) && wu.tag == V_HCOMP) {
            VBox hb = BX(wu);
            uint32_t ht = push_iclo(
                c, (IClos){.kind = ICLO_HIT_TRANSP, .u0 = a_iclo, .u1 = phi, .u2 = hb.u32b});
            res = do_hcomp(c, T1, hb.u32, ht, do_transp(c, a_iclo, phi, hb.v[1]));
        } else if (ctx_ok(c))
            res = mk_nf(c, T1, N_TRANSP, 0u, 0u, a_iclo, 0u, L0, u0, ZV, ZV, ZV, ZV),
            c->neuts[BX(res).u32].u32b = phi;
    } else if (tg == V_IM) {
        res = box_v(c, V_TRANSP_IM, (VBox){.u32 = a_iclo, .u32b = phi, .v = {u0}});
    } else {
        res = mk_nf(c, apply_iclo(c, a_iclo, DNF_ONE), N_TRANSP, 0u, 0u, a_iclo, 0u, L0, u0, ZV, ZV,
                    ZV, ZV);
        if (ctx_ok(c))
            c->neuts[BX(res).u32].u32b = phi;
    }
    c->ictx_len = dim_i;
    leave_st(c);
    return res;
}

static Val do_hcomp(EvalCtx *c, Val ty, uint32_t phi, uint32_t u_iclo, Val u0) {
    if (!enter_step(c))
        return ZV;
    Val res = ZV;
    if (dnf_is_top(c, phi)) {
        res = apply_iclo(c, u_iclo, DNF_ONE);
        leave_st(c);
        return res;
    }
    Val wA = whnf(c, ty);
    if (!ctx_ok(c)) {
        leave_st(c);
        return ZV;
    }
    uint8_t tg = wA.tag;
    if (tg == V_UNIT) {
        res = VI(V_TT);
    } else if (is_flat_base_tag(tg)) {
        res = dnf_is_bot(c, phi)
                  ? u0
                  : box_v(c, V_HCOMP, (VBox){.u32 = phi, .u32b = u_iclo, .v = {wA, u0}});
    } else if (tg == V_PI) {
        res = mk_bi_u2(c, BI_PI_HCOMP, phi, u_iclo, wA, u0, ZV, ZV);
    } else if (tg == V_SIGMA) {
        VBox sb = BX(wA);
        uint32_t fu = push_iclo(c, (IClos){.kind = ICLO_PROJ, .aux = OP_FST, .u0 = u_iclo});
        uint32_t su = push_iclo(c, (IClos){.kind = ICLO_PROJ, .aux = OP_SND, .u0 = u_iclo});
        uint32_t af = push_iclo(c, (IClos){.kind = ICLO_HFILL_LINE,
                                           .u0 = phi,
                                           .u1 = fu,
                                           .v = {sb.v[0], do_e1(c, OP_FST, 0, u0)}});
        uint32_t cln =
            push_iclo(c, (IClos){.kind = ICLO_PI_COD, .u0 = mk_iclo_const(c, wA), .u1 = af});
        res = mk_bx(c, V_PAIR, 0u, apply_iclo(c, af, DNF_ONE),
                    do_comp(c, cln, DNF_ZERO, phi, su, do_e1(c, OP_SND, 0, u0)), ZV);
    } else if (tg == V_LIFT) {
        VBox lb = BX(wA);
        uint32_t lu = push_iclo(c, (IClos){.kind = ICLO_PROJ, .aux = OP_LIFT_LOWER, .u0 = u_iclo});
        res = box_v(
            c, V_LIFT_INTRO,
            (VBox){.l0 = lb.l0,
                   .l1 = lb.l1,
                   .v = {lb.v[0], do_hcomp(c, lb.v[0], phi, lu, do_e1(c, OP_LIFT_LOWER, 0, u0))}});
    } else if (tg == V_PATH) {
        VBox pb = BX(wA);
        uint32_t body_ic = push_iclo(c, (IClos){.kind = ICLO_PATH_HCOMP,
                                                .aux = 0u,
                                                .u0 = pb.u32,
                                                .u1 = phi,
                                                .u2 = u_iclo,
                                                .v = {pb.v[0], pb.v[1], u0}});
        res = mk_plam(c, pb.u32, body_ic);
    } else if (tg == V_SORT) {
        uint32_t t1_th = mk_iclo_reparam(c, u_iclo, 2u, DNF_ONE, 0u);
        uint32_t b_ln = mk_iclo_reparam(c, u_iclo, 0u, 0u, 0u);
        uint32_t e_th = push_iclo(c, (IClos){.kind = ICLO_LINE_EQUIV, .u0 = b_ln});
        res = do_glue_ty(c, u0, phi, t1_th, e_th);
    } else if (tg == V_GLUE) {
        VBox gb = BX(wA);
        uint32_t psi = gb.u32, T_th = gb.u32b, e_th = gb.u32c;
        Val A = gb.v[0];
        uint32_t uu = push_iclo(c, (IClos){.kind = ICLO_PROJ, .aux = OP_UNGLUE, .u0 = u_iclo});
        if (dnf_is_bot(c, psi)) {
            Val a1 = do_hcomp(c, A, phi, uu, do_unglue(c, u0));
            res = do_glue_intro(c, A, DNF_ZERO, T_th, e_th, 0u, a1);
        } else {
            Dnf dp = c->dnfs[psi];
            uint32_t phis_t[MAX_SYS_BRANCHES] = {0}, ths_t[MAX_SYS_BRANCHES] = {0};
            uint32_t phis_a[MAX_SYS_BRANCHES] = {0}, ths_a[MAX_SYS_BRANCHES] = {0};
            uint8_t nc = dp.len < MAX_SYS_BRANCHES ? (uint8_t)dp.len : MAX_SYS_BRANCHES;
            for (uint8_t m = 0u; m < nc && ctx_ok(c); m++) {
                ISub sc = isub_from_cube(MAX_ICTX_LEN, dp.c[m]);
                Val Tc = apply_iclo(c, act_iclo(c, T_th, &sc), DNF_ZERO);
                Val ec = apply_iclo(c, act_iclo(c, e_th, &sc), DNF_ZERO);
                uint32_t phic = face_act(c, phi, &sc), uic = act_iclo(c, u_iclo, &sc);
                Val u0c = act_val(c, u0, &sc);
                Val t1c = do_hcomp(c, Tc, phic, uic, u0c);
                uint32_t tfc = push_iclo(
                    c, (IClos){.kind = ICLO_HFILL_LINE, .u0 = phic, .u1 = uic, .v = {Tc, u0c}});
                uint32_t cf = dnf_intern(c, &dp.c[m], 1u);
                phis_t[m] = cf;
                ths_t[m] = mk_iclo_const(c, t1c);
                phis_a[m] = cf;
                ths_a[m] = push_iclo(c, (IClos){.kind = ICLO_GLUE_HCOMP_T, .u0 = tfc, .v = {ec}});
            }
            uint32_t t1_th = mk_iclo_const(c, do_sys(c, ZV, nc, phis_t, ths_t));
            uint32_t sf[4] = {psi, phi, 0u, 0u};
            uint32_t sic[4] = {nc == 1u ? ths_a[0] : mk_sys_iclo_n(c, A, nc, phis_a, ths_a), uu, 0u,
                               0u};
            Val a1 = do_hcomp(c, A, face_or(c, psi, phi), mk_sys_iclo(c, A, 2u, sf, sic),
                              do_unglue(c, u0));
            res = do_glue_intro(c, A, psi, T_th, e_th, t1_th, a1);
        }
    } else if (tg == V_IDF) {
        VBox ib = BX(wA);
        Dnf dp = c->dnfs[phi];
        uint32_t psi_res = DNF_ZERO;
        bool all_con = true;
        for (uint32_t m = 0u; m < dp.len && all_con && ctx_ok(c); m++) {
            ISub sc = isub_from_cube(MAX_ICTX_LEN, dp.c[m]);
            Val u1c = whnf(c, apply_iclo(c, act_iclo(c, u_iclo, &sc), DNF_ONE));
            if (u1c.tag == V_REFL_F)
                psi_res = face_or(c, psi_res, dnf_intern(c, &dp.c[m], 1u));
            else if (u1c.tag == V_IDF_BOX)
                psi_res =
                    face_or(c, psi_res, face_and(c, dnf_intern(c, &dp.c[m], 1u), BX(u1c).u32));
            else
                all_con = false;
        }
        if (all_con && ctx_ok(c)) {
            uint32_t pu =
                push_iclo(c, (IClos){.kind = ICLO_PROJ, .aux = OP_IDF_UNBOX, .u0 = u_iclo});
            Val p_res = do_hcomp(c, mk_path_const(c, ib.v[0], ib.v[1], ib.v[2]), phi, pu,
                                 do_id_unbox(c, u0));
            res = do_id_box(c, ib.v[0], ib.v[1], ib.v[2], psi_res, p_res);
        } else if (ctx_ok(c))
            res = box_v(c, V_HCOMP, (VBox){.u32 = phi, .u32b = u_iclo, .v = {wA, u0}});
    } else {
        res = box_v(c, V_HCOMP, (VBox){.u32 = phi, .u32b = u_iclo, .v = {wA, u0}});
    }
    leave_st(c);
    return res;
}

/* HITs (Pushout, SetQuot, PropTrunc) & Coinductive IM eliminators */
static Val do_po_push(EvalCtx *c, Val pty, Val cv, uint32_t r_iv) {
    if (!enter_step(c))
        return ZV;
    Val wp = whnf(c, pty), res = ZV;
    if (ctx_ok(c) && wp.tag == V_PUSHOUT) {
        POParams pp = PO(BX(wp).u32);
        if (dnf_is_bot(c, r_iv))
            res = mk_bx(c, V_PO_INL, 0u, wp, apply_val(c, pp.f, cv), ZV);
        else if (dnf_is_top(c, r_iv))
            res = mk_bx(c, V_PO_INR, 0u, wp, apply_val(c, pp.g, cv), ZV);
        else
            res = mk_bx(c, V_PO_PUSH, r_iv, wp, cv, ZV);
    }
    leave_st(c);
    return res;
}
static Val do_po_rec(EvalCtx *c, Val P, Val fl, Val fr, Val fp, Val x) {
    if (!enter_step(c))
        return ZV;
    Val wx = whnf(c, x), res = ZV;
    if (!ctx_ok(c))
        res = ZV;
    else if (wx.tag == V_PO_INL)
        res = apply_val(c, fl, BX(wx).v[1]);
    else if (wx.tag == V_PO_INR)
        res = apply_val(c, fr, BX(wx).v[1]);
    else if (wx.tag == V_PO_PUSH)
        res = do_papp(c, apply_val(c, fp, BX(wx).v[1]), BX(wx).u32);
    else if (wx.tag == V_HCOMP) {
        VBox hb = BX(wx);
        uint32_t hf = push_iclo(
            c,
            (IClos){.kind = ICLO_HFILL_LINE, .u0 = hb.u32, .u1 = hb.u32b, .v = {hb.v[0], hb.v[1]}});
        uint32_t ty_ln = push_iclo(c, (IClos){.kind = ICLO_HIT_REC_TY, .u0 = hf, .v = {P}});
        uint32_t tb = push_iclo(
            c, (IClos){.kind = ICLO_HIT_REC_VAL, .aux = 0u, .u0 = hb.u32b, .v = {P, fl, fr, fp}});
        res = do_comp(c, ty_ln, DNF_ZERO, hb.u32, tb, do_po_rec(c, P, fl, fr, fp, hb.v[1]));
    } else if (wx.tag == V_NEUTRAL) {
        VBox wb = BX(wx);
        res = mk_nf(c, apply_val(c, P, wx), N_PO_REC, 0u, 0u, 0u, wb.u32, L0, P, fl, fr, fp, ZV);
    }
    leave_st(c);
    return res;
}
static Val do_qeq(EvalCtx *c, Val qty, Val a, Val b, Val rel, uint32_t r_iv) {
    if (!enter_step(c))
        return ZV;
    Val res = dnf_is_bot(c, r_iv)   ? mk_bx(c, V_QMK, 0u, qty, a, ZV)
              : dnf_is_top(c, r_iv) ? mk_bx(c, V_QMK, 0u, qty, b, ZV)
                                    : box_v(c, V_QEQ, (VBox){.u32 = r_iv, .v = {qty, a, b, rel}});
    leave_st(c);
    return res;
}
static Val do_qtrunc(EvalCtx *c, Val qty, Val x, Val y, Val p, Val q, uint32_t r_iv,
                     uint32_t s_iv) {
    if (!enter_step(c))
        return ZV;
    Val res = dnf_is_bot(c, r_iv)   ? do_papp(c, p, s_iv)
              : dnf_is_top(c, r_iv) ? do_papp(c, q, s_iv)
              : dnf_is_bot(c, s_iv) ? x
              : dnf_is_top(c, s_iv)
                  ? y
                  : box_v(c, V_QTRUNC, (VBox){.u32 = r_iv, .u32b = s_iv, .v = {qty, x, y, p, q}});
    leave_st(c);
    return res;
}
static Val do_setquot_rec(EvalCtx *c, Val P, Val is_set_P, Val f, Val feq, Val x) {
    if (!enter_step(c))
        return ZV;
    Val wx = whnf(c, x), res = ZV;
    if (!ctx_ok(c))
        res = ZV;
    else if (wx.tag == V_QMK)
        res = apply_val(c, f, BX(wx).v[1]);
    else if (wx.tag == V_QEQ) {
        VBox qb = BX(wx);
        res = do_papp(c, app3(c, feq, qb.v[1], qb.v[2], qb.v[3]), qb.u32);
    } else if (wx.tag == V_QTRUNC) {
        VBox qb = BX(wx);
        Val Q = qb.v[0], xv = qb.v[1], yv = qb.v[2], pv = qb.v[3], qv = qb.v[4];
        uint32_t rv = qb.u32, sv = qb.u32b;
        Val pq_box = mk_bx(c, V_PAIR, 0u, pv, qv, ZV);
        Val Py = apply_val(c, P, yv);
        Val rx = do_setquot_rec(c, P, is_set_P, f, feq, xv);
        Val ry = do_setquot_rec(c, P, is_set_P, f, feq, yv);
        Val rps = do_setquot_rec(c, P, is_set_P, f, feq, do_papp(c, pv, sv));
        Val rqs = do_setquot_rec(c, P, is_set_P, f, feq, do_papp(c, qv, sv));
        /* Build u0(s'), u1(s'), ubot(r') in Py */
        uint32_t u0_ic =
            push_iclo(c, (IClos){.kind = ICLO_HIT_REC_VAL,
                                 .aux = 1u,
                                 .u0 = push_iclo(c, (IClos){.kind = ICLO_PAPP, .v = {pv}}),
                                 .v = {P, is_set_P, f, feq}});
        uint32_t u1_ic =
            push_iclo(c, (IClos){.kind = ICLO_HIT_REC_VAL,
                                 .aux = 1u,
                                 .u0 = push_iclo(c, (IClos){.kind = ICLO_PAPP, .v = {qv}}),
                                 .v = {P, is_set_P, f, feq}});
        /* Forward-transport closures into Py */
        uint32_t c_r0 = push_iclo(c, (IClos){.kind = ICLO_SQ_QTRUNC_C,
                                             .aux = 0u,
                                             .u0 = DNF_ZERO,
                                             .v = {Q, P, xv, yv, pq_box}});
        uint32_t c_r1 = push_iclo(c, (IClos){.kind = ICLO_SQ_QTRUNC_C,
                                             .aux = 0u,
                                             .u0 = DNF_ONE,
                                             .v = {Q, P, xv, yv, pq_box}});
        uint32_t u0_f =
            push_iclo(c, (IClos){.kind = ICLO_COMP_TUBE, .u0 = c_r0, .u1 = DNF_ZERO, .u2 = u0_ic});
        uint32_t u1_f =
            push_iclo(c, (IClos){.kind = ICLO_COMP_TUBE, .u0 = c_r1, .u1 = DNF_ZERO, .u2 = u1_ic});
        /* ubot(r') = transp (k. C(r', k)) 0 rx */
        uint32_t ubot_ic = push_iclo(c, (IClos){.kind = ICLO_SQ_QTRUNC_WALL,
                                                .u0 = rv,
                                                .u1 = DNF_ZERO,
                                                .u3 = pq_box.idx,
                                                .v = {rx, Q, P, xv, yv}});
        /* Note: for general r' in ubot(r'), build direct helper using c_r0 / is_set_P */
        (void)ubot_ic;
        Val ubot0 = do_transp(c, c_r0, DNF_ZERO, rx);
        Val ubot1 = do_transp(c, c_r1, DNF_ZERO, rx);
        (void)ubot1;
        /* ubot(r') via C(r', k): evaluated cleanly at r' via dim_r */
        if (c->ictx_len >= MAX_ICTX_LEN) {
            leave_st(c);
            return ctx_err(c, PH_INFER, 612u), ZV;
        }
        uint32_t dr = c->ictx_len++;
        uint32_t c_dr = push_iclo(c, (IClos){.kind = ICLO_SQ_QTRUNC_C,
                                             .aux = 0u,
                                             .u0 = DNF_ATOM_BASE + dr,
                                             .v = {Q, P, xv, yv, pq_box}});
        Val ubot_dr = do_transp(c, c_dr, DNF_ZERO, rx);
        c->ictx_len = dr;
        uint32_t ubot_ln = mk_iclo_dim_val(c, dr, ubot_dr);
        uint32_t u1_adj =
            push_iclo(c, (IClos){.kind = ICLO_SQ_U1_ADJ, .u0 = ubot_ln, .u1 = u1_f, .v = {Py, ry}});
        Val p_u0 = mk_plam(c, mk_iclo_const(c, Py), u0_f);
        Val p_u1a = mk_plam(c, mk_iclo_const(c, Py), u1_adj);
        Val s0_v = do_papp(c, do_papp(c, app5(c, is_set_P, yv, ubot0, ry, p_u0, p_u1a), rv), sv);
        uint32_t fr0 = face_eq0(c, rv), fr1 = face_eq1(c, rv);
        uint32_t fs0 = face_eq0(c, sv), fs1 = face_eq1(c, sv);
        uint32_t bd = face_or(c, face_or(c, fr0, fr1), face_or(c, fs0, fs1));
        uint32_t s1_r1 = push_iclo(c, (IClos){.kind = ICLO_SQ_S1_TUBE,
                                              .aux = 0u,
                                              .u0 = rv,
                                              .u1 = sv,
                                              .u2 = ubot_ln,
                                              .u3 = u1_f,
                                              .v = {Py, ry}});
        uint32_t s1_s0 = push_iclo(
            c, (IClos){.kind = ICLO_SQ_S1_TUBE, .aux = 1u, .u0 = rv, .u1 = sv, .u2 = ubot_ln});
        uint32_t sf4[4] = {fr0, fr1, fs0, fs1};
        uint32_t sic_s1[4] = {mk_iclo_const(c, apply_iclo(c, u0_f, sv)), s1_r1, s1_s0,
                              mk_iclo_const(c, ry)};
        Val s1_v = do_hcomp(c, Py, bd, mk_sys_iclo(c, Py, 4u, sf4, sic_s1), s0_v);
        uint32_t back_c = push_iclo(c, (IClos){.kind = ICLO_SQ_QTRUNC_C,
                                               .aux = 2u,
                                               .u0 = rv,
                                               .u1 = sv,
                                               .v = {Q, P, xv, yv, pq_box}});
        uint32_t w_r0 = push_iclo(c, (IClos){.kind = ICLO_SQ_QTRUNC_WALL,
                                             .u0 = DNF_ZERO,
                                             .u1 = sv,
                                             .u3 = pq_box.idx,
                                             .v = {rps, Q, P, xv, yv}});
        uint32_t w_r1 = push_iclo(c, (IClos){.kind = ICLO_SQ_QTRUNC_WALL,
                                             .u0 = DNF_ONE,
                                             .u1 = sv,
                                             .u3 = pq_box.idx,
                                             .v = {rqs, Q, P, xv, yv}});
        uint32_t w_s0 = push_iclo(c, (IClos){.kind = ICLO_SQ_QTRUNC_WALL,
                                             .u0 = rv,
                                             .u1 = DNF_ZERO,
                                             .u3 = pq_box.idx,
                                             .v = {rx, Q, P, xv, yv}});
        uint32_t sic_b[4] = {w_r0, w_r1, w_s0, mk_iclo_const(c, ry)};
        res = do_comp(c, back_c, DNF_ZERO, bd, mk_sys_iclo(c, ZV, 4u, sf4, sic_b), s1_v);
    } else if (wx.tag == V_HCOMP) {
        VBox hb = BX(wx);
        uint32_t hf = push_iclo(
            c,
            (IClos){.kind = ICLO_HFILL_LINE, .u0 = hb.u32, .u1 = hb.u32b, .v = {hb.v[0], hb.v[1]}});
        uint32_t ty_ln = push_iclo(c, (IClos){.kind = ICLO_HIT_REC_TY, .u0 = hf, .v = {P}});
        uint32_t tb = push_iclo(
            c, (IClos){
                   .kind = ICLO_HIT_REC_VAL, .aux = 1u, .u0 = hb.u32b, .v = {P, is_set_P, f, feq}});
        res = do_comp(c, ty_ln, DNF_ZERO, hb.u32, tb,
                      do_setquot_rec(c, P, is_set_P, f, feq, hb.v[1]));
    } else if (wx.tag == V_NEUTRAL) {
        VBox wb = BX(wx);
        res = mk_nf(c, apply_val(c, P, wx), N_SETQUOT_REC, 0u, 0u, 0u, wb.u32, L0, P, is_set_P, f,
                    feq, ZV);
    }
    leave_st(c);
    return res;
}
static Val do_tsquash(EvalCtx *c, Val tty, Val x, Val y, uint32_t r_iv) {
    if (!enter_step(c))
        return ZV;
    Val res = dnf_is_bot(c, r_iv)   ? x
              : dnf_is_top(c, r_iv) ? y
                                    : mk_bx(c, V_TSQUASH, r_iv, tty, x, y);
    leave_st(c);
    return res;
}
static Val do_proptrunc_rec(EvalCtx *c, Val P, Val is_prop_P, Val f, Val x) {
    if (!enter_step(c))
        return ZV;
    Val wx = whnf(c, x), res = ZV;
    if (!ctx_ok(c))
        res = ZV;
    else if (wx.tag == V_TMK)
        res = apply_val(c, f, BX(wx).v[1]);
    else if (wx.tag == V_TSQUASH) {
        VBox tb = BX(wx);
        Val T = tb.v[0], xv = tb.v[1], yv = tb.v[2];
        uint32_t rv = tb.u32;
        Val rx = do_proptrunc_rec(c, P, is_prop_P, f, xv);
        Val ry = do_proptrunc_rec(c, P, is_prop_P, f, yv);
        uint32_t p_sq =
            push_iclo(c, (IClos){.kind = ICLO_PT_TSQUASH_P, .aux = 0u, .v = {T, P, xv, yv}});
        Val u0 = do_transp(c, p_sq, DNF_ZERO, rx);
        Val py = app3(c, is_prop_P, yv, u0, ry);
        uint32_t back = push_iclo(
            c, (IClos){.kind = ICLO_PT_TSQUASH_P, .aux = 1u, .u0 = rv, .v = {T, P, xv, yv}});
        uint32_t w0 = push_iclo(c, (IClos){.kind = ICLO_PT_WALL, .u0 = p_sq, .v = {rx}});
        uint32_t sf[4] = {face_eq0(c, rv), face_eq1(c, rv), 0u, 0u};
        uint32_t sic[4] = {w0, mk_iclo_const(c, ry), 0u, 0u};
        res = do_comp(c, back, DNF_ZERO, face_or(c, sf[0], sf[1]), mk_sys_iclo(c, ZV, 2u, sf, sic),
                      do_papp(c, py, rv));
    } else if (wx.tag == V_HCOMP) {
        VBox hb = BX(wx);
        uint32_t hf = push_iclo(
            c,
            (IClos){.kind = ICLO_HFILL_LINE, .u0 = hb.u32, .u1 = hb.u32b, .v = {hb.v[0], hb.v[1]}});
        uint32_t ty_ln = push_iclo(c, (IClos){.kind = ICLO_HIT_REC_TY, .u0 = hf, .v = {P}});
        uint32_t tb = push_iclo(
            c, (IClos){.kind = ICLO_HIT_REC_VAL, .aux = 2u, .u0 = hb.u32b, .v = {P, is_prop_P, f}});
        res =
            do_comp(c, ty_ln, DNF_ZERO, hb.u32, tb, do_proptrunc_rec(c, P, is_prop_P, f, hb.v[1]));
    } else if (wx.tag == V_NEUTRAL) {
        VBox wb = BX(wx);
        res = mk_nf(c, apply_val(c, P, wx), N_PROPTRUNC_REC, 0u, 0u, 0u, wb.u32, L0, P, is_prop_P,
                    f, ZV, ZV);
    }
    leave_st(c);
    return res;
}
static Val do_im_head(EvalCtx *c, Val x) {
    if (!enter_step(c))
        return ZV;
    Val wx = whnf(c, x), res = ZV;
    if (!ctx_ok(c))
        res = ZV;
    else if (wx.tag == V_IM_COREC) {
        VBox cb = BX(wx);
        res = app2(c, cb.v[2], cb.v[0], cb.v[4]);
    } else if (wx.tag == V_IM_BISIM) {
        VBox bb = BX(wx);
        res = do_papp(c, app4(c, bb.v[2], bb.v[0], bb.v[4], bb.v[5], bb.clo.v[0]), bb.u32b);
    } else if (wx.tag == V_HCOMP && BX(wx).v[0].tag == V_IM) {
        VBox hb = BX(wx);
        Val mt = hb.v[0];
        uint32_t hu = push_iclo(c, (IClos){.kind = ICLO_PROJ, .aux = OP_IM_HEAD, .u0 = hb.u32b});
        res = do_hcomp(c, apply_val(c, IM(BX(mt).u32).A, BX(mt).v[0]), hb.u32, hu,
                       do_im_head(c, hb.v[1]));
    } else if (wx.tag == V_TRANSP_IM) {
        VBox tb = BX(wx);
        uint32_t a_ln = push_iclo(c, (IClos){.kind = ICLO_IM_A_IDX_LINE, .u0 = tb.u32});
        res = do_transp(c, a_ln, tb.u32b, do_im_head(c, tb.v[0]));
    } else if (wx.tag == V_NEUTRAL) {
        VBox wb = BX(wx);
        Val mt = whnf(c, wb.v[0]);
        if (ctx_ok(c) && mt.tag == V_IM)
            res = mk_nf(c, apply_val(c, IM(BX(mt).u32).A, BX(mt).v[0]), N_IM_HEAD, 0u, 0u, 0u,
                        wb.u32, L0, mt, ZV, ZV, ZV, ZV);
    }
    leave_st(c);
    return res;
}
static Val do_im_tail(EvalCtx *c, Val x) {
    if (!enter_step(c))
        return ZV;
    Val wx = whnf(c, x), res = ZV;
    if (!ctx_ok(c))
        res = ZV;
    else if (wx.tag == V_IM_COREC) {
        VBox cb = BX(wx);
        res = box_v(c, V_BUILTIN,
                    (VBox){.aux = BI_IM_COREC_TAIL,
                           .u32 = cb.u32,
                           .v = {cb.v[0], cb.v[1], cb.v[2], cb.v[3], cb.v[4], ZV}});
    } else if (wx.tag == V_IM_BISIM) {
        VBox bb = BX(wx);
        res = box_v(c, V_BUILTIN,
                    (VBox){.aux = BI_IM_BISIM_TAIL,
                           .u32 = bb.u32,
                           .u32b = bb.u32b,
                           .v = {bb.v[0], bb.v[1], bb.v[2], bb.v[3], bb.v[4], bb.v[5]},
                           .clo = {.v = {bb.clo.v[0]}}});
    } else if (wx.tag == V_HCOMP && BX(wx).v[0].tag == V_IM) {
        VBox hb = BX(wx);
        Val mt = hb.v[0];
        uint32_t im = BX(mt).u32;
        Val idx = BX(mt).v[0];
        res = box_v(c, V_BUILTIN,
                    (VBox){.aux = BI_IM_HCOMP_TAIL,
                           .u32 = im,
                           .u32b = hb.u32,
                           .u32c = hb.u32b,
                           .v = {idx, hb.v[1], apply_val(c, IM(im).A, idx), ZV, ZV, ZV}});
    } else if (wx.tag == V_TRANSP_IM) {
        VBox tb = BX(wx);
        res = mk_bi_u2(c, BI_IM_TRANSP_TAIL, tb.u32, tb.u32b, tb.v[0], ZV, ZV, ZV);
    } else if (wx.tag == V_NEUTRAL) {
        VBox wb = BX(wx);
        Val mt = whnf(c, wb.v[0]);
        if (ctx_ok(c) && mt.tag == V_IM) {
            uint32_t im = BX(mt).u32;
            Val idx = BX(mt).v[0], hv = do_im_head(c, wx);
            Val tty =
                mk_pi_k(c, app2(c, IM(im).B, idx, hv), CLO_IM_TAIL_TY, 0u, im, L0, idx, hv, ZV);
            res = mk_nf(c, tty, N_IM_TAIL, 0u, 0u, 0u, wb.u32, L0, mt, ZV, ZV, ZV, ZV);
        }
    }
    leave_st(c);
    return res;
}
static Val do_im_bisim_at(EvalCtx *c, Val mty, Val rel, Val bh, Val bt, Val x, Val y, Val rxy,
                          uint32_t k_iv) {
    if (!enter_step(c))
        return ZV;
    Val res = ZV;
    if (dnf_is_bot(c, k_iv))
        res = x;
    else if (dnf_is_top(c, k_iv))
        res = y;
    else {
        Val wm = whnf(c, mty);
        if (ctx_ok(c) && wm.tag == V_IM)
            res = box_v(c, V_IM_BISIM,
                        (VBox){.u32 = BX(wm).u32,
                               .u32b = k_iv,
                               .v = {BX(wm).v[0], rel, bh, bt, x, y},
                               .clo = {.v = {rxy}}});
    }
    leave_st(c);
    return res;
}

/* Shared premise & result types for all 30 Module-A OP_AX_* laws (0x53..0x70) */
static Val ax_prem_ty(EvalCtx *c, uint8_t op, uint32_t k, const Val v[5]) {
    Val W = VI(V_WORD64), WS = VI(V_WORD_SLICE), B = VI(V_BOOL);
    if ((op == OP_AX_BIN_F || op == OP_AX_BIN_S || op == OP_AX_EXEC_STEP) && k == 4u)
        return mk_bx(c, V_IDF, 0u, B, do_alu(c, OP_W64_EQ, v[3], W64(0), ZV), VI(V_FALSE));
    if (op == OP_AX_BIN_F || op == OP_AX_BIN_S)
        return !k        ? mk_arr(c, W, SORT(op == OP_AX_BIN_F ? STAGE_F : STAGE_S, L0))
               : k == 1u ? apply_val(c, v[0], W64(0))
               : k == 2u ? mk_pi_k(c, W, CLO_BINREC_STEP, 0u, 0u, L0, v[0], ZV, ZV)
                         : W;
    if (op == OP_AX_EXEC_STEP)
        return k < 2u ? WS : k == 2u ? VI(V_VM_STATE) : W;
    if (op == OP_AX_VM_ETA)
        return VI(V_VM_STATE);
    if (op == OP_AX_W64_EXT && k == 2u)
        return mk_pi_k(c, W, CLO_W64_EXT, 0u, 0u, L0, v[0], v[1], ZV);
    if (op >= OP_AX_SL_LEN_SET && op <= OP_AX_SL_SET_OOB && !k)
        return WS;
    if (((op == OP_AX_SL_GET_EQ || op == OP_AX_SL_SET_OOB) && k == 3u) ||
        (op == OP_AX_SL_GET_OOB && k == 2u))
        return mk_bx(c, V_IDF, 0u, B,
                     do_alu(c, OP_W64_LT, v[1], do_slice(c, OP_SLICE_LEN, v[0], ZV, ZV), ZV),
                     VI(op == OP_AX_SL_GET_EQ ? V_TRUE : V_FALSE));
    if (op == OP_AX_SL_GET_NE && k == 4u)
        return mk_bx(c, V_IDF, 0u, B, do_alu(c, OP_W64_EQ, v[1], v[2], ZV), VI(V_FALSE));
    if (op == OP_AX_EQ_SOUND && k == 2u)
        return mk_bx(c, V_IDF, 0u, B, do_alu(c, OP_W64_EQ, v[0], v[1], ZV), VI(V_TRUE));
    return W;
}
static Val ax_res_ty(EvalCtx *c, uint8_t op, const Val v[5]) {
    Val x = v[0], y = v[1], w = v[2], W = VI(V_WORD64), B = VI(V_BOOL), F = VI(V_FALSE),
        T = VI(V_TRUE);
    Val z0 = W64(0), z1 = W64(1), z64 = W64(64);
#define L(o, a, b) do_alu(c, OP_W64_##o, (a), (b), ZV)
#define L3(o, a, b, d) do_alu(c, OP_W64_##o, (a), (b), (d))
#define S(o, a, b, d) do_slice(c, OP_SLICE_##o, (a), (b), (d))
#define IT(t, f, g, b) bool_ite(c, (t), (f), (g), (b))
#define EQ(t, a, b) mk_bx(c, V_IDF, 0u, (t), (a), (b))
    if (op == OP_AX_BIN_F || op == OP_AX_BIN_S)
        return mk_bx(c, op == OP_AX_BIN_F ? V_IDF : V_EQS, 0u, apply_val(c, x, v[3]),
                     do_elim(c, OP_W64_BIN_REC, 0, (Val[6]){x, y, w, v[3]}),
                     app3(c, w, v[3], v[4],
                          do_elim(c, OP_W64_BIN_REC, 0, (Val[6]){x, y, w, L(SHR, v[3], z1)})));
    if (op == OP_AX_EXEC_STEP) {
        Val h = L(SHR, v[3], z1), s2 = do_silvm(c, x, y, do_silvm(c, x, y, w, true, h), true, h);
        return EQ(VI(V_VM_STATE), do_silvm(c, x, y, w, true, v[3]),
                  IT(VI(V_VM_STATE), s2, do_silvm(c, x, y, s2, false, ZV), L(BIT, v[3], z0)));
    }
    if (op == OP_AX_VM_ETA) {
        Val rr[16];
        for (uint8_t k = 0u; k < 16u; k++)
            rr[k] = do_e1(c, OP_VM_REG, k, x);
        return EQ(VI(V_VM_STATE),
                  mk_vm_box(c, do_e1(c, OP_VM_PC, 0, x), do_e1(c, OP_VM_STATUS, 0, x), rr,
                            do_e1(c, OP_VM_MEM, 0, x)),
                  x);
    }
    if (op == OP_AX_W64_EXT || op == OP_AX_EQ_SOUND)
        return EQ(W, x, y);
    if (op >= OP_AX_SL_LEN_SET && op <= OP_AX_SL_GET_ZERO) {
        Val cap = W64(MAX_SLICE_WORDS);
        return op == OP_AX_SL_LEN_SET   ? EQ(W, S(LEN, S(SET, x, y, w), ZV, ZV), S(LEN, x, ZV, ZV))
               : op == OP_AX_SL_GET_EQ  ? EQ(W, S(GET, S(SET, x, y, w), y, ZV), w)
               : op == OP_AX_SL_GET_NE  ? EQ(W, S(GET, S(SET, x, y, v[3]), w, ZV), S(GET, x, w, ZV))
               : op == OP_AX_SL_GET_OOB ? EQ(W, S(GET, x, y, ZV), z0)
               : op == OP_AX_SL_SET_OOB ? EQ(VI(V_WORD_SLICE), S(SET, x, y, w), x)
               : op == OP_AX_SL_LEN_ZERO
                   ? EQ(W, S(LEN, S(ZERO, x, ZV, ZV), ZV, ZV), IT(W, cap, x, L(LT, x, cap)))
                   : EQ(W, S(GET, S(ZERO, x, ZV, ZV), y, ZV), z0);
    }
    if (op >= OP_AX_AND_BIT && op <= OP_AX_CLZ) {
        Val bb = op == OP_AX_XOR_BIT ? L(BIT, y, w) : ZV;
        Val sa = op == OP_AX_LT ? L(SHR, x, z1) : ZV, sb = op == OP_AX_LT ? L(SHR, y, z1) : ZV;
        return op == OP_AX_AND_BIT
                   ? EQ(B, L(BIT, L(AND, x, y), w), IT(B, F, L(BIT, y, w), L(BIT, x, w)))
               : op == OP_AX_OR_BIT
                   ? EQ(B, L(BIT, L(OR, x, y), w), IT(B, L(BIT, y, w), T, L(BIT, x, w)))
               : op == OP_AX_XOR_BIT
                   ? EQ(B, L(BIT, L(XOR, x, y), w), IT(B, bb, IT(B, T, F, bb), L(BIT, x, w)))
               : op == OP_AX_SHL_BIT
                   ? EQ(B, L(BIT, L(SHL, x, y), w),
                        IT(B, F, IT(B, L(BIT, x, L3(SUB_LO, w, y, z0)), F, L(LT, w, y)),
                           L(LT, w, z64)))
               : op == OP_AX_SHR_BIT
                   ? EQ(B, L(BIT, L(SHR, x, y), w),
                        IT(B, F, IT(B, F, L(BIT, x, L3(ADD_LO, w, y, z0)), L(LT, y, z64)),
                           L(LT, w, z64)))
               : op == OP_AX_CMOV    ? EQ(W, L3(CMOV, x, y, w), IT(W, y, w, L(EQ, x, z0)))
               : op == OP_AX_EQ_REFL ? EQ(B, L(EQ, x, x), T)
               : op == OP_AX_LT
                   ? EQ(B, L(LT, x, y),
                        IT(B, IT(B, F, IT(B, L(BIT, y, z0), F, L(BIT, x, z0)), L(EQ, sa, sb)), T,
                           L(LT, sa, sb)))
                   : EQ(W, L(CLZ, x, ZV),
                        IT(W, L3(SUB_LO, L(CLZ, L(SHR, x, z1), ZV), z1, z0), z64, L(EQ, x, z0)));
    }
    if (op == OP_AX_ADD_LO || op == OP_AX_ADD_COUT) {
        Val a0 = L(AND, x, z1), b0 = L(AND, y, z1), c0 = L(AND, w, z1), xab = L(XOR, a0, b0);
        Val c1 = L(OR, L(AND, a0, b0), L(AND, c0, xab)),
            bs = L3(ADD_LO, L(SHR, x, z1), L(SHR, y, z1), c1);
        return op == OP_AX_ADD_LO
                   ? EQ(W, L3(ADD_LO, x, y, w), L(OR, L(SHL, bs, z1), L(XOR, xab, c0)))
                   : EQ(W, L3(ADD_COUT, x, y, w), L(SHR, bs, W64(63)));
    }
    if (op == OP_AX_SUB_LO || op == OP_AX_SUB_BOUT) {
        Val nb = L(XOR, y, W64(W64_MAX)), nc = L(XOR, L(AND, w, z1), z1);
        return op == OP_AX_SUB_LO
                   ? EQ(W, L3(SUB_LO, x, y, w), L3(ADD_LO, x, nb, nc))
                   : EQ(W, L3(SUB_BOUT, x, y, w), L(XOR, L3(ADD_COUT, x, nb, nc), z1));
    }
    bool clm = op >= OP_AX_CLMUL_LO, ishi = (op == OP_AX_MUL_HI || op == OP_AX_CLMUL_HI);
    uint8_t olo = clm ? OP_W64_CLMUL_LO : OP_W64_MUL_LO,
            ohi = clm ? OP_W64_CLMUL_HI : OP_W64_MUL_HI;
    Val ha = L(SHR, x, z1), plo = do_alu(c, olo, ha, y, ZV), sh = L(SHL, plo, z1);
    Val tm = L3(CMOV, L(AND, x, z1), y, z0), eqz = L(EQ, x, z0);
    if (!ishi)
        return EQ(W, do_alu(c, olo, x, y, ZV),
                  IT(W, clm ? L(XOR, sh, tm) : L3(ADD_LO, sh, tm, z0), z0, eqz));
    Val hi = L(OR, L(SHL, do_alu(c, ohi, ha, y, ZV), z1), L(SHR, plo, W64(63)));
    return EQ(W, do_alu(c, ohi, x, y, ZV),
              IT(W, clm ? hi : L3(ADD_LO, hi, L3(ADD_COUT, sh, tm, z0), z0), z0, eqz));
#undef L
#undef L3
#undef S
#undef IT
#undef EQ
}

static uint8_t op_prim_val(uint8_t op) {
    for (uint8_t k = 1u; k <= 11u; k++)
        if (PRIM_OP[k] == op)
            return k;
    return 0u;
}
static Val prim_ty(EvalCtx *c, uint8_t pv) {
    return pv == V_TT                        ? VI(V_UNIT)
           : (pv == V_FALSE || pv == V_TRUE) ? VI(V_BOOL)
           : pv == V_ZERO                    ? VI(V_NAT)
                                             : SORT(STAGE_F, L0);
}
static uint8_t fixed_arg_tg(uint8_t op, uint16_t k) {
    return op == OP_SUCC                         ? V_NAT
           : op == OP_MK_VM_STATE                ? (k == 18u ? V_WORD_SLICE : V_WORD64)
           : (op >= OP_VM_PC && op <= OP_VM_MEM) ? V_VM_STATE
           : (op >= OP_SLICE_LEN && op <= OP_SLICE_ZERO)
               ? ((!k && op != OP_SLICE_ZERO) ? V_WORD_SLICE : V_WORD64)
           : (op == OP_SILVM_STEP || op == OP_SILVM_EXEC) ? (k < 2u    ? V_WORD_SLICE
                                                             : k == 2u ? V_VM_STATE
                                                                       : V_WORD64)
                                                          : V_WORD64;
}
static uint8_t fixed_res_tg(uint8_t op) {
    return op == OP_SUCC                                                    ? V_NAT
           : (op == OP_MK_VM_STATE || op >= OP_SILVM_STEP)                  ? V_VM_STATE
           : (op == OP_VM_MEM || op == OP_SLICE_SET || op == OP_SLICE_ZERO) ? V_WORD_SLICE
           : (op >= OP_W64_EQ && op <= OP_W64_BIT)                          ? V_BOOL
                                                                            : V_WORD64;
}

/* Evaluation (Module A + Module B) */
static bool inst_const_lvls(EvalCtx *c, DagNode nd, LevelList lvls, LevelList *out) {
    LevelList il = {c->elvl_len, (uint16_t)nd.aux_b, 0u};
    if (nd.aux_b) {
        if (!vec_grow((void **)&c->elvl, &c->elvl_cap, il.off + nd.aux_b, sizeof(Level)))
            return ctx_err(c, PH_IO, 105u);
        c->elvl_len = il.off + nd.aux_b;
        for (uint32_t j = 0u; j < nd.aux_b && ctx_ok(c); j++) {
            Level sl = lvl_sw(c, nd.child_off + j, lvls);
            c->elvl[il.off + j] = sl;
        }
    }
    return (*out = il), ctx_ok(c);
}
static Val eval_const(EvalCtx *c, uint32_t ii, LevelList il) {
    if (c->slab->imports[ii].kind == 1u)
        return box_v(c, V_DEF_LAZY, (VBox){.u32 = ii, .lvls = il});
    Val ity = eval_node(c, 0u, 0u, il, ii, c->slab->imports[ii].type_root);
    return ctx_ok(c) ? neut_v(c, ity, (Neut){.kind = N_CONST, .u32 = ii, .lvls = il}) : ZV;
}
static Val eval_ref(EvalCtx *c, uint32_t venv, uint32_t ienv, LevelList lvls, uint32_t fid,
                    uint32_t raw) {
    uint32_t tg = raw & 3u, val = raw >> 2;
    if (!tg)
        return eval_node(c, venv, ienv, lvls, fid, val);
    if (!enter_step(c))
        return ZV;
    Val res = tg == 1u      ? eval_const(c, val, (LevelList){0u, 0u, 0u})
              : val >= 256u ? env_get(c, venv, val - 256u)
                            : VI(op_prim_val(inline_prim_op(val)));
    leave_st(c);
    return res;
}
static bool is_gnd_vm_args(EvalCtx *c, Val p, Val i, Val s, bool hg, Val g) {
    uint64_t pc = 0ULL, st = 0ULL, rr[16];
    Val mem = ZV;
    return whnf(c, p).tag == V_SLICE_LIT && whnf(c, i).tag == V_SLICE_LIT &&
           (!hg || whnf(c, g).tag == V_W64_LIT) && get_gnd_vm(c, whnf(c, s), &pc, &st, rr, &mem);
}
static Val eval_node(EvalCtx *c, uint32_t venv, uint32_t ienv, LevelList lvls, uint32_t fid,
                     uint32_t ni) {
    if (!enter_step(c))
        return ZV;
    const DagFrame *fr = get_fr(c, fid);
    DagNode nd = c->slab->nodes[fr->nodes_off + ni];
    const uint32_t *ch = nd.child_cnt ? (c->slab->children + nd.child_off) : NULL;
    Val res = ZV, ev[8] = {{0}};
    uint8_t op = nd.op, pv = op_prim_val(op);
    bool pre = nd.child_cnt && nd.child_cnt <= 8u && op != OP_PI && op != OP_LAM &&
               op != OP_SIGMA && op != OP_PAIR && op != OP_SILVM_STEP && op != OP_SILVM_EXEC &&
               op != OP_SYS && op != OP_PATH && op != OP_PLAM && op != OP_TRANSP &&
               op != OP_HCOMP && op != OP_GLUE && op != OP_GLUE_INTRO;
#define ER(k) eval_ref(c, venv, ienv, lvls, fid, ch[k])
    for (uint16_t k = 0u; pre && k < nd.child_cnt && ctx_ok(c); k++)
        ev[k] = ER(k);
    if (!ctx_ok(c))
        res = ZV;
    else if (pv)
        res = VI(pv);
    else if (op == OP_VAR)
        res = env_get(c, venv, nd.aux_a);
    else if (op == OP_CONST) {
        LevelList il;
        if (inst_const_lvls(c, nd, lvls, &il))
            res = eval_const(c, nd.aux_a, il);
    } else if (op == OP_SORT)
        res = SORT(nd.aux, lvl_sw(c, nd.child_off, lvls));
    else if (op == OP_PI || op == OP_LAM || op == OP_SIGMA)
        res = mk_cl_ast(c, op == OP_PI ? V_PI : (op == OP_LAM ? V_LAM : V_SIGMA), ER(0), CLO_AST,
                        fid, ch[1], 0u, venv, ienv, c->ictx_len, 0u, lvls, ZV);
    else if (op == OP_APP)
        res = apply_val(c, ev[0], ev[1]);
    else if (op == OP_PAIR) {
        Val f = ER(1), s = ER(2);
        res = mk_bx(c, V_PAIR, 0u, f, s, ZV);
    } else if (op == OP_LIFT || op == OP_LIFT_INTRO) {
        Level lu = lvl_sw(c, nd.aux_a, lvls), lv = lvl_sw(c, nd.aux_b, lvls);
        res = box_v(c, op == OP_LIFT ? V_LIFT : V_LIFT_INTRO,
                    (VBox){.l0 = lu, .l1 = lv, .v = {ev[0], ev[1]}});
    } else if (op == OP_SUCC || op == OP_IDF || op == OP_EQS || op == OP_REFL_F ||
               op == OP_REFL_S) {
        uint8_t tg = op == OP_SUCC     ? V_SUCC
                     : op == OP_IDF    ? V_IDF
                     : op == OP_EQS    ? V_EQS
                     : op == OP_REFL_F ? V_REFL_F
                                       : V_REFL_S;
        res = mk_bx(c, tg, 0u, ev[0], ev[1], ev[2]);
    } else if (op == OP_IW) {
        Level uA = lvl_siw(c, nd.iw_meta, lvls), uB = lvl_siw(c, nd.iw_meta + 1u, lvls);
        IWParams p = {nd.aux, {0},   ev[0], ev[1], ev[2], ev[3],
                      ev[4],  ev[5], ev[6], uA,    uB,    lvl_max(c, uA, uB)};
        res = MKIW(push_iw(c, p), ev[7]);
    } else if (op == OP_SUP) {
        Val wt = whnf(c, ev[0]);
        if (ctx_ok(c) && wt.tag == V_IW)
            res =
                box_v(c, V_SUP, (VBox){.u32 = BX(wt).u32, .v = {BX(wt).v[0], ev[1], ev[2], ev[3]}});
    } else if (op == OP_IW_REC)
        res = do_iw_rec(c, ev[0], lvl_siw(c, nd.iw_meta, lvls), ev[1], ev[2]);
    else if (op == OP_W64_LIT)
        res = W64(nd.lit_u64);
    else if (op == OP_WORD_SLICE_LIT)
        res = (Val){V_SLICE_LIT, 0u, 0u, nd.aux_b, (uint64_t)nd.aux_a};
    else if (op == OP_MK_VM_STATE) {
        Val pc = ER(0), st = ER(1), r[16];
        for (uint32_t k = 0u; k < 16u; k++)
            r[k] = ER(2u + k);
        res = mk_vm_box(c, pc, st, r, ER(18));
    } else if (op >= OP_W64_ADD_LO && op <= OP_W64_BIT)
        res = do_alu(c, op, ev[0], ev[1], ev[2]);
    else if (op >= OP_SLICE_LEN && op <= OP_SLICE_ZERO)
        res = do_slice(c, op, ev[0], ev[1], ev[2]);
    else if (op == OP_SILVM_STEP || op == OP_SILVM_EXEC) {
        bool cbl = !c->is_import_check && fid == c->active_frame_id && !c->ictx_len &&
                   !c->slab->mfv[fr->mfv_off + ni] && !c->slab->mfiv[fr->mfv_off + ni];
        if (cbl && c->closed_vm[ni].cached)
            res = c->closed_vm[ni].val;
        else {
            Val p = ER(0), i = ER(1), s = ER(2), g = op == OP_SILVM_EXEC ? ER(3) : ZV;
            bool gnd = cbl && ctx_ok(c) && is_gnd_vm_args(c, p, i, s, op == OP_SILVM_EXEC, g);
            res = do_silvm(c, p, i, s, op == OP_SILVM_EXEC, g);
            if (cbl && ctx_ok(c))
                c->closed_vm[ni] = (CacheEntry){1u, gnd ? 1u : 0u, res};
        }
    } else if (op >= OP_AX_BIN_F && op <= OP_AX_CLMUL_HI)
        res = mk_nf(c, ax_res_ty(c, op, ev), N_AX, op, (uint8_t)nd.child_cnt, 0u, 0u, L0, ev[0],
                    ev[1], ev[2], ev[3], ev[4]);
    /* Module B opcodes 0x80..0xAD */
    else if (op == OP_I0)
        res = V_IV(DNF_ZERO);
    else if (op == OP_I1)
        res = V_IV(DNF_ONE);
    else if (op == OP_IVAR)
        res = V_IV(ienv_get(c, ienv, nd.aux_a));
    else if (op == OP_IMIN)
        res = V_IV(iv_min(c, ev[0].idx, ev[1].idx));
    else if (op == OP_IMAX)
        res = V_IV(iv_max(c, ev[0].idx, ev[1].idx));
    else if (op == OP_IREV)
        res = V_IV(iv_rev(c, ev[0].idx));
    else if (op == OP_F0)
        res = V_FC(DNF_ZERO);
    else if (op == OP_F1)
        res = V_FC(DNF_ONE);
    else if (op == OP_FEQ0)
        res = V_FC(face_eq0(c, ev[0].idx));
    else if (op == OP_FEQ1)
        res = V_FC(face_eq1(c, ev[0].idx));
    else if (op == OP_FAND)
        res = V_FC(face_and(c, ev[0].idx, ev[1].idx));
    else if (op == OP_FOR)
        res = V_FC(face_or(c, ev[0].idx, ev[1].idx));
    else if (op == OP_SYS) {
        Val Av = ER(0);
        uint32_t phis[MAX_SYS_BRANCHES] = {0}, ths[MAX_SYS_BRANCHES] = {0};
        for (uint8_t k = 0u; k < nd.aux && ctx_ok(c); k++) {
            Val fp = ER(1u + 2u * k);
            phis[k] = fp.idx;
            ths[k] = mk_iclo_ast(c, ICLO_THUNK_AST, fid, ch[2u + 2u * k], venv, ienv, lvls);
        }
        if (ctx_ok(c))
            res = do_sys(c, Av, nd.aux, phis, ths);
    } else if (op == OP_PATH) {
        uint32_t al = mk_iclo_ast(c, ICLO_AST, fid, ch[0], venv, ienv, lvls);
        res = mk_path(c, al, ER(1), ER(2));
    } else if (op == OP_PLAM) {
        uint32_t al = mk_iclo_ast(c, ICLO_AST, fid, ch[0], venv, ienv, lvls);
        uint32_t bl = mk_iclo_ast(c, ICLO_AST, fid, ch[1], venv, ienv, lvls);
        res = mk_plam(c, al, bl);
    } else if (op == OP_PAPP)
        res = do_papp(c, ev[0], ev[1].idx);
    else if (op == OP_TRANSP) {
        uint32_t al = mk_iclo_ast(c, ICLO_AST, fid, ch[0], venv, ienv, lvls);
        Val fp = ER(1), u0 = ER(2);
        res = do_transp(c, al, fp.idx, u0);
    } else if (op == OP_HCOMP) {
        Val Av = ER(0), fp = ER(1), u0 = ER(3);
        uint32_t uc = mk_iclo_ast(c, ICLO_AST, fid, ch[2], venv, ienv, lvls);
        res = do_hcomp(c, Av, fp.idx, uc, u0);
    } else if (op == OP_GLUE) {
        Val Av = ER(0), fp = ER(1);
        uint32_t tt = mk_iclo_ast(c, ICLO_THUNK_AST, fid, ch[2], venv, ienv, lvls);
        uint32_t et = mk_iclo_ast(c, ICLO_THUNK_AST, fid, ch[3], venv, ienv, lvls);
        res = do_glue_ty(c, Av, fp.idx, tt, et);
    } else if (op == OP_GLUE_INTRO) {
        Val Av = ER(0), fp = ER(1), av = ER(5);
        uint32_t tt = mk_iclo_ast(c, ICLO_THUNK_AST, fid, ch[2], venv, ienv, lvls);
        uint32_t et = mk_iclo_ast(c, ICLO_THUNK_AST, fid, ch[3], venv, ienv, lvls);
        uint32_t tv = mk_iclo_ast(c, ICLO_THUNK_AST, fid, ch[4], venv, ienv, lvls);
        res = do_glue_intro(c, Av, fp.idx, tt, et, tv, av);
    } else if (op == OP_UNGLUE)
        res = do_unglue(c, ev[0]);
    else if (op == OP_IDF_BOX)
        res = do_id_box(c, ev[0], ev[1], ev[2], ev[3].idx, ev[4]);
    else if (op == OP_IDF_UNBOX)
        res = do_id_unbox(c, ev[0]);
    else if (op == OP_PUSHOUT)
        res = mk_bx(c, V_PUSHOUT, push_po(c, (POParams){ev[0], ev[1], ev[2], ev[3], ev[4]}), ZV, ZV,
                    ZV);
    else if (op == OP_PO_INL || op == OP_PO_INR)
        res = mk_bx(c, op == OP_PO_INL ? V_PO_INL : V_PO_INR, 0u, whnf(c, ev[0]), ev[1], ZV);
    else if (op == OP_PO_PUSH)
        res = do_po_push(c, ev[0], ev[1], ev[2].idx);
    else if (op == OP_PO_REC)
        res = do_po_rec(c, ev[0], ev[1], ev[2], ev[3], ev[4]);
    else if (op == OP_SETQUOT)
        res = mk_bx(c, V_SETQUOT, 0u, ev[0], ev[1], ZV);
    else if (op == OP_QMK)
        res = mk_bx(c, V_QMK, 0u, whnf(c, ev[0]), ev[1], ZV);
    else if (op == OP_QEQ)
        res = do_qeq(c, whnf(c, ev[0]), ev[1], ev[2], ev[3], ev[4].idx);
    else if (op == OP_QTRUNC)
        res = do_qtrunc(c, whnf(c, ev[0]), ev[1], ev[2], ev[3], ev[4], ev[5].idx, ev[6].idx);
    else if (op == OP_SETQUOT_REC)
        res = do_setquot_rec(c, ev[0], ev[1], ev[2], ev[3], ev[4]);
    else if (op == OP_PROPTRUNC)
        res = mk_bx(c, V_PROPTRUNC, 0u, ev[0], ZV, ZV);
    else if (op == OP_TMK)
        res = mk_bx(c, V_TMK, 0u, whnf(c, ev[0]), ev[1], ZV);
    else if (op == OP_TSQUASH)
        res = do_tsquash(c, whnf(c, ev[0]), ev[1], ev[2], ev[3].idx);
    else if (op == OP_PROPTRUNC_REC)
        res = do_proptrunc_rec(c, ev[0], ev[1], ev[2], ev[3]);
    else if (op == OP_IM)
        res = MKIM(push_im(c, (IMParams){ev[0], ev[1], ev[2], ev[3], L0, L0}), ev[4]);
    else if (op == OP_IM_HEAD)
        res = do_im_head(c, ev[0]);
    else if (op == OP_IM_TAIL)
        res = do_im_tail(c, ev[0]);
    else if (op == OP_IM_COREC) {
        Val wm = whnf(c, ev[0]);
        if (ctx_ok(c) && wm.tag == V_IM)
            res = box_v(
                c, V_IM_COREC,
                (VBox){.u32 = BX(wm).u32, .v = {BX(wm).v[0], ev[1], ev[2], ev[3], ev[4], ZV}});
    } else if (op == OP_IM_BISIM) {
        Val wm = whnf(c, ev[0]);
        if (ctx_ok(c) && wm.tag == V_IM) {
            uint32_t bic =
                push_iclo(c, (IClos){.kind = ICLO_IW_LINE,
                                     .v = {wm, ev[1], mk_bx(c, V_PAIR, 0u, ev[2], ev[3], ZV),
                                           mk_bx(c, V_PAIR, 0u, ev[4], ev[5], ZV), ev[6]}});
            res = mk_plam(c, mk_iclo_const(c, wm), bic);
        }
    } else
        res = do_elim(c, op, nd.aux, ev);
#undef ER
    leave_st(c);
    return res;
}

/* Type-directed conv, conv_under_face & Module A+B conv_neutral */
#define CV(t, x, y) conv(c, cl, icl, (t), (x), (y))
static void rec_sig(EvalCtx *c, uint8_t ht, Val P, Val *b0, Val *st) {
    *b0 = ht == V_BOOL ? VI(V_FALSE) : ht == V_NAT ? VI(V_ZERO) : W64(0);
    *st = ht == V_BOOL ? apply_val(c, P, VI(V_TRUE))
                       : mk_pi_k(c, VI(ht), ht == V_NAT ? CLO_NAT_STEP : CLO_BINREC_STEP, 0u, 0u,
                                 L0, P, ZV, ZV);
}
static bool conv_iw_p(EvalCtx *c, uint32_t cl, uint32_t icl, uint32_t iw1, uint32_t iw2) {
    IWParams p1 = IW(iw1), p2 = IW(iw2);
    return p1.stage == p2.stage && CV(S0, p1.I, p2.I) && CV(mk_arr(c, p1.I, S0), p1.A, p2.A) &&
           CV(IWPI(iw1, CLO_IW_FAM1, 0u, L0, ZV), p1.k_fin, p2.k_fin) &&
           CV(IWPI(iw1, CLO_IW_FAM1, 1u, L0, ZV), p1.r_fin, p2.r_fin) &&
           CV(IWPI(iw1, CLO_IW_FAM1, 2u, L0, ZV), p1.has_inf, p2.has_inf) &&
           CV(IWPI(iw1, CLO_IW_FAM1, 3u, L0, ZV), p1.B, p2.B) &&
           CV(IWPI(iw1, CLO_IW_FAM1, 4u, L0, ZV), p1.r_inf, p2.r_inf);
}
static bool conv_iw_ms(EvalCtx *c, uint32_t cl, uint32_t icl, uint32_t iw, Level l0, const Val a[6],
                       const Val b[6]) {
    return CV(IWPI(iw, CLO_IW_MOTIVE, 0u, L0, ZV), a[0], b[0]) &&
           CV(IWPI(iw, CLO_IW_STEP, 0u, l0, a[0]), a[1], b[1]);
}
static bool conv_po_p(EvalCtx *c, uint32_t cl, uint32_t icl, uint32_t po1, uint32_t po2) {
    POParams p1 = PO(po1), p2 = PO(po2);
    return CV(F0_S, p1.A, p2.A) && CV(F0_S, p1.B, p2.B) && CV(F0_S, p1.C, p2.C) &&
           CV(mk_arr(c, p1.C, p1.A), p1.f, p2.f) && CV(mk_arr(c, p1.C, p1.B), p1.g, p2.g);
}
static bool conv_im_p(EvalCtx *c, uint32_t cl, uint32_t icl, uint32_t im1, uint32_t im2) {
    IMParams p1 = IM(im1), p2 = IM(im2);
    return CV(F0_S, p1.I, p2.I) && CV(mk_arr(c, p1.I, F0_S), p1.A, p2.A) &&
           CV(mk_pi_k(c, p1.I, CLO_IM_B_TY, 0u, im1, L0, ZV, ZV, ZV), p1.B, p2.B) &&
           CV(mk_pi_k(c, p1.I, CLO_IM_R_TY, 0u, im1, L0, ZV, ZV, ZV), p1.r, p2.r);
}
static bool conv_neutral(EvalCtx *c, uint32_t cl, uint32_t icl, uint32_t ni1, uint32_t ni2,
                         Val *out);
static bool cn_h(EvalCtx *c, uint32_t cl, uint32_t icl, uint32_t n1, uint32_t n2, uint8_t tg,
                 Val *ft) {
    return conv_neutral(c, cl, icl, n1, n2, ft) && (*ft = whnf(c, *ft)).tag == tg;
}
static bool conv_neutral(EvalCtx *c, uint32_t cl, uint32_t icl, uint32_t ni1, uint32_t ni2,
                         Val *out) {
    if (!enter_step(c))
        return false;
    Neut a = c->neuts[ni1], b = c->neuts[ni2];
    bool ok = false;
    Val rty = ZV, ft = ZV;
    uint8_t k = a.kind;
    if (k != b.kind)
        ok = false;
    else if (k == N_VAR)
        ok = (a.u32 == b.u32), rty = a.v[0];
    else if (k == N_CONST) {
        ok = (a.u32 == b.u32 && a.lvls.len == b.lvls.len);
        for (uint16_t j = 0u; ok && j < a.lvls.len; j++)
            ok = lvl_eq(c, c->elvl[a.lvls.off + j], c->elvl[b.lvls.off + j]);
        if (ok)
            rty = eval_node(c, 0u, 0u, a.lvls, a.u32, c->slab->imports[a.u32].type_root);
    } else if (k == N_APP) {
        if ((ok = cn_h(c, cl, icl, a.n0, b.n0, V_PI, &ft) && CV(BX(ft).v[0], a.v[0], b.v[0])))
            rty = apply_clo(c, BX(ft).clo, a.v[0]);
    } else if (k == N_FST || k == N_SND) {
        if ((ok = cn_h(c, cl, icl, a.n0, b.n0, V_SIGMA, &ft))) {
            VBox fb = BX(ft);
            rty = k == N_FST ? fb.v[0] : apply_clo(c, fb.clo, do_e1(c, OP_FST, 0, REN(a.n0, ft)));
        }
    } else if (k == N_LOWER) {
        if ((ok = cn_h(c, cl, icl, a.n0, b.n0, V_LIFT, &ft)))
            rty = BX(ft).v[0];
    } else if (k == N_EMPTY_REC || k == N_BOOL_REC || k == N_NAT_REC || k == N_W64_BIN_REC) {
        uint8_t ht = k == N_EMPTY_REC  ? V_EMPTY
                     : k == N_BOOL_REC ? V_BOOL
                     : k == N_NAT_REC  ? V_NAT
                                       : V_WORD64;
        Val T = VI(ht), b0 = ZV, s2 = ZV;
        bool sc_ok = a.aux == b.aux &&
                     (a.aux ? CV(T, a.v[3], b.v[3]) : cn_h(c, cl, icl, a.n0, b.n0, ht, &ft));
        if (sc_ok && CV(mk_arr(c, T, S0), a.v[0], b.v[0])) {
            if (k != N_EMPTY_REC)
                rec_sig(c, ht, a.v[0], &b0, &s2);
            if ((ok = k == N_EMPTY_REC ||
                      (CV(apply_val(c, a.v[0], b0), a.v[1], b.v[1]) && CV(s2, a.v[2], b.v[2]))))
                rty = apply_val(c, a.v[0], a.aux ? a.v[3] : REN(a.n0, T));
        }
    } else if (k == N_IW_REC) {
        if ((ok = cn_h(c, cl, icl, a.n0, b.n0, V_IW, &ft) &&
                  conv_iw_ms(c, cl, icl, BX(ft).u32, a.l0, a.v, b.v))) {
            Val iv = BX(ft).v[0];
            rty = app2(c, a.v[0], iv, REN(a.n0, ft));
        }
    } else if (k == N_IW_MAP_IH) {
        if (cn_h(c, cl, icl, a.n0, b.n0, V_NAT, &ft) && conv_iw_p(c, cl, icl, a.u32, b.u32) &&
            conv_iw_ms(c, cl, icl, a.u32, a.l0, a.v, b.v) &&
            CV(mk_arr(c, VI(V_NAT), IW(a.u32).I), a.v[2], b.v[2])) {
            Val nv = REN(a.n0, VI(V_NAT));
            if ((ok = CV(iw_chfin_at(c, a.u32, a.v[2], nv), a.v[3], b.v[3])))
                rty = iw_ihfin_at(c, a.u32, a.v[0], a.l0, a.v[2], nv, a.v[3]);
        }
    } else if (k == N_IW_MAP_INF) {
        if (cn_h(c, cl, icl, a.n0, b.n0, V_BOOL, &ft) && conv_iw_p(c, cl, icl, a.u32, b.u32) &&
            conv_iw_ms(c, cl, icl, a.u32, a.l0, a.v, b.v) && CV(IW(a.u32).I, a.v[2], b.v[2]) &&
            CV(apply_val(c, IW(a.u32).A, a.v[2]), a.v[3], b.v[3])) {
            Val hv = REN(a.n0, VI(V_BOOL));
            if ((ok = CV(iw_chinf_m(c, a.u32, a.v[2], a.v[3], hv), a.v[4], b.v[4])))
                rty = iw_ihinf(c, a.u32, a.v[0], a.l0, a.v[2], a.v[3], a.v[4]);
        }
    } else if (k == N_J_F || k == N_J_S || k == N_K_S) {
        bool isf = k == N_J_F, isk = k == N_K_S;
        uint8_t et = isf ? V_IDF : V_EQS, rt = isf ? V_REFL_F : V_REFL_S;
        bool sc_ok = false;
        Val A = ZV, ax = ZV, y = ZV, p_sc = ZV;
        if (a.aux == b.aux && a.aux && isf) {
            A = a.v[0];
            ax = a.v[1];
            y = a.v[4];
            ft = mk_bx(c, V_IDF, 0u, A, ax, y);
            sc_ok = CV(F0_S, a.v[0], b.v[0]) && CV(A, a.v[1], b.v[1]) && CV(A, a.v[4], b.v[4]) &&
                    CV(ft, a.v[5], b.v[5]);
            p_sc = a.v[5];
        } else if (a.aux == b.aux && !a.aux && cn_h(c, cl, icl, a.n0, b.n0, et, &ft)) {
            A = BX(ft).v[0];
            ax = BX(ft).v[1];
            y = BX(ft).v[2];
            p_sc = REN(a.n0, ft);
            sc_ok = true;
        }
        if (sc_ok) {
            Val eq = mk_bx(c, V_EQS, 0u, A, ax, ax), rf = mk_bx(c, rt, 0u, A, ax, ZV);
            Val mty = isk ? mk_arr(c, eq, S0)
                          : mk_pi_k(c, A, CLO_ID_MOTIVE, et, 0u, L0, A, ax,
                                    SORT(isf ? STAGE_F : STAGE_S, L0));
            if ((ok = CV(mty, a.v[2], b.v[2]) &&
                      CV(isk ? apply_val(c, a.v[2], rf) : app2(c, a.v[2], ax, rf), a.v[3], b.v[3])))
                rty = isk ? apply_val(c, a.v[2], REN(a.n0, eq)) : app2(c, a.v[2], y, p_sc);
        }
    } else if (k >= N_ALU && k <= N_SILVM_EXEC) {
        ok = (a.op == b.op && a.aux == b.aux);
        for (uint16_t j = 0u; ok && j < op_arity(a.op); j++)
            ok = CV(VI(fixed_arg_tg(a.op, j)), a.v[j], b.v[j]);
        rty = VI(fixed_res_tg(a.op));
    } else if (k == N_AX) {
        ok = (a.op == b.op);
        for (uint8_t j = 0u; ok && j < a.aux; j++)
            ok = CV(ax_prem_ty(c, a.op, j, a.v), a.v[j], b.v[j]);
        if (ok && ctx_ok(c))
            rty = ax_res_ty(c, a.op, a.v);
    } else if (k == N_PAPP) {
        if ((ok = dnf_eq(c, a.u32, b.u32) && cn_h(c, cl, icl, a.n0, b.n0, V_PATH, &ft)))
            rty = apply_iclo(c, BX(ft).u32, a.u32);
    } else if (k == N_TRANSP) {
        if (dnf_eq(c, a.u32b, b.u32b)) {
            if (icl >= MAX_ICTX_LEN)
                ctx_err(c, PH_INFER, 612u);
            else {
                uint32_t ia = DNF_ATOM_BASE + icl, sic = c->ictx_len;
                c->ictx_len = icl + 1u;
                Val a1 = apply_iclo(c, a.u32, ia), b1 = apply_iclo(c, b.u32, ia);
                bool eq_ln = conv(c, cl, icl + 1u, F0_S, a1, b1);
                c->ictx_len = sic;
                if ((ok = eq_ln && CV(apply_iclo(c, a.u32, DNF_ZERO), a.v[0], b.v[0])))
                    rty = apply_iclo(c, a.u32, DNF_ONE);
            }
        }
    } else if (k == N_UNGLUE) {
        if ((ok = cn_h(c, cl, icl, a.n0, b.n0, V_GLUE, &ft)))
            rty = BX(ft).v[0];
    } else if (k == N_IDF_UNBOX) {
        if ((ok = cn_h(c, cl, icl, a.n0, b.n0, V_IDF, &ft)))
            rty = mk_path_const(c, BX(ft).v[0], BX(ft).v[1], BX(ft).v[2]);
    } else if (k == N_PO_REC) {
        if (cn_h(c, cl, icl, a.n0, b.n0, V_PUSHOUT, &ft)) {
            uint32_t po = BX(ft).u32;
            POParams pp = PO(po);
            Val fl_ty = mk_pi_k(c, pp.A, CLO_PO_SIDE, 0u, po, L0, ft, a.v[0], ZV);
            Val fr_ty = mk_pi_k(c, pp.B, CLO_PO_SIDE, 1u, po, L0, ft, a.v[0], ZV);
            Val fp_ty = mk_pi_k5(c, pp.C, CLO_PO_FP, 0u, po, ft, a.v[0], a.v[1], a.v[2], ZV);
            if ((ok = CV(mk_arr(c, ft, F0_S), a.v[0], b.v[0]) && CV(fl_ty, a.v[1], b.v[1]) &&
                      CV(fr_ty, a.v[2], b.v[2]) && CV(fp_ty, a.v[3], b.v[3])))
                rty = apply_val(c, a.v[0], REN(a.n0, ft));
        }
    } else if (k == N_SETQUOT_REC) {
        if (cn_h(c, cl, icl, a.n0, b.n0, V_SETQUOT, &ft)) {
            Val A = BX(ft).v[0], R = BX(ft).v[1];
            Val is_ty = mk_pi_k(c, ft, CLO_SQ_ISSET, 0u, 0u, L0, a.v[0], ZV, ZV);
            Val f_ty = mk_pi_k(c, A, CLO_SQ_F, 0u, 0u, L0, ft, a.v[0], ZV);
            Val feq_ty = mk_pi_k5(c, A, CLO_SQ_FEQ1, 0u, 0u, ft, a.v[0], a.v[2], A, R);
            if ((ok = CV(mk_arr(c, ft, F0_S), a.v[0], b.v[0]) && CV(is_ty, a.v[1], b.v[1]) &&
                      CV(f_ty, a.v[2], b.v[2]) && CV(feq_ty, a.v[3], b.v[3])))
                rty = apply_val(c, a.v[0], REN(a.n0, ft));
        }
    } else if (k == N_PROPTRUNC_REC) {
        if (cn_h(c, cl, icl, a.n0, b.n0, V_PROPTRUNC, &ft)) {
            Val A = BX(ft).v[0];
            Val ip_ty = mk_pi_k(c, ft, CLO_PT_ISPROP, 0u, 0u, L0, a.v[0], ZV, ZV);
            Val f_ty = mk_pi_k(c, A, CLO_PT_F, 0u, 0u, L0, ft, a.v[0], ZV);
            if ((ok = CV(mk_arr(c, ft, F0_S), a.v[0], b.v[0]) && CV(ip_ty, a.v[1], b.v[1]) &&
                      CV(f_ty, a.v[2], b.v[2])))
                rty = apply_val(c, a.v[0], REN(a.n0, ft));
        }
    } else if (k == N_IM_HEAD) {
        if ((ok = cn_h(c, cl, icl, a.n0, b.n0, V_IM, &ft)))
            rty = apply_val(c, IM(BX(ft).u32).A, BX(ft).v[0]);
    } else if (k == N_IM_TAIL) {
        if ((ok = cn_h(c, cl, icl, a.n0, b.n0, V_IM, &ft))) {
            uint32_t im = BX(ft).u32;
            Val idx = BX(ft).v[0], hv = do_im_head(c, REN(a.n0, ft));
            rty = mk_pi_k(c, app2(c, IM(im).B, idx, hv), CLO_IM_TAIL_TY, 0u, im, L0, idx, hv, ZV);
        }
    }
    leave_st(c);
    return (ok && ctx_ok(c)) ? ((*out = rty), true) : false;
}

static bool conv_lazy_spec(EvalCtx *c, uint32_t cl, uint32_t icl, uint32_t imp, LevelList lvls,
                           uint32_t sp1, uint32_t sp2) {
    uint32_t sl = c->spines[sp1].len;
    Val *a = (Val *)malloc((size_t)sl * 2u * sizeof(Val));
    if (!a)
        return ctx_err(c, PH_IO, 105u);
    for (uint32_t k = sl, w1 = sp1, w2 = sp2; k;
         k--, w1 = c->spines[w1].prev, w2 = c->spines[w2].prev)
        a[k - 1u] = c->spines[w1].val, a[sl + k - 1u] = c->spines[w2].val;
    Val cty = eval_node(c, 0u, 0u, lvls, imp, c->slab->imports[imp].type_root);
    bool ok = ctx_ok(c);
    for (uint32_t j = 0u; ok && j < sl; j++) {
        cty = whnf(c, cty);
        ok = ctx_ok(c) && cty.tag == V_PI && CV(BX(cty).v[0], a[j], a[sl + j]);
        if (ok)
            cty = apply_clo(c, BX(cty).clo, a[j]), ok = ctx_ok(c);
    }
    free(a);
    return ok && ctx_ok(c);
}

static bool conv_under_face(EvalCtx *c, uint32_t cl, uint32_t icl, uint32_t phi, Val ty, Val v1,
                            Val v2) {
    if (!ctx_ok(c))
        return false;
    if (dnf_is_bot(c, phi))
        return true;
    if (dnf_is_top(c, phi))
        return conv(c, cl, icl, ty, v1, v2);
    Dnf df = c->dnfs[phi];
    for (uint32_t m = 0u; m < df.len && ctx_ok(c); m++) {
        ISub sc = isub_from_cube(icl, df.c[m]);
        if (!conv(c, cl, icl, act_val(c, ty, &sc), act_val(c, v1, &sc), act_val(c, v2, &sc)))
            return false;
    }
    return ctx_ok(c);
}

static bool conv(EvalCtx *c, uint32_t cl, uint32_t icl, Val ty, Val v1, Val v2) {
    if (!enter_step(c))
        return false;
    uint32_t saved_ic = c->ictx_len;
    c->ictx_len = icl;
    Val wty = whnf(c, ty);
    bool ok = false;
    if (!ctx_ok(c))
        ok = false;
    else if (wty.tag == V_UNIT)
        ok = true;
    else if (wty.tag == V_PI) {
        VBox wb = BX(wty);
        Val x = NVAR(wb.v[0], cl);
        ok = ctx_ok(c) && conv(c, cl + 1u, icl, apply_clo(c, wb.clo, x), apply_val(c, v1, x),
                               apply_val(c, v2, x));
    } else if (wty.tag == V_SIGMA) {
        VBox wb = BX(wty);
        Val f1 = do_e1(c, OP_FST, 0, v1), f2 = do_e1(c, OP_FST, 0, v2);
        ok = ctx_ok(c) && CV(wb.v[0], f1, f2) &&
             CV(apply_clo(c, wb.clo, f1), do_e1(c, OP_SND, 0, v1), do_e1(c, OP_SND, 0, v2));
    } else if (wty.tag == V_LIFT) {
        Val A = BX(wty).v[0];
        ok = CV(A, do_e1(c, OP_LIFT_LOWER, 0, v1), do_e1(c, OP_LIFT_LOWER, 0, v2));
    } else if (wty.tag == V_PATH) {
        if (icl >= MAX_ICTX_LEN)
            ctx_err(c, PH_INFER, 612u);
        else {
            uint32_t ia = DNF_ATOM_BASE + icl;
            c->ictx_len = icl + 1u;
            Val ai = apply_iclo(c, BX(wty).u32, ia);
            Val p1 = do_papp(c, v1, ia), p2 = do_papp(c, v2, ia);
            ok = ctx_ok(c) && conv(c, cl, icl + 1u, ai, p1, p2);
            c->ictx_len = icl;
        }
    } else if (wty.tag == V_GLUE) {
        VBox gb = BX(wty);
        ok = CV(gb.v[0], do_unglue(c, v1), do_unglue(c, v2));
        if (ok && !dnf_is_bot(c, gb.u32)) {
            Dnf df = c->dnfs[gb.u32];
            for (uint32_t m = 0u; ok && m < df.len && ctx_ok(c); m++) {
                ISub sc = isub_from_cube(icl, df.c[m]);
                Val Tc = apply_iclo(c, act_iclo(c, gb.u32b, &sc), DNF_ZERO);
                ok = conv(c, cl, icl, Tc, act_val(c, v1, &sc), act_val(c, v2, &sc));
            }
        }
    } else if (v1.tag == V_DEF_LAZY || v2.tag == V_DEF_LAZY) {
        bool b1 = v1.tag == V_DEF_LAZY, b2 = v2.tag == V_DEF_LAZY, spec = false;
        uint32_t i1 = b1 ? BX(v1).u32 : 0u, i2 = b2 ? BX(v2).u32 : 0u;
        if (b1 && b2) {
            uint32_t sp1 = (uint32_t)v1.data, sp2 = (uint32_t)v2.data;
            LevelList l1 = BX(v1).lvls, l2 = BX(v2).lvls;
            uint32_t n1 = sp1 ? c->spines[sp1].len : 0u, n2 = sp2 ? c->spines[sp2].len : 0u;
            bool same = (i1 == i2 && n1 == n2 && l1.len == l2.len);
            for (uint16_t j = 0u; same && j < l1.len; j++)
                same = lvl_eq(c, c->elvl[l1.off + j], c->elvl[l2.off + j]);
            spec = same && (!n1 || conv_lazy_spec(c, cl, icl, i1, l1, sp1, sp2));
        }
        ok = spec ? ctx_ok(c)
                  : (ctx_ok(c) && CV(wty, (b1 && (!b2 || i1 >= i2)) ? unfold_def(c, v1) : v1,
                                     (b2 && (!b1 || i2 >= i1)) ? unfold_def(c, v2) : v2));
    } else if (v1.tag == V_SYS && v2.tag == V_SYS) {
        SysBox s1 = c->syss[v1.idx], s2 = c->syss[v2.idx];
        uint32_t c1 = DNF_ZERO, c2 = DNF_ZERO;
        for (uint8_t k = 0u; k < s1.count; k++)
            c1 = face_or(c, c1, s1.phi[k]);
        for (uint8_t k = 0u; k < s2.count; k++)
            c2 = face_or(c, c2, s2.phi[k]);
        ok = dnf_eq(c, c1, c2) && conv_under_face(c, cl, icl, c1, wty, v1, v2);
    } else if (v1.tag == v2.tag) {
        uint8_t tg = v1.tag;
        if (tg <= V_VM_STATE)
            ok = true;
        else if (tg == V_W64_LIT)
            ok = (v1.data == v2.data);
        else if (tg == V_SLICE_LIT) {
            ok = (v1.idx == v2.idx);
            for (uint32_t j = 0u; ok && j < v1.idx; j++)
                ok = (slice_at(c, v1, j) == slice_at(c, v2, j));
        } else if (tg == V_IVAL || tg == V_FACE)
            ok = dnf_eq(c, v1.idx, v2.idx);
        else if (tg == V_SORT)
            ok = BX(v1).aux == BX(v2).aux && lvl_eq(c, BX(v1).l0, BX(v2).l0);
        else if (tg == V_PI || tg == V_SIGMA) {
            Val A1 = BX(v1).v[0], A2 = BX(v2).v[0];
            Clos B1 = BX(v1).clo, B2 = BX(v2).clo;
            if (CV(S0, A1, A2)) {
                Val x = NVAR(A1, cl);
                ok = ctx_ok(c) &&
                     conv(c, cl + 1u, icl, S0, apply_clo(c, B1, x), apply_clo(c, B2, x));
            }
        } else if (tg == V_LIFT) {
            VBox b1 = BX(v1), b2 = BX(v2);
            ok = lvl_eq(c, b1.l0, b2.l0) &&
                 lvl_eq(c, lvl_max(c, b1.l0, b1.l1), lvl_max(c, b2.l0, b2.l1)) &&
                 CV(SORT(STAGE_S, b1.l0), b1.v[0], b2.v[0]);
        } else if (tg == V_SUCC)
            ok = CV(VI(V_NAT), BX(v1).v[0], BX(v2).v[0]);
        else if (tg == V_IW)
            ok = conv_iw_p(c, cl, icl, BX(v1).u32, BX(v2).u32) &&
                 CV(IW(BX(v1).u32).I, BX(v1).v[0], BX(v2).v[0]);
        else if (tg == V_SUP && wty.tag == V_IW) {
            uint32_t iw = BX(wty).u32;
            Val iv = BX(wty).v[0];
            VBox s1 = BX(v1), s2 = BX(v2);
            ok = CV(apply_val(c, IW(iw).A, iv), s1.v[1], s2.v[1]) &&
                 CV(iw_chfin(c, iw, iv, s1.v[1]), s1.v[2], s2.v[2]) &&
                 CV(iw_chinf(c, iw, iv, s1.v[1]), s1.v[3], s2.v[3]);
        } else if (tg == V_IDF || tg == V_EQS) {
            VBox b1 = BX(v1), b2 = BX(v2);
            ok = CV(SORT(tg == V_IDF ? STAGE_F : STAGE_S, L0), b1.v[0], b2.v[0]) &&
                 CV(b1.v[0], b1.v[1], b2.v[1]) && CV(b1.v[0], b1.v[2], b2.v[2]);
        } else if (tg == V_REFL_F || tg == V_REFL_S)
            ok = (wty.tag == (tg == V_REFL_F ? V_IDF : V_EQS));
        else if (tg == V_MK_VM_STATE) {
            VMStateBox m1 = c->vms[v1.idx], m2 = c->vms[v2.idx];
            ok = CV(VI(V_WORD64), m1.pc, m2.pc) && CV(VI(V_WORD64), m1.status, m2.status);
            for (uint32_t k = 0u; ok && k < 16u; k++)
                ok = CV(VI(V_WORD64), m1.r[k], m2.r[k]);
            if (ok)
                ok = CV(VI(V_WORD_SLICE), m1.mem, m2.mem);
        } else if (tg == V_PATH) {
            VBox b1 = BX(v1), b2 = BX(v2);
            if (icl >= MAX_ICTX_LEN)
                ctx_err(c, PH_INFER, 612u);
            else {
                uint32_t ia = DNF_ATOM_BASE + icl;
                c->ictx_len = icl + 1u;
                Val a1 = apply_iclo(c, b1.u32, ia), a2 = apply_iclo(c, b2.u32, ia);
                bool ln_ok = conv(c, cl, icl + 1u, F0_S, a1, a2);
                c->ictx_len = icl;
                ok = ln_ok && CV(apply_iclo(c, b1.u32, DNF_ZERO), b1.v[0], b2.v[0]) &&
                     CV(apply_iclo(c, b1.u32, DNF_ONE), b1.v[1], b2.v[1]);
            }
        } else if (tg == V_GLUE) {
            VBox b1 = BX(v1), b2 = BX(v2);
            ok = dnf_eq(c, b1.u32, b2.u32) && CV(F0_S, b1.v[0], b2.v[0]);
            if (ok && !dnf_is_bot(c, b1.u32)) {
                Dnf df = c->dnfs[b1.u32];
                for (uint32_t m = 0u; ok && m < df.len && ctx_ok(c); m++) {
                    ISub sc = isub_from_cube(icl, df.c[m]);
                    Val T1 = apply_iclo(c, act_iclo(c, b1.u32b, &sc), DNF_ZERO);
                    Val T2 = apply_iclo(c, act_iclo(c, b2.u32b, &sc), DNF_ZERO);
                    Val e1 = apply_iclo(c, act_iclo(c, b1.u32c, &sc), DNF_ZERO);
                    Val e2 = apply_iclo(c, act_iclo(c, b2.u32c, &sc), DNF_ZERO);
                    Val Ac = act_val(c, b1.v[0], &sc);
                    ok = conv(c, cl, icl, F0_S, T1, T2) &&
                         conv(c, cl, icl, mk_equiv(c, T1, Ac), e1, e2);
                }
            }
        } else if (tg == V_IDF_BOX && wty.tag == V_IDF) {
            VBox b1 = BX(v1), b2 = BX(v2), wb = BX(wty);
            ok = dnf_eq(c, b1.u32, b2.u32) &&
                 CV(mk_path_const(c, wb.v[0], wb.v[1], wb.v[2]), b1.v[3], b2.v[3]);
        } else if (tg == V_HCOMP) {
            VBox b1 = BX(v1), b2 = BX(v2);
            ok = dnf_eq(c, b1.u32, b2.u32) && CV(b1.v[0], b1.v[1], b2.v[1]);
            if (ok && !dnf_is_bot(c, b1.u32)) {
                if (icl >= MAX_ICTX_LEN)
                    ok = ctx_err(c, PH_INFER, 612u);
                else {
                    Dnf df = c->dnfs[b1.u32];
                    uint32_t ia = DNF_ATOM_BASE + icl;
                    for (uint32_t m = 0u; ok && m < df.len && ctx_ok(c); m++) {
                        ISub sc = isub_from_cube(icl, df.c[m]);
                        Val tc = act_val(c, b1.v[0], &sc);
                        uint32_t ic1 = act_iclo(c, b1.u32b, &sc), ic2 = act_iclo(c, b2.u32b, &sc);
                        c->ictx_len = icl + 1u;
                        Val u1 = apply_iclo(c, ic1, ia), u2 = apply_iclo(c, ic2, ia);
                        ok = conv(c, cl, icl + 1u, tc, u1, u2);
                        c->ictx_len = icl;
                    }
                }
            }
        } else if (tg == V_TRANSP_IM) {
            VBox b1 = BX(v1), b2 = BX(v2);
            if (dnf_eq(c, b1.u32b, b2.u32b)) {
                if (icl >= MAX_ICTX_LEN)
                    ctx_err(c, PH_INFER, 612u);
                else {
                    uint32_t ia = DNF_ATOM_BASE + icl;
                    c->ictx_len = icl + 1u;
                    Val a1 = apply_iclo(c, b1.u32, ia), a2 = apply_iclo(c, b2.u32, ia);
                    bool ln_ok = conv(c, cl, icl + 1u, F0_S, a1, a2);
                    c->ictx_len = icl;
                    ok = ln_ok && CV(apply_iclo(c, b1.u32, DNF_ZERO), b1.v[0], b2.v[0]);
                }
            }
        } else if (tg == V_PUSHOUT)
            ok = conv_po_p(c, cl, icl, BX(v1).u32, BX(v2).u32);
        else if (tg == V_PO_INL && wty.tag == V_PUSHOUT)
            ok = CV(PO(BX(wty).u32).A, BX(v1).v[1], BX(v2).v[1]);
        else if (tg == V_PO_INR && wty.tag == V_PUSHOUT)
            ok = CV(PO(BX(wty).u32).B, BX(v1).v[1], BX(v2).v[1]);
        else if (tg == V_PO_PUSH && wty.tag == V_PUSHOUT)
            ok = dnf_eq(c, BX(v1).u32, BX(v2).u32) &&
                 CV(PO(BX(wty).u32).C, BX(v1).v[1], BX(v2).v[1]);
        else if (tg == V_SETQUOT) {
            VBox b1 = BX(v1), b2 = BX(v2);
            ok = CV(F0_S, b1.v[0], b2.v[0]) &&
                 CV(mk_arr(c, b1.v[0], mk_arr(c, b1.v[0], F0_S)), b1.v[1], b2.v[1]);
        } else if (tg == V_QMK && wty.tag == V_SETQUOT)
            ok = CV(BX(wty).v[0], BX(v1).v[1], BX(v2).v[1]);
        else if (tg == V_QEQ && wty.tag == V_SETQUOT) {
            VBox b1 = BX(v1), b2 = BX(v2), wb = BX(wty);
            ok = dnf_eq(c, b1.u32, b2.u32) && CV(wb.v[0], b1.v[1], b2.v[1]) &&
                 CV(wb.v[0], b1.v[2], b2.v[2]) &&
                 CV(app2(c, wb.v[1], b1.v[1], b1.v[2]), b1.v[3], b2.v[3]);
        } else if (tg == V_QTRUNC && wty.tag == V_SETQUOT) {
            VBox b1 = BX(v1), b2 = BX(v2);
            Val pty = mk_path_const(c, wty, b1.v[1], b1.v[2]);
            ok = dnf_eq(c, b1.u32, b2.u32) && dnf_eq(c, b1.u32b, b2.u32b) &&
                 CV(wty, b1.v[1], b2.v[1]) && CV(wty, b1.v[2], b2.v[2]) &&
                 CV(pty, b1.v[3], b2.v[3]) && CV(pty, b1.v[4], b2.v[4]);
        } else if (tg == V_PROPTRUNC)
            ok = CV(F0_S, BX(v1).v[0], BX(v2).v[0]);
        else if (tg == V_TMK && wty.tag == V_PROPTRUNC)
            ok = CV(BX(wty).v[0], BX(v1).v[1], BX(v2).v[1]);
        else if (tg == V_TSQUASH && wty.tag == V_PROPTRUNC)
            ok = dnf_eq(c, BX(v1).u32, BX(v2).u32) && CV(wty, BX(v1).v[1], BX(v2).v[1]) &&
                 CV(wty, BX(v1).v[2], BX(v2).v[2]);
        else if (tg == V_IM)
            ok = conv_im_p(c, cl, icl, BX(v1).u32, BX(v2).u32) &&
                 CV(IM(BX(v1).u32).I, BX(v1).v[0], BX(v2).v[0]);
        else if (tg == V_IM_COREC && wty.tag == V_IM) {
            uint32_t im = BX(wty).u32;
            Val idx = BX(wty).v[0];
            VBox b1 = BX(v1), b2 = BX(v2);
            Val s_ty = mk_arr(c, IM(im).I, F0_S);
            Val hs_ty = mk_pi_k(c, IM(im).I, CLO_IM_HSTEP, 0u, im, L0, b1.v[1], ZV, ZV);
            Val ts_ty = mk_pi_k(c, IM(im).I, CLO_IM_TSTEP1, 0u, im, L0, b1.v[1], b1.v[2], ZV);
            ok = CV(s_ty, b1.v[1], b2.v[1]) && CV(hs_ty, b1.v[2], b2.v[2]) &&
                 CV(ts_ty, b1.v[3], b2.v[3]) && CV(apply_val(c, b1.v[1], idx), b1.v[4], b2.v[4]);
        } else if (tg == V_IM_BISIM && wty.tag == V_IM) {
            uint32_t im = BX(wty).u32;
            Val idx = BX(wty).v[0];
            VBox b1 = BX(v1), b2 = BX(v2);
            Val rel_ty = mk_pi_k(c, IM(im).I, CLO_IM_REL1, 0u, im, L0, ZV, ZV, ZV);
            Val bh_ty = mk_pi_k(c, IM(im).I, CLO_IM_BH1, 0u, im, L0, b1.v[1], ZV, ZV);
            Val bt_ty = mk_pi_k(c, IM(im).I, CLO_IM_BT1, 0u, im, L0, b1.v[1], b1.v[2], ZV);
            ok = dnf_eq(c, b1.u32b, b2.u32b) && CV(rel_ty, b1.v[1], b2.v[1]) &&
                 CV(bh_ty, b1.v[2], b2.v[2]) && CV(bt_ty, b1.v[3], b2.v[3]) &&
                 CV(wty, b1.v[4], b2.v[4]) && CV(wty, b1.v[5], b2.v[5]) &&
                 CV(app3(c, b1.v[1], idx, b1.v[4], b1.v[5]), b1.clo.v[0], b2.clo.v[0]);
        } else if (tg == V_NEUTRAL) {
            Val d = ZV;
            ok = conv_neutral(c, cl, icl, BX(v1).u32, BX(v2).u32, &d);
        }
    }
    c->ictx_len = saved_ic;
    leave_st(c);
    return ok && ctx_ok(c);
}
#undef CV

/* Type Checking (Module A + Module B) */
static bool is_pseudo_sort(uint8_t tg) { return tg == V_ITYPE || tg == V_FTYPE; }
static bool check_le(EvalCtx *c, uint32_t cl, uint32_t icl, Val t1, Val t2) {
    Val w1 = whnf(c, t1), w2 = whnf(c, t2);
    if (!ctx_ok(c))
        return false;
    if (is_pseudo_sort(w1.tag) || is_pseudo_sort(w2.tag))
        return ctx_err(c, PH_INFER, 611u);
    if (w1.tag == V_SORT && w2.tag == V_SORT)
        return (BX(w1).aux == STAGE_S && BX(w2).aux == STAGE_F) ? ctx_err(c, PH_INFER, 607u)
               : lvl_eq(c, BX(w1).l0, BX(w2).l0)                ? true
                                                                : ctx_err(c, PH_CONV, 701u);
    return conv(c, cl, icl, S0, w1, w2) ? true : ctx_err(c, PH_CONV, 701u);
}
static bool inf_tag(EvalCtx *c, const InferEnv *e, uint32_t r, uint8_t tg, uint32_t err, Val *out) {
    Val t = whnf(c, infer_ref(c, e, r));
    if (!ctx_ok(c))
        return false;
    if (is_pseudo_sort(t.tag))
        return ctx_err(c, PH_INFER, 611u);
    return t.tag != tg ? ctx_err(c, PH_INFER, err) : ((*out = t), true);
}
static bool inf_sort(EvalCtx *c, const InferEnv *e, uint32_t r, int rs, uint8_t *os, Level *ou) {
    Val t = ZV;
    return !inf_tag(c, e, r, V_SORT, 602u, &t) ? false
           : (rs >= 0 && (int)BX(t).aux != rs) ? ctx_err(c, PH_INFER, 607u)
                                               : ((*os = BX(t).aux), (*ou = BX(t).l0), true);
}
static bool inf_ty_tag(EvalCtx *c, const InferEnv *e, uint32_t r, int rs, uint8_t tg, uint32_t err,
                       Val *out) {
    uint8_t s1 = 0u;
    Level u1 = L0;
    if (!inf_sort(c, e, r, rs, &s1, &u1))
        return false;
    Val v = whnf(c, eval_ref(c, e->val, e->ienv, e->lvls, e->fid, r));
    return !ctx_ok(c) ? false : v.tag != tg ? ctx_err(c, PH_INFER, err) : ((*out = v), true);
}
static bool inf_interval(EvalCtx *c, const InferEnv *e, uint32_t r, uint32_t *out_iv) {
    Val t = whnf(c, infer_ref(c, e, r));
    if (!ctx_ok(c))
        return false;
    if (t.tag != V_ITYPE)
        return ctx_err(c, PH_INFER, 612u);
    Val v = eval_ref(c, e->val, e->ienv, e->lvls, e->fid, r);
    return ctx_ok(c) ? ((*out_iv = v.idx), true) : false;
}
static bool inf_face(EvalCtx *c, const InferEnv *e, uint32_t r, uint32_t *out_fv) {
    Val t = whnf(c, infer_ref(c, e, r));
    if (!ctx_ok(c))
        return false;
    if (t.tag != V_FTYPE)
        return ctx_err(c, PH_INFER, 613u);
    Val v = eval_ref(c, e->val, e->ienv, e->lvls, e->fid, r);
    return ctx_ok(c) ? ((*out_fv = v.idx), true) : false;
}
static InferEnv env_act(EvalCtx *c, const InferEnv *e, const ISub *s) {
    InferEnv r = *e;
    if (!isub_is_id(s)) {
        r.ty = act_env(c, e->ty, s);
        r.val = act_env(c, e->val, s);
        r.ienv = act_ienv(c, e->ienv, s);
    }
    return r;
}
static bool chk_motive(EvalCtx *c, const InferEnv *e, uint32_t ref, Val d1, uint8_t d2k,
                       uint32_t u32, Val a, Val b, int req_s, uint32_t berr, uint8_t *os,
                       Level *ow) {
    Val wp = ZV;
    if (!inf_tag(c, e, ref, V_PI, 603u, &wp))
        return false;
    VBox wb = BX(wp);
    if (!conv(c, e->len, e->ilen, S0, wb.v[0], d1))
        return ctx_err(c, PH_CONV, 701u);
    Val x1 = NVAR(d1, e->len), ret = whnf(c, apply_clo(c, wb.clo, x1));
    if (!ctx_ok(c))
        return false;
    if (d2k) {
        if (is_pseudo_sort(ret.tag))
            return ctx_err(c, PH_INFER, 611u);
        if (ret.tag != V_PI)
            return ctx_err(c, PH_INFER, berr == 602u ? 603u : 609u);
        Val dom2 = BX(ret).v[0], exp2 = d2k == 1u ? apply_val(c, a, x1)
                                        : d2k == 2u
                                            ? MKIW(u32, x1)
                                            : mk_bx(c, d2k == 3u ? V_IDF : V_EQS, 0u, a, b, x1);
        Clos c2 = BX(ret).clo;
        if (!conv(c, e->len + 1u, e->ilen, S0, dom2, exp2))
            return ctx_err(c, PH_CONV, 701u);
        ret = whnf(c, apply_clo(c, c2, NVAR(exp2, e->len + 1u)));
        if (!ctx_ok(c))
            return false;
    }
    if (is_pseudo_sort(ret.tag))
        return ctx_err(c, PH_INFER, 611u);
    if (ret.tag != V_SORT)
        return ctx_err(c, PH_INFER, berr);
    if (req_s >= 0 && (int)BX(ret).aux != req_s)
        return ctx_err(c, PH_INFER, 607u);
    return (*os = BX(ret).aux), (*ow = BX(ret).l0), true;
}
static bool chk_rel_sq(EvalCtx *c, const InferEnv *e, uint32_t ref, Val A, Level *ou) {
    Val wp = ZV;
    if (!inf_tag(c, e, ref, V_PI, 603u, &wp))
        return false;
    if (!conv(c, e->len, e->ilen, S0, BX(wp).v[0], A))
        return ctx_err(c, PH_CONV, 701u);
    Val r1 = whnf(c, apply_clo(c, BX(wp).clo, NVAR(A, e->len)));
    if (!ctx_ok(c))
        return false;
    if (is_pseudo_sort(r1.tag))
        return ctx_err(c, PH_INFER, 611u);
    if (r1.tag != V_PI)
        return ctx_err(c, PH_INFER, 603u);
    if (!conv(c, e->len + 1u, e->ilen, S0, BX(r1).v[0], A))
        return ctx_err(c, PH_CONV, 701u);
    Val r2 = whnf(c, apply_clo(c, BX(r1).clo, NVAR(A, e->len + 1u)));
    if (!ctx_ok(c))
        return false;
    if (is_pseudo_sort(r2.tag))
        return ctx_err(c, PH_INFER, 611u);
    if (r2.tag != V_SORT)
        return ctx_err(c, PH_INFER, 602u);
    if (BX(r2).aux != STAGE_F)
        return ctx_err(c, PH_INFER, 607u);
    return (*ou = BX(r2).l0), true;
}
static bool chk_rel_im(EvalCtx *c, const InferEnv *e, uint32_t ref, uint32_t im) {
    Val I = IM(im).I, wp = ZV;
    if (!inf_tag(c, e, ref, V_PI, 603u, &wp))
        return false;
    if (!conv(c, e->len, e->ilen, S0, BX(wp).v[0], I))
        return ctx_err(c, PH_CONV, 701u);
    Val iv = NVAR(I, e->len), mt = MKIM(im, iv);
    Val r1 = whnf(c, apply_clo(c, BX(wp).clo, iv));
    if (!ctx_ok(c))
        return false;
    if (is_pseudo_sort(r1.tag))
        return ctx_err(c, PH_INFER, 611u);
    if (r1.tag != V_PI)
        return ctx_err(c, PH_INFER, 603u);
    if (!conv(c, e->len + 1u, e->ilen, S0, BX(r1).v[0], mt))
        return ctx_err(c, PH_CONV, 701u);
    Val r2 = whnf(c, apply_clo(c, BX(r1).clo, NVAR(mt, e->len + 1u)));
    if (!ctx_ok(c))
        return false;
    if (is_pseudo_sort(r2.tag))
        return ctx_err(c, PH_INFER, 611u);
    if (r2.tag != V_PI)
        return ctx_err(c, PH_INFER, 603u);
    if (!conv(c, e->len + 2u, e->ilen, S0, BX(r2).v[0], mt))
        return ctx_err(c, PH_CONV, 701u);
    Val r3 = whnf(c, apply_clo(c, BX(r2).clo, NVAR(mt, e->len + 2u)));
    if (!ctx_ok(c))
        return false;
    if (is_pseudo_sort(r3.tag))
        return ctx_err(c, PH_INFER, 611u);
    if (r3.tag != V_SORT)
        return ctx_err(c, PH_INFER, 602u);
    if (BX(r3).aux != STAGE_F)
        return ctx_err(c, PH_INFER, 607u);
    return true;
}
static bool chk_under_face(EvalCtx *c, const InferEnv *e, uint32_t phi, uint32_t ref, Val exp_ty,
                           bool bind_dim) {
    if (!ctx_ok(c))
        return false;
    if (bind_dim && e->ilen >= MAX_ICTX_LEN)
        return ctx_err(c, PH_INFER, 612u);
    if (e->under_bot || dnf_is_bot(c, phi)) {
        InferEnv eb = *e;
        eb.under_bot = 1u;
        if (bind_dim) {
            eb.ienv = ienv_push(c, eb.ienv, DNF_ATOM_BASE + eb.ilen);
            eb.ilen++;
        }
        return ctx_ok(c) && check_le(c, eb.len, eb.ilen, infer_ref(c, &eb, ref), exp_ty);
    }
    if (dnf_is_top(c, phi)) {
        InferEnv et = *e;
        if (bind_dim) {
            et.ienv = ienv_push(c, et.ienv, DNF_ATOM_BASE + et.ilen);
            et.ilen++;
        }
        return ctx_ok(c) && check_le(c, et.len, et.ilen, infer_ref(c, &et, ref), exp_ty);
    }
    Dnf df = c->dnfs[phi];
    for (uint32_t m = 0u; m < df.len && ctx_ok(c); m++) {
        ISub sc = isub_from_cube(e->ilen, df.c[m]);
        InferEnv ec = env_act(c, e, &sc);
        Val tc = act_val(c, exp_ty, &sc);
        if (bind_dim) {
            ec.ienv = ienv_push(c, ec.ienv, DNF_ATOM_BASE + ec.ilen);
            ec.ilen++;
        }
        if (!ctx_ok(c) || !check_le(c, ec.len, ec.ilen, infer_ref(c, &ec, ref), tc))
            return false;
    }
    return ctx_ok(c);
}
static bool chk_glue_branch(EvalCtx *c, const InferEnv *ec, Val Ac, Level uA, uint32_t rT,
                            uint32_t re, bool has_t, uint32_t rt) {
    uint8_t sT = 0u;
    Level uT = L0;
    if (!inf_sort(c, ec, rT, STAGE_F, &sT, &uT))
        return false;
    if (!lvl_eq(c, uA, uT))
        return ctx_err(c, PH_INFER, 620u);
    Val Tv = eval_ref(c, ec->val, ec->ienv, ec->lvls, ec->fid, rT);
    if (!ctx_ok(c) || !check_le(c, ec->len, ec->ilen, infer_ref(c, ec, re), mk_equiv(c, Tv, Ac)))
        return false;
    if (has_t && !check_le(c, ec->len, ec->ilen, infer_ref(c, ec, rt), Tv))
        return false;
    return ctx_ok(c);
}
static bool chk_glue_under_face(EvalCtx *c, const InferEnv *e, uint32_t pv, Val Av, Level uA,
                                uint32_t rT, uint32_t re, bool has_t, uint32_t rt) {
    if (e->under_bot || dnf_is_bot(c, pv)) {
        InferEnv eb = *e;
        eb.under_bot = 1u;
        return chk_glue_branch(c, &eb, Av, uA, rT, re, has_t, rt);
    }
    if (dnf_is_top(c, pv))
        return chk_glue_branch(c, e, Av, uA, rT, re, has_t, rt);
    Dnf df = c->dnfs[pv];
    for (uint32_t m = 0u; m < df.len && ctx_ok(c); m++) {
        ISub sc = isub_from_cube(e->ilen, df.c[m]);
        InferEnv ec = env_act(c, e, &sc);
        if (!chk_glue_branch(c, &ec, act_val(c, Av, &sc), uA, rT, re, has_t, rt))
            return false;
    }
    return ctx_ok(c);
}

static Val infer_node(EvalCtx *c, const InferEnv *ein, uint32_t ni);
static Val infer_ref(EvalCtx *c, const InferEnv *e, uint32_t raw) {
    uint32_t tg = raw & 3u, val = raw >> 2;
    if (!tg)
        return infer_node(c, e, val);
    if (!enter_step(c))
        return ZV;
    Val res = ZV;
    if (tg == 1u)
        res = eval_node(c, 0u, 0u, (LevelList){0u, 0u, 0u}, val, c->slab->imports[val].type_root);
    else if (val >= 256u) {
        if (val - 256u >= e->len)
            ctx_err(c, PH_INFER, 610u);
        else
            res = env_get(c, e->ty, val - 256u);
    } else
        res = prim_ty(c, op_prim_val(inline_prim_op(val)));
    leave_st(c);
    return res;
}
static Val infer_node(EvalCtx *c, const InferEnv *ein, uint32_t ni) {
    if (!enter_step(c))
        return ZV;
    uint32_t saved = c->cur_node, saved_ic = c->ictx_len;
    c->ictx_len = ein->ilen;
    if (ein->fid == c->active_frame_id)
        c->cur_node = ni;
    const DagFrame *fr = get_fr(c, ein->fid);
    bool closed = !c->slab->mfv[fr->mfv_off + ni] && !c->slab->mfiv[fr->mfv_off + ni] &&
                  !ein->ilen && !ein->under_bot;
    if (closed && ein->fid == c->active_frame_id && c->closed_ty[ni].cached)
        return (c->cur_node = saved), (c->ictx_len = saved_ic), leave_st(c), c->closed_ty[ni].val;
    InferEnv ev = *ein;
    if (closed)
        ev.ty = ev.val = ev.len = ev.ienv = ev.ilen = 0u;
    const InferEnv *e = &ev;
    DagNode nd = c->slab->nodes[fr->nodes_off + ni];
    const uint32_t *ch = nd.child_cnt ? (c->slab->children + nd.child_off) : NULL;
    Val res = ZV, tmp = ZV;
    uint8_t op = nd.op, s1 = 0u, s2 = 0u, pv = op_prim_val(op);
    Level u1 = L0, u2 = L0;
#define EV(k) eval_ref(c, e->val, e->ienv, e->lvls, e->fid, ch[k])
#define CHK(k, t) check_le(c, e->len, e->ilen, infer_ref(c, e, ch[k]), (t))
#define MOT(k, d1, d2, u, a, b, rs, be, os, ow)                                                    \
    chk_motive(c, e, ch[k], (d1), (d2), (u), (a), (b), (rs), (be), (os), (ow))
    if (pv)
        res = prim_ty(c, pv);
    else if (op == OP_W64_LIT || op == OP_WORD_SLICE_LIT)
        res = VI(op == OP_W64_LIT ? V_WORD64 : V_WORD_SLICE);
    else if (op == OP_SUCC || (op >= OP_MK_VM_STATE && op <= OP_W64_BIT) ||
             (op >= OP_SLICE_LEN && op <= OP_SILVM_EXEC)) {
        bool ok = true;
        for (uint16_t k = 0u; ok && k < nd.child_cnt; k++)
            ok = CHK(k, VI(fixed_arg_tg(op, k)));
        if (ok)
            res = VI(fixed_res_tg(op));
    } else if (op >= OP_AX_BIN_F && op <= OP_AX_CLMUL_HI) {
        Val av[5] = {ZV, ZV, ZV, ZV, ZV};
        bool ok = true;
        for (uint16_t k = 0u; ok && k < nd.child_cnt; k++) {
            ok = (!k && (op == OP_AX_BIN_F || op == OP_AX_BIN_S))
                     ? MOT(0, VI(V_WORD64), 0u, 0u, ZV, ZV, op == OP_AX_BIN_F ? STAGE_F : STAGE_S,
                           609u, &s1, &u1)
                     : CHK(k, ax_prem_ty(c, op, k, av));
            if (ok)
                av[k] = EV(k);
        }
        if (ok && ctx_ok(c))
            res = ax_res_ty(c, op, av);
    } else if (op == OP_VAR)
        res = nd.aux_a >= e->len ? (ctx_err(c, PH_INFER, 610u), ZV) : env_get(c, e->ty, nd.aux_a);
    else if (op == OP_CONST) {
        LevelList il;
        if (inst_const_lvls(c, nd, e->lvls, &il))
            res = eval_node(c, 0u, 0u, il, nd.aux_a, c->slab->imports[nd.aux_a].type_root);
    } else if (op == OP_SORT)
        res = SORT(nd.aux, lvl_add(c, lvl_sw(c, nd.child_off, e->lvls), 1u));
    else if (op == OP_PI || op == OP_SIGMA || op == OP_LAM) {
        if (inf_sort(c, e, ch[0], -1, &s1, &u1)) {
            Val dv = EV(0), xv = NVAR(dv, e->len);
            InferEnv eb = {list_push(c, true, e->ty, dv),
                           list_push(c, true, e->val, xv),
                           e->len + 1u,
                           e->ienv,
                           e->ilen,
                           e->fid,
                           e->under_bot,
                           e->lvls};
            if (op == OP_LAM) {
                Val bt = whnf(c, infer_ref(c, &eb, ch[1]));
                if (ctx_ok(c) && is_pseudo_sort(bt.tag))
                    ctx_err(c, PH_INFER, 611u);
                else if (ctx_ok(c))
                    res = mk_cl_ast(c, V_PI, dv, CLO_LAM_COD, e->fid, ch[1], e->ty, e->val, e->ienv,
                                    e->ilen, e->under_bot, e->lvls, dv);
            } else if (inf_sort(c, &eb, ch[1], -1, &s2, &u2))
                res = SORT((uint8_t)(s1 | s2), lvl_max(c, u1, u2));
        }
    } else if (op == OP_APP) {
        if (inf_tag(c, e, ch[0], V_PI, 603u, &tmp)) {
            VBox tb = BX(tmp);
            if (CHK(1, tb.v[0]))
                res = apply_clo(c, tb.clo, EV(1));
        }
    } else if (op == OP_PAIR) {
        if (inf_ty_tag(c, e, ch[0], -1, V_SIGMA, 604u, &tmp)) {
            VBox tb = BX(tmp);
            if (CHK(1, tb.v[0]) && CHK(2, apply_clo(c, tb.clo, EV(1))))
                res = tmp;
        }
    } else if (op == OP_FST || op == OP_SND) {
        if (inf_tag(c, e, ch[0], V_SIGMA, 604u, &tmp)) {
            VBox tb = BX(tmp);
            res = op == OP_FST ? tb.v[0] : apply_clo(c, tb.clo, do_e1(c, OP_FST, 0, EV(0)));
        }
    } else if (op == OP_LIFT || op == OP_LIFT_INTRO) {
        if (inf_sort(c, e, ch[0], -1, &s1, &u1)) {
            Level lu = lvl_sw(c, nd.aux_a, e->lvls), lv = lvl_sw(c, nd.aux_b, e->lvls);
            if (ctx_ok(c) && !lvl_eq(c, u1, lu))
                ctx_err(c, PH_INFER, 608u);
            else if (ctx_ok(c) && op == OP_LIFT)
                res = SORT(s1, lvl_max(c, u1, lv));
            else if (ctx_ok(c)) {
                Val Av = EV(0);
                if (CHK(1, Av))
                    res = box_v(c, V_LIFT, (VBox){.l0 = u1, .l1 = lv, .v = {Av}});
            }
        }
    } else if (op == OP_LIFT_LOWER) {
        if (inf_tag(c, e, ch[0], V_LIFT, 605u, &tmp))
            res = BX(tmp).v[0];
    } else if (op == OP_EMPTY_REC || op == OP_BOOL_REC || op == OP_NAT_REC ||
               op == OP_W64_BIN_REC) {
        uint8_t ht = op == OP_EMPTY_REC  ? V_EMPTY
                     : op == OP_BOOL_REC ? V_BOOL
                     : op == OP_NAT_REC  ? V_NAT
                                         : V_WORD64;
        Val T = VI(ht), b0 = ZV, s_ty = ZV;
        if (MOT(0, T, 0u, 0u, ZV, ZV, -1, 609u, &s1, &u1)) {
            Val P = EV(0);
            if (op != OP_EMPTY_REC)
                rec_sig(c, ht, P, &b0, &s_ty);
            if (op == OP_EMPTY_REC ? CHK(1, T)
                                   : (CHK(1, apply_val(c, P, b0)) && CHK(2, s_ty) && CHK(3, T)))
                res = apply_val(c, P, EV(op == OP_EMPTY_REC ? 1 : 3));
        }
    } else if (op == OP_IW) {
        int rs = nd.aux == STAGE_F ? (int)STAGE_F : -1;
        if (inf_sort(c, e, ch[0], rs, &s1, &u1)) {
            Val Iv = EV(0);
            if (MOT(1, Iv, 0u, 0u, ZV, ZV, rs, 602u, &s1, &u1)) {
                Val Av = EV(1);
                uint32_t iw = push_iw(c, (IWParams){.stage = nd.aux, .I = Iv, .A = Av});
                bool ok = ctx_ok(c);
                for (uint8_t k = 0u; ok && k < 3u; k++) {
                    Val ft = IWPI(iw, CLO_IW_FAM1, k, L0, ZV);
                    ok = CHK(2u + k, ft);
                }
                if (ok && MOT(5, Iv, 1u, 0u, Av, ZV, rs, 602u, &s2, &u2)) {
                    Val Bv = EV(5);
                    IW(iw).B = Bv;
                    Val rty = IWPI(iw, CLO_IW_FAM1, 4u, L0, ZV);
                    if (CHK(6, rty) && CHK(7, Iv) && save_iw_lvl(c, nd.iw_meta, u1) &&
                        save_iw_lvl(c, nd.iw_meta + 1u, u2))
                        res = SORT(nd.aux, lvl_max(c, u1, u2));
                }
            }
        }
    } else if (op == OP_SUP) {
        if (inf_ty_tag(c, e, ch[0], -1, V_IW, 606u, &tmp)) {
            uint32_t iw = BX(tmp).u32;
            Val iv = BX(tmp).v[0], a_ty = apply_val(c, IW(iw).A, iv);
            if (CHK(1, a_ty)) {
                Val av = EV(1);
                if (CHK(2, iw_chfin(c, iw, iv, av)) && CHK(3, iw_chinf(c, iw, iv, av)))
                    res = tmp;
            }
        }
    } else if (op == OP_IW_REC) {
        if (inf_tag(c, e, ch[2], V_IW, 606u, &tmp)) {
            uint32_t iw = BX(tmp).u32;
            Val iv = BX(tmp).v[0];
            IWParams ip = IW(iw);
            if (MOT(0, ip.I, 2u, iw, ZV, ZV, (int)ip.stage, 609u, &s1, &u1) &&
                save_iw_lvl(c, nd.iw_meta, u1)) {
                Val P = EV(0), sty = IWPI(iw, CLO_IW_STEP, 0u, u1, P);
                if (CHK(1, sty))
                    res = app2(c, P, iv, EV(2));
            }
        }
    } else if (op == OP_IDF || op == OP_EQS || op == OP_REFL_F || op == OP_REFL_S) {
        bool isf = (op == OP_IDF || op == OP_REFL_F), isr = (op == OP_REFL_F || op == OP_REFL_S);
        if (inf_sort(c, e, ch[0], isf ? (int)STAGE_F : -1, &s1, &u1)) {
            Val Av = EV(0);
            if (CHK(1, Av) && (isr || CHK(2, Av))) {
                Val av = isr ? EV(1) : ZV;
                res = isr ? mk_bx(c, isf ? V_IDF : V_EQS, 0u, Av, av, av)
                          : SORT(isf ? STAGE_F : STAGE_S, u1);
            }
        }
    } else if (op == OP_J_F || op == OP_J_S || op == OP_K_S) {
        bool isf = op == OP_J_F, isk = op == OP_K_S;
        if (inf_sort(c, e, ch[0], isf ? (int)STAGE_F : -1, &s1, &u1)) {
            Val Av = EV(0);
            if (CHK(1, Av)) {
                Val av = EV(1), eq = mk_bx(c, V_EQS, 0u, Av, av, av),
                    rf = mk_bx(c, isf ? V_REFL_F : V_REFL_S, 0u, Av, av, ZV);
                if (MOT(2, isk ? eq : Av, isk ? 0u : (isf ? 3u : 4u), 0u, Av, av,
                        isf ? STAGE_F : STAGE_S, 609u, &s2, &u2)) {
                    Val P = EV(2);
                    if (isk) {
                        if (CHK(3, apply_val(c, P, rf)) && CHK(4, eq))
                            res = apply_val(c, P, EV(4));
                    } else if (CHK(3, app2(c, P, av, rf)) && CHK(4, Av)) {
                        Val yv = EV(4);
                        if (CHK(5, mk_bx(c, isf ? V_IDF : V_EQS, 0u, Av, av, yv)))
                            res = app2(c, P, yv, EV(5));
                    }
                }
            }
        }
    }
    /* Module B Type Inference Rules (0x80..0xAD) */
    else if (op == OP_I0 || op == OP_I1)
        res = VI(V_ITYPE);
    else if (op == OP_IVAR) {
        uint32_t ielen = e->ienv ? c->ienvs[e->ienv].len : 0u;
        res = nd.aux_a >= ielen ? (ctx_err(c, PH_INFER, 612u), ZV) : VI(V_ITYPE);
    } else if (op == OP_IMIN || op == OP_IMAX || op == OP_IREV) {
        uint32_t d0 = 0u, d1 = 0u;
        if (inf_interval(c, e, ch[0], &d0) && (op == OP_IREV || inf_interval(c, e, ch[1], &d1)))
            res = VI(V_ITYPE);
    } else if (op == OP_F0 || op == OP_F1)
        res = VI(V_FTYPE);
    else if (op == OP_FEQ0 || op == OP_FEQ1) {
        uint32_t d0 = 0u;
        if (inf_interval(c, e, ch[0], &d0))
            res = VI(V_FTYPE);
    } else if (op == OP_FAND || op == OP_FOR) {
        uint32_t f0 = 0u, f1 = 0u;
        if (inf_face(c, e, ch[0], &f0) && inf_face(c, e, ch[1], &f1))
            res = VI(V_FTYPE);
    } else if (op == OP_SYS) {
        if (inf_sort(c, e, ch[0], STAGE_F, &s1, &u1)) {
            Val Av = EV(0);
            uint32_t pvs[MAX_SYS_BRANCHES] = {0}, cov = DNF_ZERO;
            bool ok = ctx_ok(c);
            for (uint8_t k = 0u; ok && k < nd.aux; k++) {
                ok = inf_face(c, e, ch[1u + 2u * k], &pvs[k]);
                if (ok)
                    cov = face_or(c, cov, pvs[k]);
            }
            if (ok && !e->under_bot && !dnf_is_top(c, cov))
                ok = ctx_err(c, PH_INFER, 614u);
            for (uint8_t k = 0u; ok && k < nd.aux; k++)
                ok = chk_under_face(c, e, pvs[k], ch[2u + 2u * k], Av, false);
            if (ok && !e->under_bot) {
                for (uint8_t j = 0u; ok && j < nd.aux; j++) {
                    for (uint8_t k = j + 1u; ok && k < nd.aux; k++) {
                        uint32_t ov = face_and(c, pvs[j], pvs[k]);
                        if (dnf_is_bot(c, ov))
                            continue;
                        Dnf dov = c->dnfs[ov];
                        for (uint32_t m = 0u; ok && m < dov.len && ctx_ok(c); m++) {
                            ISub sc = isub_from_cube(e->ilen, dov.c[m]);
                            InferEnv ec = env_act(c, e, &sc);
                            Val vj = eval_ref(c, ec.val, ec.ienv, ec.lvls, ec.fid, ch[2u + 2u * j]);
                            Val vk = eval_ref(c, ec.val, ec.ienv, ec.lvls, ec.fid, ch[2u + 2u * k]);
                            if (!conv(c, ec.len, ec.ilen, act_val(c, Av, &sc), vj, vk))
                                ok = ctx_err(c, PH_CONV, 702u);
                        }
                    }
                }
            }
            if (ok && ctx_ok(c))
                res = Av;
        }
    } else if (op == OP_PATH || op == OP_PLAM) {
        if (e->ilen >= MAX_ICTX_LEN)
            ctx_err(c, PH_INFER, 612u);
        else {
            InferEnv ei = *e;
            ei.ienv = ienv_push(c, e->ienv, DNF_ATOM_BASE + e->ilen);
            ei.ilen = e->ilen + 1u;
            if (ctx_ok(c) && inf_sort(c, &ei, ch[0], STAGE_F, &s1, &u1)) {
                uint32_t a_clo = mk_iclo_ast(c, ICLO_AST, e->fid, ch[0], e->val, e->ienv, e->lvls);
                if (op == OP_PATH) {
                    if (ctx_ok(c) && CHK(1, apply_iclo(c, a_clo, DNF_ZERO)) &&
                        CHK(2, apply_iclo(c, a_clo, DNF_ONE)))
                        res = SORT(STAGE_F, u1);
                } else {
                    Val A_i = eval_ref(c, ei.val, ei.ienv, ei.lvls, ei.fid, ch[0]);
                    if (ctx_ok(c) && check_le(c, ei.len, ei.ilen, infer_ref(c, &ei, ch[1]), A_i)) {
                        uint32_t b_clo =
                            mk_iclo_ast(c, ICLO_AST, e->fid, ch[1], e->val, e->ienv, e->lvls);
                        res = mk_path(c, a_clo, apply_iclo(c, b_clo, DNF_ZERO),
                                      apply_iclo(c, b_clo, DNF_ONE));
                    }
                }
            }
        }
    } else if (op == OP_PAPP) {
        uint32_t rv = 0u;
        if (inf_tag(c, e, ch[0], V_PATH, 615u, &tmp) && inf_interval(c, e, ch[1], &rv))
            res = apply_iclo(c, BX(tmp).u32, rv);
    } else if (op == OP_TRANSP) {
        uint32_t fp = 0u;
        if (e->ilen >= MAX_ICTX_LEN)
            ctx_err(c, PH_INFER, 612u);
        else {
            InferEnv ei = *e;
            ei.ienv = ienv_push(c, e->ienv, DNF_ATOM_BASE + e->ilen);
            ei.ilen = e->ilen + 1u;
            if (ctx_ok(c) && inf_sort(c, &ei, ch[0], STAGE_F, &s1, &u1) &&
                inf_face(c, e, ch[1], &fp)) {
                uint32_t a_clo = mk_iclo_ast(c, ICLO_AST, e->fid, ch[0], e->val, e->ienv, e->lvls);
                bool ok = ctx_ok(c);
                if (ok && !e->under_bot && !dnf_is_bot(c, fp)) {
                    Dnf df = c->dnfs[fp];
                    uint32_t ia = DNF_ATOM_BASE + e->ilen;
                    for (uint32_t m = 0u; ok && m < df.len && ctx_ok(c); m++) {
                        ISub sc = isub_from_cube(e->ilen, df.c[m]);
                        uint32_t ac = act_iclo(c, a_clo, &sc);
                        c->ictx_len = e->ilen + 1u;
                        Val ai = apply_iclo(c, ac, ia), a0 = apply_iclo(c, ac, DNF_ZERO);
                        bool eq = conv(c, e->len, e->ilen + 1u, SORT(STAGE_F, u1), ai, a0);
                        c->ictx_len = e->ilen;
                        if (!eq)
                            ok = ctx_err(c, PH_CONV, 703u);
                    }
                }
                if (ok && CHK(2, apply_iclo(c, a_clo, DNF_ZERO)))
                    res = apply_iclo(c, a_clo, DNF_ONE);
            }
        }
    } else if (op == OP_HCOMP) {
        uint32_t fp = 0u;
        if (inf_sort(c, e, ch[0], STAGE_F, &s1, &u1) && inf_face(c, e, ch[1], &fp)) {
            Val Av = EV(0);
            if (chk_under_face(c, e, fp, ch[2], Av, true) && CHK(3, Av)) {
                Val u0v = EV(3);
                uint32_t u_clo = mk_iclo_ast(c, ICLO_AST, e->fid, ch[2], e->val, e->ienv, e->lvls);
                bool ok = ctx_ok(c);
                if (ok && !e->under_bot && !dnf_is_bot(c, fp)) {
                    Dnf df = c->dnfs[fp];
                    for (uint32_t m = 0u; ok && m < df.len && ctx_ok(c); m++) {
                        ISub sc = isub_from_cube(e->ilen, df.c[m]);
                        Val u0c = act_val(c, u0v, &sc), Ac = act_val(c, Av, &sc);
                        Val uc0 = apply_iclo(c, act_iclo(c, u_clo, &sc), DNF_ZERO);
                        if (!conv(c, e->len, e->ilen, Ac, uc0, u0c))
                            ok = ctx_err(c, PH_CONV, 703u);
                    }
                }
                if (ok && ctx_ok(c))
                    res = Av;
            }
        }
    } else if (op == OP_GLUE || op == OP_GLUE_INTRO) {
        uint32_t fp = 0u;
        bool is_i = (op == OP_GLUE_INTRO);
        if (inf_sort(c, e, ch[0], STAGE_F, &s1, &u1) && inf_face(c, e, ch[1], &fp)) {
            Val Av = EV(0);
            if (chk_glue_under_face(c, e, fp, Av, u1, ch[2], ch[3], is_i, is_i ? ch[4] : 0u)) {
                if (!is_i)
                    res = SORT(STAGE_F, u1);
                else if (CHK(5, Av)) {
                    Val av = EV(5);
                    bool ok = ctx_ok(c);
                    if (ok && !e->under_bot && !dnf_is_bot(c, fp)) {
                        Dnf df = c->dnfs[fp];
                        for (uint32_t m = 0u; ok && m < df.len && ctx_ok(c); m++) {
                            ISub sc = isub_from_cube(e->ilen, df.c[m]);
                            InferEnv ec = env_act(c, e, &sc);
                            Val ec_v = eval_ref(c, ec.val, ec.ienv, ec.lvls, ec.fid, ch[3]);
                            Val tc_v = eval_ref(c, ec.val, ec.ienv, ec.lvls, ec.fid, ch[4]);
                            Val img = apply_val(c, do_e1(c, OP_FST, 0, ec_v), tc_v);
                            if (!conv(c, ec.len, ec.ilen, act_val(c, Av, &sc), img,
                                      act_val(c, av, &sc)))
                                ok = ctx_err(c, PH_CONV, 703u);
                        }
                    }
                    if (ok && ctx_ok(c)) {
                        uint32_t tt =
                            mk_iclo_ast(c, ICLO_THUNK_AST, e->fid, ch[2], e->val, e->ienv, e->lvls);
                        uint32_t et =
                            mk_iclo_ast(c, ICLO_THUNK_AST, e->fid, ch[3], e->val, e->ienv, e->lvls);
                        res = do_glue_ty(c, Av, fp, tt, et);
                    }
                }
            }
        }
    } else if (op == OP_UNGLUE) {
        if (inf_tag(c, e, ch[0], V_GLUE, 615u, &tmp))
            res = BX(tmp).v[0];
    } else if (op == OP_IDF_BOX) {
        uint32_t fp = 0u;
        if (inf_sort(c, e, ch[0], STAGE_F, &s1, &u1)) {
            Val Av = EV(0);
            if (CHK(1, Av) && CHK(2, Av) && inf_face(c, e, ch[3], &fp)) {
                Val av = EV(1), bv = EV(2);
                if (CHK(4, mk_path_const(c, Av, av, bv))) {
                    Val pv_val = EV(4);
                    bool ok = ctx_ok(c);
                    if (ok && !e->under_bot && !dnf_is_bot(c, fp)) {
                        if (e->ilen >= MAX_ICTX_LEN)
                            ok = ctx_err(c, PH_INFER, 612u);
                        else {
                            Dnf df = c->dnfs[fp];
                            uint32_t ia = DNF_ATOM_BASE + e->ilen;
                            for (uint32_t m = 0u; ok && m < df.len && ctx_ok(c); m++) {
                                ISub sc = isub_from_cube(e->ilen, df.c[m]);
                                Val ac = act_val(c, Av, &sc), pvc = act_val(c, pv_val, &sc);
                                Val avc = act_val(c, av, &sc);
                                c->ictx_len = e->ilen + 1u;
                                Val pi = do_papp(c, pvc, ia);
                                bool eq = conv(c, e->len, e->ilen + 1u, ac, pi, avc);
                                c->ictx_len = e->ilen;
                                if (!eq)
                                    ok = ctx_err(c, PH_CONV, 703u);
                            }
                        }
                    }
                    if (ok && ctx_ok(c))
                        res = mk_bx(c, V_IDF, 0u, Av, av, bv);
                }
            }
        }
    } else if (op == OP_IDF_UNBOX) {
        if (inf_tag(c, e, ch[0], V_IDF, 615u, &tmp))
            res = mk_path_const(c, BX(tmp).v[0], BX(tmp).v[1], BX(tmp).v[2]);
    } else if (op == OP_PUSHOUT) {
        Level u3 = L0;
        uint8_t s3 = 0u;
        if (inf_sort(c, e, ch[0], STAGE_F, &s1, &u1) && inf_sort(c, e, ch[1], STAGE_F, &s2, &u2) &&
            inf_sort(c, e, ch[2], STAGE_F, &s3, &u3)) {
            Val Av = EV(0), Bv = EV(1), Cv = EV(2);
            if (CHK(3, mk_arr(c, Cv, Av)) && CHK(4, mk_arr(c, Cv, Bv)))
                res = SORT(STAGE_F, lvl_max(c, lvl_max(c, u1, u2), u3));
        }
    } else if (op == OP_PO_INL || op == OP_PO_INR) {
        if (inf_ty_tag(c, e, ch[0], STAGE_F, V_PUSHOUT, 616u, &tmp)) {
            POParams pp = PO(BX(tmp).u32);
            if (CHK(1, op == OP_PO_INL ? pp.A : pp.B))
                res = tmp;
        }
    } else if (op == OP_PO_PUSH) {
        uint32_t rv = 0u;
        if (inf_ty_tag(c, e, ch[0], STAGE_F, V_PUSHOUT, 616u, &tmp) && CHK(1, PO(BX(tmp).u32).C) &&
            inf_interval(c, e, ch[2], &rv))
            res = tmp;
    } else if (op == OP_PO_REC) {
        if (inf_tag(c, e, ch[4], V_PUSHOUT, 616u, &tmp) &&
            MOT(0, tmp, 0u, 0u, ZV, ZV, STAGE_F, 609u, &s1, &u1)) {
            Val Pv = EV(0);
            uint32_t po = BX(tmp).u32;
            POParams pp = PO(po);
            if (CHK(1, mk_pi_k(c, pp.A, CLO_PO_SIDE, 0u, po, L0, tmp, Pv, ZV)) &&
                CHK(2, mk_pi_k(c, pp.B, CLO_PO_SIDE, 1u, po, L0, tmp, Pv, ZV))) {
                Val flv = EV(1), frv = EV(2);
                if (CHK(3, mk_pi_k5(c, pp.C, CLO_PO_FP, 0u, po, tmp, Pv, flv, frv, ZV)))
                    res = apply_val(c, Pv, EV(4));
            }
        }
    } else if (op == OP_SETQUOT) {
        if (inf_sort(c, e, ch[0], STAGE_F, &s1, &u1)) {
            Val Av = EV(0);
            if (chk_rel_sq(c, e, ch[1], Av, &u2))
                res = SORT(STAGE_F, lvl_max(c, u1, u2));
        }
    } else if (op == OP_QMK) {
        if (inf_ty_tag(c, e, ch[0], STAGE_F, V_SETQUOT, 617u, &tmp) && CHK(1, BX(tmp).v[0]))
            res = tmp;
    } else if (op == OP_QEQ) {
        uint32_t rv = 0u;
        if (inf_ty_tag(c, e, ch[0], STAGE_F, V_SETQUOT, 617u, &tmp) && CHK(1, BX(tmp).v[0]) &&
            CHK(2, BX(tmp).v[0])) {
            Val av = EV(1), bv = EV(2);
            if (CHK(3, app2(c, BX(tmp).v[1], av, bv)) && inf_interval(c, e, ch[4], &rv))
                res = tmp;
        }
    } else if (op == OP_QTRUNC) {
        uint32_t rv = 0u, sv = 0u;
        if (inf_ty_tag(c, e, ch[0], STAGE_F, V_SETQUOT, 617u, &tmp) && CHK(1, tmp) && CHK(2, tmp)) {
            Val pty = mk_path_const(c, tmp, EV(1), EV(2));
            if (CHK(3, pty) && CHK(4, pty) && inf_interval(c, e, ch[5], &rv) &&
                inf_interval(c, e, ch[6], &sv))
                res = tmp;
        }
    } else if (op == OP_SETQUOT_REC) {
        if (inf_tag(c, e, ch[4], V_SETQUOT, 617u, &tmp) &&
            MOT(0, tmp, 0u, 0u, ZV, ZV, STAGE_F, 609u, &s1, &u1)) {
            Val Pv = EV(0), A = BX(tmp).v[0], R = BX(tmp).v[1];
            if (CHK(1, mk_pi_k(c, tmp, CLO_SQ_ISSET, 0u, 0u, L0, Pv, ZV, ZV)) &&
                CHK(2, mk_pi_k(c, A, CLO_SQ_F, 0u, 0u, L0, tmp, Pv, ZV))) {
                Val fv = EV(2);
                if (CHK(3, mk_pi_k5(c, A, CLO_SQ_FEQ1, 0u, 0u, tmp, Pv, fv, A, R)))
                    res = apply_val(c, Pv, EV(4));
            }
        }
    } else if (op == OP_PROPTRUNC) {
        if (inf_sort(c, e, ch[0], STAGE_F, &s1, &u1))
            res = SORT(STAGE_F, u1);
    } else if (op == OP_TMK) {
        if (inf_ty_tag(c, e, ch[0], STAGE_F, V_PROPTRUNC, 618u, &tmp) && CHK(1, BX(tmp).v[0]))
            res = tmp;
    } else if (op == OP_TSQUASH) {
        uint32_t rv = 0u;
        if (inf_ty_tag(c, e, ch[0], STAGE_F, V_PROPTRUNC, 618u, &tmp) && CHK(1, tmp) &&
            CHK(2, tmp) && inf_interval(c, e, ch[3], &rv))
            res = tmp;
    } else if (op == OP_PROPTRUNC_REC) {
        if (inf_tag(c, e, ch[3], V_PROPTRUNC, 618u, &tmp) &&
            MOT(0, tmp, 0u, 0u, ZV, ZV, STAGE_F, 609u, &s1, &u1)) {
            Val Pv = EV(0), A = BX(tmp).v[0];
            if (CHK(1, mk_pi_k(c, tmp, CLO_PT_ISPROP, 0u, 0u, L0, Pv, ZV, ZV)) &&
                CHK(2, mk_pi_k(c, A, CLO_PT_F, 0u, 0u, L0, tmp, Pv, ZV)))
                res = apply_val(c, Pv, EV(3));
        }
    } else if (op == OP_IM) {
        Level uI = L0;
        if (inf_sort(c, e, ch[0], STAGE_F, &s1, &uI)) {
            Val Iv = EV(0);
            if (MOT(1, Iv, 0u, 0u, ZV, ZV, STAGE_F, 602u, &s1, &u1)) {
                Val Av = EV(1);
                if (MOT(2, Iv, 1u, 0u, Av, ZV, STAGE_F, 602u, &s2, &u2)) {
                    Val Bv = EV(2);
                    uint32_t im = push_im(c, (IMParams){Iv, Av, Bv, ZV, u1, u2});
                    if (ctx_ok(c) && CHK(3, mk_pi_k(c, Iv, CLO_IM_R_TY, 0u, im, L0, ZV, ZV, ZV)) &&
                        CHK(4, Iv))
                        res = SORT(STAGE_F, lvl_max(c, u1, u2));
                }
            }
        }
    } else if (op == OP_IM_HEAD || op == OP_IM_TAIL) {
        if (inf_tag(c, e, ch[0], V_IM, 619u, &tmp)) {
            uint32_t im = BX(tmp).u32;
            Val idx = BX(tmp).v[0];
            if (op == OP_IM_HEAD)
                res = apply_val(c, IM(im).A, idx);
            else {
                Val hv = do_im_head(c, EV(0));
                res =
                    mk_pi_k(c, app2(c, IM(im).B, idx, hv), CLO_IM_TAIL_TY, 0u, im, L0, idx, hv, ZV);
            }
        }
    } else if (op == OP_IM_COREC) {
        if (inf_ty_tag(c, e, ch[0], STAGE_F, V_IM, 619u, &tmp)) {
            uint32_t im = BX(tmp).u32;
            Val idx = BX(tmp).v[0];
            if (MOT(1, IM(im).I, 0u, 0u, ZV, ZV, STAGE_F, 602u, &s1, &u1)) {
                Val Sv = EV(1);
                if (CHK(2, mk_pi_k(c, IM(im).I, CLO_IM_HSTEP, 0u, im, L0, Sv, ZV, ZV))) {
                    Val hsv = EV(2);
                    if (CHK(3, mk_pi_k(c, IM(im).I, CLO_IM_TSTEP1, 0u, im, L0, Sv, hsv, ZV)) &&
                        CHK(4, apply_val(c, Sv, idx)))
                        res = tmp;
                }
            }
        }
    } else if (op == OP_IM_BISIM) {
        if (inf_ty_tag(c, e, ch[0], STAGE_F, V_IM, 619u, &tmp)) {
            uint32_t im = BX(tmp).u32;
            Val idx = BX(tmp).v[0];
            if (chk_rel_im(c, e, ch[1], im)) {
                Val Relv = EV(1);
                if (CHK(2, mk_pi_k(c, IM(im).I, CLO_IM_BH1, 0u, im, L0, Relv, ZV, ZV))) {
                    Val bhv = EV(2);
                    if (CHK(3, mk_pi_k(c, IM(im).I, CLO_IM_BT1, 0u, im, L0, Relv, bhv, ZV)) &&
                        CHK(4, tmp) && CHK(5, tmp)) {
                        Val xv = EV(4), yv = EV(5);
                        if (CHK(6, app3(c, Relv, idx, xv, yv)))
                            res = mk_path_const(c, tmp, xv, yv);
                    }
                }
            }
        }
    }
#undef EV
#undef CHK
#undef MOT
    if (closed && ctx_ok(c) && ein->fid == c->active_frame_id)
        c->closed_ty[ni] = (CacheEntry){1u, 0u, res};
    c->cur_node = saved;
    c->ictx_len = saved_ic;
    leave_st(c);
    return res;
}
#undef BX
#undef IW
#undef IM
#undef PO
#undef ZV
#undef VI
#undef W64
#undef L0
#undef V_IV
#undef V_FC
#undef BI
#undef MK_N3
#undef SORT
#undef S0
#undef F0_S
#undef REN
#undef MKIW
#undef MKIM
#undef NVAR
#undef IWPI
/* === PURE_MATH_CORE_END === */

/* Driver: EvalCtx, R-VM-SUMMARY, Zone-A TLV/Import/Item pipeline, Windows I/O, CCX, CLI */
static void eval_ctx_free(EvalCtx *c) {
    free(c->boxes);
    free(c->neuts);
    free(c->iws);
    free(c->ims);
    free(c->pos);
    free(c->vms);
    free(c->envs);
    free(c->spines);
    free(c->ienvs);
    free(c->dnfs);
    free(c->iclos);
    free(c->syss);
    free(c->elvl);
    free(c->eterm);
    free(c->dyn_words);
    free(c->closed_ty);
    free(c->closed_vm);
}
static bool eval_ctx_reset(EvalCtx *c, uint32_t fid, uint32_t oi, bool is_imp) {
    c->owner_idx = oi;
    c->cur_node = c->ictx_len = c->nbe_steps = c->arena_slots = c->stack_depth =
        c->live_slice_words = 0u;
    c->boxes_len = c->neuts_len = c->iws_len = c->ims_len = c->pos_len = c->vms_len = c->iclos_len =
        c->syss_len = c->elvl_len = c->eterm_len = c->dyn_words_len = 0u;
    c->is_import_check = is_imp;
    c->active_frame_id = fid;
    uint32_t nc = get_fr(c, fid)->node_count;
    if (!vec_grow((void **)&c->envs, &c->envs_cap, 1u, sizeof(EnvNode)) ||
        !vec_grow((void **)&c->spines, &c->spines_cap, 1u, sizeof(EnvNode)) ||
        !vec_grow((void **)&c->ienvs, &c->ienvs_cap, 1u, sizeof(IEnvNode)) ||
        !vec_grow((void **)&c->dnfs, &c->dnfs_cap, DNF_PREALLOC, sizeof(Dnf)) ||
        !vec_grow((void **)&c->closed_ty, &c->closed_ty_cap, nc, sizeof(CacheEntry)) ||
        (!is_imp && !vec_grow((void **)&c->closed_vm, &c->closed_vm_cap, nc, sizeof(CacheEntry))))
        return set_err(&c->slab->err, PH_IO, 105u, 0u, 0u);
    safe_memset(&c->envs[0], 0, sizeof(EnvNode));
    safe_memset(&c->spines[0], 0, sizeof(EnvNode));
    safe_memset(&c->ienvs[0], 0, sizeof(IEnvNode));
    c->envs_len = c->spines_len = c->ienvs_len = 1u;
    safe_memset(c->dnfs, 0, (size_t)DNF_PREALLOC * sizeof(Dnf));
    c->dnfs[DNF_ZERO].len = 0u;
    c->dnfs[DNF_ONE].len = 1u;
    c->dnfs[DNF_ONE].c[0] = (Cube32){0u, 0u};
    for (uint32_t k = 0u; k < MAX_ICTX_LEN; k++) {
        c->dnfs[DNF_ATOM_BASE + k].len = 1u;
        c->dnfs[DNF_ATOM_BASE + k].c[0] = (Cube32){1u << k, 0u};
        c->dnfs[DNF_NATOM_BASE + k].len = 1u;
        c->dnfs[DNF_NATOM_BASE + k].c[0] = (Cube32){0u, 1u << k};
    }
    c->dnfs_len = DNF_PREALLOC;
    safe_memset(c->closed_ty, 0, (size_t)nc * sizeof(CacheEntry));
    if (!is_imp)
        safe_memset(c->closed_vm, 0, (size_t)nc * sizeof(CacheEntry));
    return true;
}
static bool compute_vm_summary(EvalCtx *c, uint32_t mi, LevelList idl, uint64_t *out) {
    const DagFrame *fr = &c->slab->items[mi];
    uint32_t fid = c->slab->import_count + mi;
    B3Hasher sh;
    bool started = false;
    c->ictx_len = 0u;
    for (uint32_t i = 0u; i < fr->node_count && ctx_ok(c); i++) {
        DagNode nd = c->slab->nodes[fr->nodes_off + i];
        if ((nd.op != OP_SILVM_STEP && nd.op != OP_SILVM_EXEC) || c->slab->mfv[fr->mfv_off + i] ||
            c->slab->mfiv[fr->mfv_off + i] || !c->slab->reach_ictx0[fr->mfv_off + i])
            continue;
        if (!c->closed_vm[i].cached) {
            c->cur_node = i;
            (void)eval_node(c, 0u, 0u, idl, fid, i);
            if (!ctx_ok(c))
                return false;
        }
        uint64_t pc = 0ULL, st = 0ULL, rr[16];
        Val mem = {0};
        if (!c->closed_vm[i].is_ground ||
            !get_gnd_vm(c, whnf(c, c->closed_vm[i].val), &pc, &st, rr, &mem))
            continue;
        B3Hasher mh;
        b3_init_derive(&mh, "SLIR3:NODE", 10u);
        for (uint32_t w = 0u; w < mem.idx; w++) {
            uint8_t b8[8];
            wr_u64(b8, slice_at(c, mem, w));
            b3_update(&mh, b8, 8u);
        }
        uint8_t mdig[32], rec[189];
        b3_final(&mh, mdig);
        if (!started)
            b3_init_derive(&sh, "SLIR3:STEP", 10u), started = true;
        wr_u32(rec, i);
        rec[4] = nd.op;
        wr_u64(rec + 5, pc);
        wr_u64(rec + 13, st);
        for (uint32_t k = 0u; k < 16u; k++)
            wr_u64(rec + 21u + (size_t)k * 8u, rr[k]);
        wr_u64(rec + 149, (uint64_t)mem.idx);
        safe_memcpy(rec + 157, mdig, 32u);
        b3_update(&sh, rec, 189u);
    }
    uint8_t d[32];
    if (started)
        b3_final(&sh, d);
    *out = started ? rd_u64(d) : 0ULL;
    return ctx_ok(c);
}
static bool check_frame_types(EvalCtx *c, uint32_t fid, uint32_t oi, bool is_imp, uint64_t *vsum) {
    DagFrame *fr = is_imp ? &c->slab->imports[oi] : &c->slab->items[oi];
    if (!eval_ctx_reset(c, fid, oi, is_imp))
        return false;
    InferEnv ie0 = {0u, 0u, 0u, 0u, 0u, fid, 0u, make_id_levels(c, fr->univ_arity)};
    Val tty = whnf(c, infer_node(c, &ie0, fr->type_root));
    if (!ctx_ok(c))
        return false;
    if (is_pseudo_sort(tty.tag))
        return ctx_err(c, PH_INFER, 611u);
    if (tty.tag != V_SORT)
        return ctx_err(c, PH_INFER, 602u);
    if (fr->has_body && !check_le(c, 0u, 0u, infer_node(c, &ie0, fr->body_root),
                                  eval_node(c, 0u, 0u, ie0.lvls, fid, fr->type_root)))
        return false;
    return is_imp ? true
                  : (compute_vm_summary(c, oi, ie0.lvls, vsum) &&
                     compute_frame_cid(c->slab, fr, fr->cid));
}
static bool chk_zeros(const uint8_t *b, uint32_t a, uint32_t e) {
    for (uint32_t i = a; i < e; i++)
        if (b[i])
            return false;
    return true;
}
static bool validate_header(Slab *s, const uint8_t h[64], uint64_t flen) {
    static const uint8_t M[8] = {0x53, 0x4C, 0x41, 0x42, 0x03, 0x01, 0x00, 0x00};
    s->proto = rd_u32(h + 8);
    s->slab_caps = rd_u64(h + 16);
    s->zone_a_len = rd_u32(h + 24);
    s->item_count = rd_u32(h + 28);
    s->tlv_count = rd_u16(h + 32);
    uint32_t ec = memcmp(h, M, 8u)                  ? 201u
                  : s->proto != 0x301u              ? 202u
                  : rd_u32(h + 12)                  ? 203u
                  : (s->slab_caps & ~CAP_CUBICAL_I) ? 204u
                  : (s->zone_a_len < MIN_ZONE_A_LEN || s->zone_a_len > MAX_ZONE_A_LEN ||
                     (s->zone_a_len & 4095u) || flen < (uint64_t)s->zone_a_len)
                      ? 205u
                  : (!s->item_count || s->item_count > MAX_ITEM_COUNT) ? 206u
                  : (!s->tlv_count || s->tlv_count > MAX_TLV_COUNT)    ? 207u
                  : !chk_zeros(h, 34u, 64u)                            ? 208u
                                                                       : 0u;
    return ec ? set_err(&s->err, PH_HDR, ec, 0u, 0u) : true;
}
static bool chk_tbl_hdr(Slab *s, bool has, uint32_t off, uint32_t len, uint32_t idx, uint64_t str,
                        uint32_t *out_cnt) {
    if (!has)
        return (*out_cnt = 0u), true;
    if (len < 8u)
        return set_err(&s->err, PH_TLV, 308u, idx, 0u);
    uint32_t cnt = rd_u32(s->zone_a + off);
    if (rd_u32(s->zone_a + off + 4u) || (uint64_t)len != 8ULL + str * (uint64_t)cnt)
        return set_err(&s->err, PH_TLV, 308u, idx, 0u);
    return (*out_cnt = cnt), true;
}
static bool verify_slab(Slab *s, const uint8_t nonce[16], uint8_t out_rn[32], uint64_t *out_vm) {
    b3_derive("SLIR3:SLAB", 10u, s->zone_a, s->zone_a_len, s->merkle_root);
    b3_derive("SLIR3:NODE", 10u, NULL, 0u, s->k_node);
    uint32_t dend = 64u + 16u * (uint32_t)s->tlv_count;
    if (dend > s->zone_a_len)
        return set_err(&s->err, PH_TLV, 301u, 0u, 0u);
    bool has[8] = {0};
    uint32_t toff[8] = {0}, tlen[8] = {0}, tidx[8] = {0}, doff[64], dlen[64];
    uint16_t ptag = 0u;
    uint64_t pend = 0ULL;
    for (uint32_t i = 0u; i < (uint32_t)s->tlv_count; i++) {
        const uint8_t *e = s->zone_a + 64u + (size_t)i * 16u;
        uint16_t tg = rd_u16(e), fl = rd_u16(e + 2);
        uint32_t off = rd_u32(e + 4), len = rd_u32(e + 8);
        if (fl != 1u || rd_u32(e + 12))
            return set_err(&s->err, PH_TLV, 302u, i, 0u);
        if (tg < 1u || tg > 7u)
            return set_err(&s->err, PH_TLV, 303u, i, tg);
        if (i && tg <= ptag)
            return set_err(&s->err, PH_TLV, 304u, i, tg);
        uint64_t mino = (((i ? pend : (uint64_t)dend) + 63ULL) & ~63ULL);
        if ((off & 63u) || (uint64_t)off < mino || (uint64_t)off + len > (uint64_t)s->zone_a_len)
            return set_err(&s->err, PH_TLV, 305u, i, 0u);
        ptag = tg;
        pend = (uint64_t)off + len;
        has[tg] = true;
        toff[tg] = doff[i] = off;
        tlen[tg] = dlen[i] = len;
        tidx[tg] = i;
    }
    if (!chk_zeros(s->zone_a, dend, doff[0]) ||
        !chk_zeros(s->zone_a, doff[s->tlv_count - 1u] + dlen[s->tlv_count - 1u], s->zone_a_len))
        return set_err(&s->err, PH_TLV, 306u, 0u, 0u);
    for (uint32_t i = 1u; i < (uint32_t)s->tlv_count; i++)
        if (!chk_zeros(s->zone_a, doff[i - 1u] + dlen[i - 1u], doff[i]))
            return set_err(&s->err, PH_TLV, 306u, 0u, 0u);
    if (!has[6] || !has[7] || (has[1] && tlen[1] >= 8u && rd_u32(s->zone_a + toff[1]) && !has[4]))
        return set_err(&s->err, PH_TLV, 307u, 0u, 0u);
    uint32_t ic_cnt = 0u, ec_cnt = 0u;
    if (!chk_tbl_hdr(s, has[1], toff[1], tlen[1], tidx[1], 64ULL, &s->import_count) ||
        !chk_tbl_hdr(s, has[2], toff[2], tlen[2], tidx[2], 128ULL, &ic_cnt) ||
        !chk_tbl_hdr(s, has[3], toff[3], tlen[3], tidx[3], 64ULL, &ec_cnt))
        return false;
    if (!s->import_count && has[4] && tlen[4])
        return set_err(&s->err, PH_TLV, 308u, tidx[4], 0u);
    if (has[5]) {
        if (tlen[5] & 7u)
            return set_err(&s->err, PH_TLV, 308u, tidx[5], 0u);
        s->word_slice_bytes = s->zone_a + toff[5];
        s->arena_word_count = tlen[5] / 8u;
    }
    if ((uint64_t)tlen[6] != 64ULL * (uint64_t)s->item_count)
        return set_err(&s->err, PH_TLV, 308u, tidx[6], 0u);
    if (ic_cnt || ec_cnt)
        return set_err(&s->err, PH_TLV, 309u, 0u, 0u);
    s->items = (DagFrame *)calloc((size_t)s->item_count, sizeof(DagFrame));
    if (!s->items)
        return set_err(&s->err, PH_IO, 105u, 0u, 0u);
    uint64_t pdag = 0ULL, tot_n = 0ULL;
    for (uint32_t k = 0u; k < s->item_count; k++) {
        const uint8_t *me = s->zone_a + toff[6] + (size_t)k * 64u;
        uint32_t kf = rd_u32(me), mo = rd_u32(me + 24), ml = rd_u32(me + 28);
        uint32_t nc = rd_u32(me + 32), tr = rd_u32(me + 36), br = rd_u32(me + 40), kd = kf & 3u;
        uint16_t ua = rd_u16(me + 4);
        uint64_t mcaps = rd_u64(me + 8), maxm = rd_u64(me + 16);
        if ((maxm & AX_LEM) && ((s->slab_caps | mcaps) & CAP_CUBICAL_I))
            return set_err(&s->err, PH_TLV, 312u, k, 0u);
        if (kd > 1u || (kf >> 2) || ua > MAX_UNIV_ARITY || rd_u16(me + 6) ||
            (mcaps & ~s->slab_caps) || maxm || (k ? (uint64_t)mo != pdag : mo != 0u) || !ml ||
            (uint64_t)mo + ml > (uint64_t)tlen[7] || !nc || nc > MAX_SLAB_NODES || tr >= nc ||
            br >= nc || !chk_zeros(me, 44u, 64u))
            return set_err(&s->err, PH_TLV, 310u, k, 0u);
        pdag = (uint64_t)mo + ml;
        tot_n += nc;
        s->items[k] =
            (DagFrame){nc, tr, br, 0u, 0u, 0u, mo, ml, ua, (uint8_t)kd, 1u, {0}, mcaps, maxm};
    }
    if (pdag != (uint64_t)tlen[7])
        return set_err(&s->err, PH_TLV, 310u, s->item_count - 1u, 0u);
    if (s->import_count > MAX_IMPORT_SIGS || tot_n > (uint64_t)MAX_SLAB_NODES)
        return set_err(&s->err, PH_TLV, 311u, 0u, 0u);
    EvalCtx ctx = {.slab = s};
    bool ok = true;
    if (s->import_count) {
        s->imports = (DagFrame *)calloc((size_t)s->import_count, sizeof(DagFrame));
        s->imp_max_rank = (uint32_t *)calloc((size_t)s->import_count, sizeof(uint32_t));
        if (!s->imports || !s->imp_max_rank)
            ok = set_err(&s->err, PH_IO, 105u, 0u, 0u);
        uint64_t past = 0ULL;
        for (uint32_t i = 0u; ok && i < s->import_count; i++) {
            const uint8_t *ie = s->zone_a + toff[1] + 8u + (size_t)i * 64u;
            uint16_t ua = rd_u16(ie + 52), kf = rd_u16(ie + 54);
            uint32_t ao = rd_u32(ie + 56), al = rd_u32(ie + 60), kd = (uint32_t)(kf & 3u),
                     hs = kd ? 12u : 8u;
            uint64_t icaps = rd_u64(ie + 32), iaxm = rd_u64(ie + 40);
            if (kd > 1u || ((uint32_t)kf & ~7u) || ua > MAX_UNIV_ARITY)
                ok = set_err(&s->err, PH_IMPORT, 401u, i, 0u);
            else if ((iaxm & AX_LEM) && ((s->slab_caps | icaps) & CAP_CUBICAL_I))
                ok = set_err(&s->err, PH_IMPORT, 409u, i, 0u);
            else if ((icaps & ~s->slab_caps) || iaxm)
                ok = set_err(&s->err, PH_IMPORT, 402u, i, 0u);
            else if ((i ? (uint64_t)ao != past : ao != 0u) ||
                     (uint64_t)ao + al > (uint64_t)tlen[4] ||
                     (i + 1u == s->import_count && (uint64_t)ao + al != (uint64_t)tlen[4]))
                ok = set_err(&s->err, PH_IMPORT, 403u, i, 0u);
            else if (al < hs)
                ok = set_err(&s->err, PH_IMPORT, 404u, i, 0u);
            else {
                const uint8_t *sl = s->zone_a + toff[4] + ao;
                uint32_t nc = rd_u32(sl), tr = rd_u32(sl + 4), br = kd ? rd_u32(sl + 8) : 0u;
                past = (uint64_t)ao + al;
                if (!nc || tr >= nc || (kd && br >= nc) || tot_n + nc > (uint64_t)MAX_SLAB_NODES)
                    ok = set_err(&s->err, PH_IMPORT, 404u, i, 0u);
                else {
                    tot_n += nc;
                    DagFrame *ifr = &s->imports[i];
                    *ifr = (DagFrame){nc, tr, br,          0u,          0u,  0u,    0u,
                                      0u, ua, (uint8_t)kd, (uint8_t)kd, {0}, icaps, iaxm};
                    safe_memcpy(ifr->cid, ie, 32u);
                    s->imp_max_rank[i] = rd_u32(ie + 48);
                    uint8_t gcid[32];
                    ok = decode_dag_frame(s, ifr, sl, hs, al, i, true, i) &&
                         compute_frame_cid(s, ifr, gcid) &&
                         (memcmp(gcid, ifr->cid, 32u) == 0
                              ? true
                              : set_err(&s->err, PH_IMPORT, 407u, i, 0u)) &&
                         check_frame_types(&ctx, i, i, true, NULL);
                }
            }
        }
    }
    for (uint32_t k = 0u; ok && k < s->item_count; k++)
        ok = decode_dag_frame(s, &s->items[k], s->zone_a + toff[7], s->items[k].dag_off,
                              s->items[k].dag_off + s->items[k].dag_len, s->import_count, false, k);
    uint8_t rk[32], p60[60];
    if (ok) {
        safe_memcpy(p60, nonce, 16u);
        wr_u32(p60 + 16, s->proto);
        wr_u64(p60 + 20, s->slab_caps);
        safe_memcpy(p60 + 28, s->merkle_root, 32u);
        b3_derive("SLIR3:MAC", 9u, p60, 60u, rk);
    }
    for (uint32_t k = 0u; ok && k < s->item_count; k++) {
        uint64_t vsum = 0ULL;
        ok = check_frame_types(&ctx, s->import_count + k, k, false, &vsum);
        if (ok) {
            DagFrame *mfr = &s->items[k];
            uint8_t p104[104] = {0};
            safe_memcpy(p104, rk, 32u);
            wr_u32(p104 + 32, k);
            p104[36] = mfr->kind;
            safe_memcpy(p104 + 40, mfr->cid, 32u);
            wr_u32(p104 + 72, mfr->rank);
            wr_u64(p104 + 76, mfr->caps);
            wr_u64(p104 + 84, mfr->axiom_mask);
            wr_u32(p104 + 92, mfr->node_count);
            wr_u64(p104 + 96, vsum);
            b3_derive("SLIR3:MAC", 9u, p104, 104u, rk);
        }
    }
    if (ok) {
        safe_memcpy(out_rn, rk, 32u);
        *out_vm = ctx.slab_vm_steps;
    }
    eval_ctx_free(&ctx);
    return ok;
}

static void slab_free(Slab *s) {
    if (s->zone_a)
#ifdef _WIN32
        VirtualFree(s->zone_a, 0u, MEM_RELEASE);
#else
        free(s->zone_a);
#endif
    free(s->imports);
    free(s->imp_max_rank);
    free(s->items);
    free(s->nodes);
    free(s->children);
    free(s->mfv);
    free(s->mfiv);
    free(s->reach_ictx0);
    free(s->wire_levels);
    free(s->wire_terms);
    free(s->iw_meta_lvls);
    free(s->iw_meta_terms);
    free(s->iw_meta_valid);
}

#ifndef _WIN32
static bool load_zone_a_unbuffered(Slab *s, const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return set_err(&s->err, PH_IO, 102u, 0u, 0u);
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return set_err(&s->err, PH_IO, 104u, 0u, 0u); }
    long fl = ftell(fp);
    if (fl < 64L) { fclose(fp); return set_err(&s->err, PH_IO, 103u, 0u, 0u); }
    rewind(fp);
    uint8_t hdr[64];
    if (fread(hdr, 1u, 64u, fp) != 64u) { fclose(fp); return set_err(&s->err, PH_IO, 104u, 0u, 0u); }
    if (!validate_header(s, hdr, (uint64_t)fl)) { fclose(fp); return false; }
    uint32_t zl = s->zone_a_len;
    uint8_t *buf = (uint8_t *)malloc(zl);
    if (!buf) { fclose(fp); return set_err(&s->err, PH_IO, 105u, 0u, 0u); }
    rewind(fp);
    bool ok = (fread(buf, 1u, zl, fp) == zl);
    fclose(fp);
    if (!ok) { free(buf); return set_err(&s->err, PH_IO, 104u, 0u, 0u); }
    s->zone_a = buf; s->zone_a_len = zl;
    return true;
}
static bool check_l3_ccx(bool hi, uint32_t ci, bool hp, uint64_t pm, bool he, uint64_t em) {
    (void)hi; (void)ci; (void)hp; (void)pm; (void)he; (void)em; return true;
}
#else
static bool load_zone_a_unbuffered(Slab *s, const char *path) {
    UINT cp = CP_UTF8;
    int wl = MultiByteToWideChar(cp, 0, path, -1, NULL, 0);
    if (wl <= 0)
        cp = CP_ACP, wl = MultiByteToWideChar(cp, 0, path, -1, NULL, 0);
    WCHAR *wp = wl > 0 ? (WCHAR *)malloc((size_t)wl * sizeof(WCHAR)) : NULL;
    if (!wp)
        return set_err(&s->err, PH_IO, wl <= 0 ? 102u : 105u, 0u, 0u);
    MultiByteToWideChar(cp, 0, path, -1, wp, wl);
    HANDLE h = CreateFileW(wp, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_DELETE, NULL,
                           OPEN_EXISTING, FILE_FLAG_NO_BUFFERING | FILE_FLAG_SEQUENTIAL_SCAN, NULL);
    free(wp);
    if (h == INVALID_HANDLE_VALUE)
        return set_err(&s->err, PH_IO, 102u, 0u, 0u);
    LARGE_INTEGER fsz;
    uint8_t *p0 = NULL, *buf = NULL;
    bool ok = false;
    DWORD got = 0u;
    if (!GetFileSizeEx(h, &fsz) || fsz.QuadPart < 64LL)
        set_err(&s->err, PH_IO, 103u, 0u, 0u);
    else if (!(p0 = (uint8_t *)VirtualAlloc(NULL, 4096u, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE)))
        set_err(&s->err, PH_IO, 105u, 0u, 0u);
    else if (!ReadFile(h, p0, 4096u, &got, NULL) ||
             got < ((uint64_t)fsz.QuadPart < 4096ULL ? (DWORD)fsz.QuadPart : 4096u))
        set_err(&s->err, PH_IO, 104u, 0u, 0u);
    else if (validate_header(s, p0, (uint64_t)fsz.QuadPart)) {
        if (s->zone_a_len == 4096u)
            s->zone_a = p0, p0 = NULL, ok = true;
        else if (!(buf = (uint8_t *)VirtualAlloc(NULL, s->zone_a_len, MEM_COMMIT | MEM_RESERVE,
                                                 PAGE_READWRITE)))
            set_err(&s->err, PH_IO, 105u, 0u, 0u);
        else {
            safe_memcpy(buf, p0, 4096u);
            ok = true;
            for (uint32_t off = 4096u; ok && off < s->zone_a_len;) {
                DWORD rd = 0u,
                      ch = (s->zone_a_len - off) > 4194304u ? 4194304u : (s->zone_a_len - off);
                if (!ReadFile(h, buf + off, ch, &rd, NULL) || !rd)
                    ok = set_err(&s->err, PH_IO, 104u, 0u, 0u);
                else
                    off += (uint32_t)rd;
            }
            if (ok)
                s->zone_a = buf, buf = NULL;
        }
    }
    if (p0)
        VirtualFree(p0, 0u, MEM_RELEASE);
    if (buf)
        VirtualFree(buf, 0u, MEM_RELEASE);
    CloseHandle(h);
    return ok;
}

static bool check_l3_ccx(bool hidx, uint32_t cidx, bool hpin, uint64_t pmask, bool hexp,
                         uint64_t emask) {
    DWORD bl = 0u;
    GetLogicalProcessorInformationEx(RelationCache, NULL, &bl);
    uint8_t *buf = bl ? (uint8_t *)malloc(bl) : NULL;
    if (!buf || !GetLogicalProcessorInformationEx(
                    RelationCache, (PSYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX)buf, &bl)) {
        free(buf);
        return false;
    }
    GROUP_AFFINITY ccx[64];
    uint32_t nc = 0u;
    for (DWORD p = 0u; p + 8u <= bl;) {
        SYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX in = {0};
        DWORD sz = rd_u32(buf + p + 4u);
        if (!sz || p + sz > bl)
            break;
        safe_memcpy(&in, buf + p, sz < sizeof(in) ? sz : sizeof(in));
        if (in.Relationship == RelationCache && in.Cache.Level == 3u && in.Cache.GroupMask.Mask) {
            bool dup = false;
            for (uint32_t j = 0u; j < nc; j++)
                if (ccx[j].Group == in.Cache.GroupMask.Group &&
                    ccx[j].Mask == in.Cache.GroupMask.Mask)
                    dup = true;
            if (!dup && nc < 64u)
                ccx[nc++] = in.Cache.GroupMask;
        }
        p += sz;
    }
    free(buf);
    if (!nc ||
        (hidx && (cidx >= nc || !SetThreadGroupAffinity(GetCurrentThread(), &ccx[cidx], NULL))))
        return false;
    if (hpin) {
        GROUP_AFFINITY tgt = {0};
        for (uint32_t j = 0u; j < nc && !tgt.Mask; j++)
            if (pmask && ((uint64_t)ccx[j].Mask & pmask) == pmask)
                tgt.Group = ccx[j].Group, tgt.Mask = (KAFFINITY)pmask;
        if (!tgt.Mask || !SetThreadGroupAffinity(GetCurrentThread(), &tgt, NULL))
            return false;
    }
    PROCESSOR_NUMBER pn;
    GetCurrentProcessorNumberEx(&pn);
    if (pn.Number >= 64u)
        return false;
    uint64_t bit = 1ULL << pn.Number;
    if ((hidx && (pn.Group != ccx[cidx].Group || !((uint64_t)ccx[cidx].Mask & bit))) ||
        (hpin && !(pmask & bit)))
        return false;
    for (uint32_t j = 0u; j < nc; j++)
        if (ccx[j].Group == pn.Group &&
            (hexp ? (emask && (emask & bit) && ((uint64_t)ccx[j].Mask & emask) == emask)
                  : (((uint64_t)ccx[j].Mask & bit) != 0ULL)))
            return true;
    return false;
}

#endif

static int hex_nib(char c) {
    return (c >= '0' && c <= '9')   ? c - '0'
           : (c >= 'a' && c <= 'f') ? 10 + c - 'a'
           : (c >= 'A' && c <= 'F') ? 10 + c - 'A'
                                    : -1;
}
static bool parse_hex64(const char *s, uint64_t *o) {
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X'))
        s += 2;
    if (!s[0])
        return false;
    uint64_t v = 0ULL;
    for (uint32_t n = 0u; *s; n++) {
        int d = hex_nib(*s++);
        if (d < 0 || n >= 16u)
            return false;
        v = (v << 4) | (uint64_t)(uint32_t)d;
    }
    return (*o = v), true;
}
static bool parse_dec32(const char *s, uint32_t *o) {
    if (!s[0])
        return false;
    uint64_t v = 0ULL;
    while (*s) {
        if (*s < '0' || *s > '9')
            return false;
        v = v * 10ULL + (uint64_t)(uint32_t)(*s++ - '0');
        if (v > 0xFFFFFFFFULL)
            return false;
    }
    return (*o = (uint32_t)v), true;
}
static void print_hex32(const uint8_t d[32]) {
    static const char H[17] = "0123456789abcdef";
    char s[65];
    for (uint32_t i = 0u; i < 32u; i++)
        s[i * 2u] = H[d[i] >> 4], s[i * 2u + 1u] = H[d[i] & 15u];
    s[64] = '\0';
    fputs(s, stdout);
}
static int print_err(const ErrState *e) {
    static const char *const PN[9] = {"NONE", "IO",    "HDR",  "TLV",   "IMPORT",
                                      "DAG",  "INFER", "CONV", "BUDGET"};
    uint8_t ph = e->phase <= PH_BUDGET ? e->phase : PH_IO;
    printf("ERR %s %u %u %u\n", PN[ph], e->code, e->item_idx, e->node_idx);
    return ph == PH_IO ? 3 : (ph == PH_BUDGET ? 2 : 1);
}
static int io_err(uint32_t code) {
    ErrState e = {PH_IO, code, 0u, 0u};
    return print_err(&e);
}
static int run_blake3_test(int argc, char **argv) {
    uint32_t len = 0u;
    if (argc < 4 || !parse_dec32(argv[3], &len) || len > 1048576u)
        return 3;
    uint8_t *buf = len ? (uint8_t *)malloc(len) : NULL, dig[32];
    if (len && !buf)
        return 3;
    for (uint32_t i = 0u; i < len; i++)
        buf[i] = (uint8_t)(i % 251u);
    if (strcmp(argv[2], "hash") == 0) {
        B3Hasher h;
        b3_init_w(&h, B3_IV, 0u);
        b3_update(&h, buf, len);
        b3_final(&h, dig);
    } else if (strcmp(argv[2], "keyed") == 0 && argc >= 5 && strlen(argv[4]) == 32u)
        b3_keyed((const uint8_t *)argv[4], buf, len, dig);
    else if (strcmp(argv[2], "derive") == 0 && argc >= 5)
        b3_derive(argv[4], strlen(argv[4]), buf, len, dig);
    else {
        free(buf);
        return 3;
    }
    free(buf);
    print_hex32(dig);
    putchar('\n');
    return 0;
}
typedef struct {
    const char *path;
    const uint8_t *nonce;
    bool hi, hp, he, ccx_ok, ok;
    uint32_t cidx;
    uint64_t pm, em, vms;
    uint8_t rn[32];
    Slab slab;
} VerifyJob;
#ifdef _WIN32
static DWORD WINAPI verify_worker(LPVOID arg) {
#else
static void verify_worker(void *arg) {
#endif
    VerifyJob *j = (VerifyJob *)arg;
    if (!(j->ccx_ok = check_l3_ccx(j->hi, j->cidx, j->hp, j->pm, j->he, j->em)))
        #ifdef _WIN32
    return 0u;
#else
    return;
#endif
    j->ok = load_zone_a_unbuffered(&j->slab, j->path) &&
            verify_slab(&j->slab, j->nonce, j->rn, &j->vms);
    #ifdef _WIN32
    return 0u;
#else
    return;
#endif
}
int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "blake3-test") == 0)
        return run_blake3_test(argc, argv);
    if (argc < 5 || strcmp(argv[1], "verify") != 0)
        return io_err(101u);
    VerifyJob *job = (VerifyJob *)calloc(1u, sizeof(VerifyJob));
    if (!job)
        return io_err(105u);
    uint8_t nonce[16];
    bool hn = false;
    job->path = argv[2];
    job->nonce = nonce;
    for (int i = 3; i < argc; i++) {
        if (strcmp(argv[i], "--nonce") == 0 && i + 1 < argc) {
            const char *ns = argv[++i];
            if (strlen(ns) != 32u)
                return free(job), io_err(101u);
            for (uint32_t j = 0u; j < 16u; j++) {
                int a = hex_nib(ns[j * 2u]), b = hex_nib(ns[j * 2u + 1u]);
                if (a < 0 || b < 0)
                    return free(job), io_err(101u);
                nonce[j] = (uint8_t)(((uint32_t)a << 4) | (uint32_t)b);
            }
            hn = true;
        } else if (strcmp(argv[i], "--cas") == 0 && i + 1 < argc)
            i++;
        else if (strcmp(argv[i], "--expect-ccx") == 0) {
            if (i + 1 >= argc || !parse_hex64(argv[++i], &job->em))
                return free(job), io_err(101u);
            job->he = true;
        } else if (strcmp(argv[i], "--ccx") == 0) {
            if (i + 1 >= argc || !parse_hex64(argv[++i], &job->pm))
                return free(job), io_err(101u);
            job->hp = true;
        } else if (strcmp(argv[i], "--ccx-index") == 0) {
            if (i + 1 >= argc || !parse_dec32(argv[++i], &job->cidx))
                return free(job), io_err(101u);
            job->hi = true;
        } else
            return free(job), io_err(101u);
    }
    if (!hn)
        return free(job), io_err(101u);
#ifdef _WIN32
    HANDLE th = CreateThread(NULL, (SIZE_T)128u << 20, verify_worker, job,
                             STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
    if (!th)
        return free(job), io_err(105u);
    WaitForSingleObject(th, INFINITE);
    CloseHandle(th);
#else
    verify_worker(job);
#endif
    int rc = 0;
    if (!job->ccx_ok)
        rc = io_err(106u);
    else if (!job->ok)
        rc = print_err(&job->slab.err);
    else {
        fputs("OK ", stdout);
        print_hex32(job->rn);
        printf(" %u %llu\n", job->slab.item_count, (unsigned long long)job->vms);
    }
    slab_free(&job->slab);
    free(job);
    return rc;
}
