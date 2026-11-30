/* Clean-room SLIR v3.3 + 2LTT-SILICON-A (Module A) standalone C99 checker. */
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
#define MAX_SLAB_VM_STEPS 1073741824ULL
#define W64_MAX 0xFFFFFFFFFFFFFFFFULL

enum { PH_NONE = 0, PH_IO, PH_HDR, PH_TLV, PH_IMPORT, PH_DAG, PH_INFER, PH_CONV, PH_BUDGET };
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

static const uint8_t OP_ARITY[113] = {
    255, 0,   0, 0, 2, 2, 2,   2,   3,   1, 1, 1, 2,   1,   255, 255, 255, 0, 2, 0, 0, 0, 0,
    0,   4,   0, 0, 1, 4, 255, 255, 255, 8, 4, 3, 255, 255, 255, 255, 255, 3, 2, 6, 3, 2, 6,
    5,   255, 0, 0, 0, 0, 0,   19,  1,   1, 1, 1, 3,   3,   3,   3,   2,   2, 2, 2, 1, 2, 2,
    2,   2,   2, 3, 2, 2, 2,   4,   1,   2, 3, 1, 3,   4,   5,   5,   5,   1, 3, 3, 4, 5, 3,
    4,   1,   2, 3, 3, 3, 3,   3,   3,   1, 3, 2, 1,   3,   3,   3,   3,   2, 2, 2, 2};
static const uint8_t PRIM_OP[12] = {0,       OP_EMPTY,  OP_UNIT,       OP_TT,
                                    OP_BOOL, OP_FALSE,  OP_TRUE,       OP_NAT,
                                    OP_ZERO, OP_WORD64, OP_WORD_SLICE, OP_VM_STATE};
static uint8_t op_arity(uint8_t op) { return op <= 112u ? OP_ARITY[op] : 255u; }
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
    p[0] = (uint8_t)v;
    p[1] = (uint8_t)(v >> 8);
}
static void wr_u32(uint8_t *p, uint32_t v) {
    for (uint32_t i = 0u; i < 4u; i++)
        p[i] = (uint8_t)(v >> (i * 8u));
}
static void wr_u64(uint8_t *p, uint64_t v) {
    wr_u32(p, (uint32_t)v);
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
    s[12] = (uint32_t)ctr;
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
    uint8_t *zone_a, merkle_root[32], k_node[32], *iw_meta_valid;
    const uint8_t *word_slice_bytes;
    uint32_t zone_a_len, proto, item_count, import_count, arena_word_count;
    uint16_t tlv_count;
    uint64_t slab_caps;
    DagFrame *imports, *items;
    uint32_t *imp_max_rank, *children, *mfv;
    DagNode *nodes;
    Level *wire_levels, *iw_meta_lvls;
    LevelTerm *wire_terms, *iw_meta_terms;
    uint32_t nodes_len, nodes_cap, children_len, children_cap, mfv_len, mfv_cap;
    uint32_t wire_levels_len, wire_levels_cap, wire_terms_len, wire_terms_cap;
    uint32_t iw_meta_len, iw_meta_cap, iw_meta_terms_len, iw_meta_terms_cap, iw_meta_valid_cap;
    ErrState err;
#ifdef SIV3_FAULT_INJECT
    const char *fault_target;
    bool fault_fired;
#endif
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
    if (!vec_grow((void **)&s->nodes, &s->nodes_cap, s->nodes_len + nc, sizeof(DagNode)) ||
        !vec_grow((void **)&s->mfv, &s->mfv_cap, s->mfv_len + nc, sizeof(uint32_t)))
        return set_err(&s->err, PH_IO, 105u, 0u, 0u);
    for (uint32_t i = 0u; i < nc; i++) {
        uint32_t de = 0u;
        if (pos >= end)
            return fail_dag(s, is_imp, oi, i, 501u);
        uint8_t op = buf[pos++], cc = op_arity(op);
        if (cc == 255u)
            return fail_dag(s, is_imp, oi, i, 505u);
        DagNode nd = {op, 0u, cc, 0u, 0u, 0u, 0xFFFFFFFFu, 0ULL};
        if (op == OP_VAR) {
            if (!dec_uleb(buf, &pos, end, &nd.aux_a, &de) ||
                (nd.aux_a >= MAX_DB_IDX && ((de = 509u), 1)))
                return fail_dag(s, is_imp, oi, i, de);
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
        if (cc) {
            uint32_t coff = s->children_len;
            if (!vec_grow((void **)&s->children, &s->children_cap, coff + cc, sizeof(uint32_t)))
                return set_err(&s->err, PH_IO, 105u, 0u, 0u);
            nd.child_off = coff;
            for (uint16_t c = 0u; c < cc; c++) {
                uint32_t raw = 0u, cm = 0u;
                if (!dec_uleb(buf, &pos, end, &raw, &de))
                    return fail_dag(s, is_imp, oi, i, de);
                uint32_t tg = raw & 3u, val = raw >> 2;
                if (!tg) {
                    if (val >= i)
                        return fail_dag(s, is_imp, oi, i, 506u);
                    cm = s->mfv[fr->mfv_off + val];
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
                if (cm > m)
                    m = cm;
                s->children[coff + c] = raw;
            }
            s->children_len = coff + cc;
        }
        s->nodes[fr->nodes_off + i] = nd;
        s->mfv[fr->mfv_off + i] = m;
    }
    s->nodes_len += nc;
    s->mfv_len += nc;
    if (pos != end)
        return fail_dag(s, is_imp, oi, nc ? nc - 1u : 0u, 502u);
    if (s->mfv[fr->mfv_off + fr->type_root])
        return fail_dag(s, is_imp, oi, fr->type_root, 513u);
    if (fr->has_body && s->mfv[fr->mfv_off + fr->body_root])
        return fail_dag(s, is_imp, oi, fr->body_root, 513u);
    uint8_t *reach = (uint8_t *)calloc((size_t)nc, 1u);
    if (!reach)
        return set_err(&s->err, PH_IO, 105u, 0u, 0u);
    reach[fr->type_root] = 1u;
    if (fr->has_body)
        reach[fr->body_root] = 1u;
    for (uint32_t k = nc; k > 0u; k--) {
        if (!reach[k - 1u])
            continue;
        const DagNode *nd = &s->nodes[fr->nodes_off + k - 1u];
        for (uint16_t c = 0u; c < nd->child_cnt; c++)
            if (!(s->children[nd->child_off + c] & 3u))
                reach[s->children[nd->child_off + c] >> 2] = 1u;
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
        if (nd->op == OP_VAR) {
            wr_u32(tmp, nd->aux_a);
            b3_update(&h, tmp, 4u);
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
enum { CLO_AST = 1, CLO_LAM_COD, CLO_CONST, CLO_NAT_STEP, CLO_ID_MOTIVE, CLO_BINREC_STEP };
enum { CLO_W64_EXT = 7, CLO_IW_FAM1, CLO_IW_RINF_TY, CLO_IW_RINF, CLO_IW_MOTIVE, CLO_IHINF_BODY };
enum { CLO_IW_STEP = 13 };
enum { BI_CONST = 1, BI_CHFIN_STEP, BI_CHFIN_STEP2, BI_IHFIN_MOTIVE, BI_IHFIN_STEP };
enum { BI_IHFIN_STEP2 = 6, BI_IHFIN_STEP3, BI_IHINF_MOTIVE, BI_IHINF_TRUE, BI_INF_IH };
enum { N_VAR = 1, N_CONST, N_APP, N_FST, N_SND, N_LOWER, N_EMPTY_REC, N_BOOL_REC, N_NAT_REC };
enum { N_IW_REC = 10, N_IW_MAP_IH, N_IW_MAP_INF, N_J_F, N_J_S, N_K_S, N_W64_BIN_REC, N_ALU };
enum { N_SLICE = 18, N_VM_PROJ, N_SILVM_STEP, N_SILVM_EXEC, N_AX };

typedef struct {
    uint8_t tag, aux;
    uint16_t pad;
    uint32_t idx;
    uint64_t data;
} Val;
typedef struct {
    uint8_t kind, aux;
    uint16_t pad;
    uint32_t frame_id, node_idx, ty_env, val_env;
    LevelList env_levels;
    Level l0;
    Val v[5];
} Clos;
typedef struct {
    uint8_t stage, pad[3];
    Val I, A, k_fin, r_fin, has_inf, B, r_inf;
    Level u_A, u_B, u_W;
} IWParams;
typedef struct {
    Val pc, status, mem, r[16];
} VMStateBox;
typedef struct {
    uint8_t aux, pad[3];
    uint32_t u32;
    Level l0, l1;
    LevelList lvls;
    Val v[4];
    Clos clo;
} VBox;
typedef struct {
    uint8_t kind, op, aux, pad;
    uint32_t u32, n0;
    Level l0;
    LevelList lvls;
    Val v[5];
} Neut;
typedef struct {
    uint32_t prev, len;
    Val val;
} EnvNode;
typedef struct {
    uint8_t cached, is_ground;
    Val val;
} CacheEntry;
typedef struct {
    uint32_t ty, val, len, fid;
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
    VMStateBox *vms;
    EnvNode *envs, *spines;
    Level *elvl;
    LevelTerm *eterm;
    uint64_t *dyn_words;
    CacheEntry *closed_ty, *closed_vm;
    uint32_t boxes_len, boxes_cap, neuts_len, neuts_cap, iws_len, iws_cap, vms_len, vms_cap;
    uint32_t envs_len, envs_cap, spines_len, spines_cap, elvl_len, elvl_cap, eterm_len, eterm_cap;
    uint32_t dyn_words_len, dyn_words_cap, closed_ty_cap, closed_vm_cap;
} EvalCtx;

#define BX(v) (c->boxes[(v).idx])
#define IW(i) (c->iws[(i)])
#define ZV ((Val){0u, 0u, 0u, 0u, 0ULL})
#define VI(t) ((Val){(uint8_t)(t), 0u, 0u, 0u, 0ULL})
#define W64(x) ((Val){V_W64_LIT, 0u, 0u, 0u, (uint64_t)(x)})
#define L0 ((Level){0u, 0u, 0u, 0u})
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
static Val box_v(EvalCtx *c, uint8_t tg, VBox b) {
    if (!grow_slot(c, (void **)&c->boxes, &c->boxes_cap, &c->boxes_len, sizeof(VBox), true))
        return ZV;
    uint32_t idx = c->boxes_len - 1u;
    c->boxes[idx] = b;
    Val r = {tg, 0u, 0u, idx, 0ULL};
#ifdef SIV3_FAULT_INJECT
    if (c->slab->fault_target && !c->slab->fault_fired) {
        if (strcmp(c->slab->fault_target, "val") == 0) {
            c->slab->fault_fired = true;
            r.tag ^= 1u;
        } else if (strcmp(c->slab->fault_target, "arena") == 0 && tg != V_SORT && tg != V_NEUTRAL) {
            c->slab->fault_fired = true;
            c->boxes[idx].v[0].tag ^= 1u;
        }
    }
#endif
    return r;
}
static Val mk_bx(EvalCtx *c, uint8_t tg, uint32_t u, Val a, Val b, Val d) {
    return box_v(c, tg, (VBox){.u32 = u, .v = {a, b, d, ZV}});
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
    return neut_v(c, ty, (Neut){k, op, aux, 0u, u32, n0, l0, {0u, 0u, 0u}, {a, b, d, e, f}});
}
#define MK_N3(ty, k, n0, a, b, d) mk_nf(c, (ty), (k), 0u, 0u, 0u, (n0), L0, (a), (b), (d), ZV, ZV)
#define SORT(s, u) box_v(c, V_SORT, (VBox){.aux = (s), .l0 = (u)})
#define S0 SORT(STAGE_S, L0)
#define REN(n, t) mk_bx(c, V_NEUTRAL, (n), (t), ZV, ZV)
#define MKIW(u, i) mk_bx(c, V_IW, (u), (i), ZV, ZV)
#define NVAR(t, l) mk_nf(c, (t), N_VAR, 0u, 0u, (l), 0u, L0, (t), ZV, ZV, ZV, ZV)
#define IWPI(iw, k, ax, l, a) mk_pi_k(c, IW(iw).I, (k), (ax), (iw), (l), (a), ZV, ZV)
static Val mk_clo(EvalCtx *c, uint8_t tg, Val d, Clos cl) {
    return box_v(c, tg, (VBox){.v = {d}, .clo = cl});
}
static Val mk_arr(EvalCtx *c, Val a, Val b) {
    return mk_clo(c, V_PI, a, (Clos){.kind = CLO_CONST, .v = {b}});
}
static Val mk_cl_ast(EvalCtx *c, uint8_t tg, Val d, uint8_t k, uint32_t fid, uint32_t ni,
                     uint32_t te, uint32_t ve, LevelList ll, Val v0) {
    return mk_clo(c, tg, d, (Clos){k, 0u, 0u, fid, ni, te, ve, ll, L0, {v0, ZV, ZV, ZV, ZV}});
}
static Val mk_pi_k(EvalCtx *c, Val d, uint8_t k, uint8_t aux, uint32_t fid, Level l, Val a, Val b,
                   Val g) {
    return mk_clo(c, V_PI, d,
                  (Clos){k, aux, 0u, fid, 0u, 0u, 0u, {0u, 0u, 0u}, l, {a, b, g, ZV, ZV}});
}
static Val mk_bi(EvalCtx *c, uint8_t k, uint32_t u, Level l, Val a, Val b, Val d0, Val d1) {
    return box_v(c, V_BUILTIN, (VBox){.aux = k, .u32 = u, .l0 = l, .v = {a, b, d0, d1}});
}
#define BI(k, u, l, a, b, d) mk_bi(c, (k), (u), (l), (a), (b), (d), ZV)
static uint32_t push_iw(EvalCtx *c, IWParams p) {
    if (!grow_slot(c, (void **)&c->iws, &c->iws_cap, &c->iws_len, sizeof(IWParams), false))
        return 0u;
    return (c->iws[c->iws_len - 1u] = p), c->iws_len - 1u;
}
static Val mk_vm_box(EvalCtx *c, Val pc, Val st, const Val r[16], Val mem) {
    if (!grow_slot(c, (void **)&c->vms, &c->vms_cap, &c->vms_len, sizeof(VMStateBox), true))
        return ZV;
    uint32_t vi = c->vms_len - 1u;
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
    (*arr)[idx] = (EnvNode){prev, prev ? (*arr)[prev].len + 1u : 1u, val};
    return idx;
}
static Val env_get(EvalCtx *c, uint32_t e, uint32_t db) {
    for (uint32_t i = 0u; i < db && e; i++)
        e = c->envs[e].prev;
#ifdef SIV3_FAULT_INJECT
    if (e && c->slab->fault_target && !c->slab->fault_fired &&
        strcmp(c->slab->fault_target, "env") == 0) {
        c->slab->fault_fired = true;
        c->envs[e].val.tag ^= 1u;
    }
#endif
    return e ? c->envs[e].val : ZV;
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
        t.off = ladd_u(c, t.off, d), c->eterm[off + i] = t;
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
        c->eterm[ti] = (LevelTerm){i, 0u, 0u}, c->elvl[ll.off + i] = (Level){0u, ti, 1u, 0u};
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
            if ((y >> i) & 1ULL)
                rl ^= (x << i), rh ^= i ? (x >> (64u - i)) : 0ULL;
        return op == OP_W64_CLMUL_LO ? rl : rh;
    }
    if (op == OP_W64_CLZ) {
        if (!x)
            return 64ULL;
        for (uint32_t s = 32u; s; s >>= 1)
            if (!(x >> (64u - s)))
                rl += s, x <<= s;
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

static Val eval_ref(EvalCtx *c, uint32_t venv, LevelList lvls, uint32_t fid, uint32_t raw);
static Val eval_node(EvalCtx *c, uint32_t venv, LevelList lvls, uint32_t fid, uint32_t ni);
static Val infer_ref(EvalCtx *c, const InferEnv *e, uint32_t raw);
static Val whnf(EvalCtx *c, Val v);
static Val apply_val(EvalCtx *c, Val fn, Val arg);
static Val do_elim(EvalCtx *c, uint8_t op, uint8_t aux, const Val a[6]);
static Val do_iw_rec(EvalCtx *c, Val P, Level w, Val step, Val wv);
static Val do_alu(EvalCtx *c, uint8_t op, Val a, Val b, Val d);
static Val do_slice(EvalCtx *c, uint8_t op, Val a, Val b, Val d);
static bool conv(EvalCtx *c, uint32_t cl, Val ty, Val v1, Val v2);

static Val app2(EvalCtx *c, Val f, Val a, Val b) { return apply_val(c, apply_val(c, f, a), b); }
static Val app3(EvalCtx *c, Val f, Val a, Val b, Val d) {
    return apply_val(c, app2(c, f, a, b), d);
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
    Clos cl = {CLO_IHINF_BODY, 0u, 0u, iw, 0u, 0u, 0u, {0u, 0u, 0u}, L0, {P, iv, av, ci, ZV}};
    return mk_clo(c, V_PI, app2(c, IW(iw).B, iv, av), cl);
}
static bool chk_lu(EvalCtx *c, Level u) { return (void)lvl_add(c, u, 1u), ctx_ok(c); }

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
    Val cur = eval_node(c, 0u, BX(v).lvls, ii, c->slab->imports[ii].body_root);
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
            res = eval_ref(c, nv, cl.env_levels, cl.frame_id, cl.node_idx);
    } else if (k == CLO_LAM_COD) {
        uint32_t nt = list_push(c, true, cl.ty_env, cl.v[0]),
                 nv = list_push(c, true, cl.val_env, arg);
        InferEnv ie = {nt, nv, nt ? c->envs[nt].len : 0u, cl.frame_id, cl.env_levels};
        if (ctx_ok(c))
            res = infer_ref(c, &ie, cl.node_idx);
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
    else if (k >= CLO_IW_FAM1) {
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
        uint8_t k = b.aux,
                ist = (k == BI_IHFIN_MOTIVE || k == BI_IHINF_MOTIVE) ? IW(b.u32).stage : 0u;
        if (k == BI_CHFIN_STEP2)
            res = mk_clo(c, V_SIGMA, MKIW(b.u32, apply_val(c, b.v[0], b.v[1])),
                         (Clos){.kind = CLO_CONST, .v = {arg}});
        else if (k == BI_IHFIN_STEP3) {
            Val r2 = apply_val(c, b.v[3], do_e1(c, OP_SND, 0, arg));
            res = mk_clo(c, V_SIGMA,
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
        else if (w.tag == V_NEUTRAL) {
            uint32_t wn = BX(w).u32;
            uint8_t nk = op == OP_EMPTY_REC  ? N_EMPTY_REC
                         : op == OP_BOOL_REC ? N_BOOL_REC
                         : op == OP_NAT_REC  ? N_NAT_REC
                                             : N_W64_BIN_REC;
            res = MK_N3(apply_val(c, a[0], w), nk, wn, a[0], op == OP_EMPTY_REC ? ZV : a[1],
                        op == OP_EMPTY_REC ? ZV : a[2]);
        }
    } else if (op == OP_J_F || op == OP_J_S || op == OP_K_S) {
        Val wp = whnf(c, a[op == OP_K_S ? 4 : 5]);
        uint8_t nk = op == OP_J_F ? N_J_F : (op == OP_J_S ? N_J_S : N_K_S);
        if (ctx_ok(c) && wp.tag == (op == OP_J_F ? V_REFL_F : V_REFL_S))
            res = a[3];
        else if (ctx_ok(c) && wp.tag == V_NEUTRAL) {
            uint32_t wn = BX(wp).u32;
            res = mk_nf(c, op == OP_K_S ? apply_val(c, a[2], wp) : app2(c, a[2], a[4], wp), nk, 0u,
                        0u, 0u, wn, L0, a[0], a[1], a[2], a[3], op == OP_K_S ? ZV : a[4]);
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
        r[rd1] = alu_lit(VM_ALU[op], v1, v2, v3), (*pc)++;
        if (op < 4u)
            r[rd2] = alu_lit((uint8_t)(VM_ALU[op] + 1u), v1, v2, v3);
    } else if (op == 13u || op == 14u) {
        Val src = op == 13u ? wi : *mem;
        if (v1 < (uint64_t)src.idx)
            r[rd1] = slice_at(c, src, (uint32_t)v1), (*pc)++;
        else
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
                *mem = (Val){V_SLICE_LIT, 1u, 0u, mem->idx, (uint64_t)(*doff)}, *mm = true;
            }
            c->dyn_words[*doff + (uint32_t)v1] = v2, (*pc)++;
        }
    } else if (op <= 18u)
        r[rd1] = op == 16u ? (uint64_t)wi.idx : op == 17u ? (uint64_t)mem->idx : imm, (*pc)++;
    else if (op == 19u)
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
        pcn = do_alu(c, OP_W64_CMOV, ok, pcn, W64(pcv)),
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
    else
        pcn = W64(pcv), stn = W64(1);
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
        if (ctx_ok(c) && ws.tag == V_W64_LIT && ws.data)
            res = wst, done = true;
        else if (ctx_ok(c) && (!is_exec || wg.tag == V_W64_LIT)) {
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
                    else
                        c->slab_vm_steps++,
                            silvm_native_step(c, wp, wi, &pc, &sn, rr, &mem, &mm, &doff);
                Val vr[16];
                for (uint32_t k = 0u; k < 16u; k++)
                    vr[k] = W64(rr[k]);
                res = ctx_ok(c) ? mk_vm_box(c, W64(pc), W64(sn), vr, mem) : ZV, done = true;
            } else if (is_exec && ctx_ok(c)) {
                Val h = W64(wg.data >> 1),
                    s2 = do_silvm(c, prog, inp, do_silvm(c, prog, inp, st, true, h), true, h);
                res = (wg.data & 1ULL) ? do_silvm(c, prog, inp, s2, false, ZV) : s2, done = true;
            } else if (!is_exec && ctx_ok(c) && wp.tag == V_SLICE_LIT && wst.tag == V_MK_VM_STATE) {
                Val wpc = whnf(c, c->vms[wst.idx].pc);
                if (ctx_ok(c) && wpc.tag == V_W64_LIT && ws.tag == V_W64_LIT && !ws.data)
                    res = silvm_sym_step(c, wp, inp, wst, wpc.data), done = true;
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

/* Shared premise & result types for all 30 OP_AX_* laws (0x53..0x70) */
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

/* Evaluation */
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
    Val ity = eval_node(c, 0u, il, ii, c->slab->imports[ii].type_root);
    return ctx_ok(c) ? neut_v(c, ity, (Neut){.kind = N_CONST, .u32 = ii, .lvls = il}) : ZV;
}
static Val eval_ref(EvalCtx *c, uint32_t venv, LevelList lvls, uint32_t fid, uint32_t raw) {
    uint32_t tg = raw & 3u, val = raw >> 2;
    if (!tg)
        return eval_node(c, venv, lvls, fid, val);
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
static Val eval_node(EvalCtx *c, uint32_t venv, LevelList lvls, uint32_t fid, uint32_t ni) {
    if (!enter_step(c))
        return ZV;
    const DagFrame *fr = get_fr(c, fid);
    DagNode nd = c->slab->nodes[fr->nodes_off + ni];
    const uint32_t *ch = nd.child_cnt ? (c->slab->children + nd.child_off) : NULL;
    Val res = ZV, ev[8] = {{0}};
    uint8_t op = nd.op, pv = op_prim_val(op);
    bool pre = nd.child_cnt && nd.child_cnt <= 8u && op != OP_PI && op != OP_LAM &&
               op != OP_SIGMA && op != OP_PAIR && op != OP_SILVM_STEP && op != OP_SILVM_EXEC;
#define ER(k) eval_ref(c, venv, lvls, fid, ch[k])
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
                        fid, ch[1], 0u, venv, lvls, ZV);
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
        bool cbl =
            !c->is_import_check && fid == c->active_frame_id && !c->slab->mfv[fr->mfv_off + ni];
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
    else
        res = do_elim(c, op, nd.aux, ev);
#undef ER
    leave_st(c);
    return res;
}

/* Type-directed conv & 22-head conv_neutral */
#define CV(t, x, y) conv(c, cl, (t), (x), (y))
static void rec_sig(EvalCtx *c, uint8_t ht, Val P, Val *b0, Val *st) {
    *b0 = ht == V_BOOL ? VI(V_FALSE) : ht == V_NAT ? VI(V_ZERO) : W64(0);
    *st = ht == V_BOOL ? apply_val(c, P, VI(V_TRUE))
                       : mk_pi_k(c, VI(ht), ht == V_NAT ? CLO_NAT_STEP : CLO_BINREC_STEP, 0u, 0u,
                                 L0, P, ZV, ZV);
}
static bool conv_iw_p(EvalCtx *c, uint32_t cl, uint32_t iw1, uint32_t iw2) {
    IWParams p1 = IW(iw1), p2 = IW(iw2);
    return p1.stage == p2.stage && CV(S0, p1.I, p2.I) && CV(mk_arr(c, p1.I, S0), p1.A, p2.A) &&
           CV(IWPI(iw1, CLO_IW_FAM1, 0u, L0, ZV), p1.k_fin, p2.k_fin) &&
           CV(IWPI(iw1, CLO_IW_FAM1, 1u, L0, ZV), p1.r_fin, p2.r_fin) &&
           CV(IWPI(iw1, CLO_IW_FAM1, 2u, L0, ZV), p1.has_inf, p2.has_inf) &&
           CV(IWPI(iw1, CLO_IW_FAM1, 3u, L0, ZV), p1.B, p2.B) &&
           CV(IWPI(iw1, CLO_IW_FAM1, 4u, L0, ZV), p1.r_inf, p2.r_inf);
}
static bool conv_iw_ms(EvalCtx *c, uint32_t cl, uint32_t iw, Level l0, const Val a[5],
                       const Val b[5]) {
    return CV(IWPI(iw, CLO_IW_MOTIVE, 0u, L0, ZV), a[0], b[0]) &&
           CV(IWPI(iw, CLO_IW_STEP, 0u, l0, a[0]), a[1], b[1]);
}
static bool conv_neutral(EvalCtx *c, uint32_t cl, uint32_t ni1, uint32_t ni2, Val *out);
static bool cn_h(EvalCtx *c, uint32_t cl, uint32_t n1, uint32_t n2, uint8_t tg, Val *ft) {
    return conv_neutral(c, cl, n1, n2, ft) && (*ft = whnf(c, *ft)).tag == tg;
}
static bool conv_neutral(EvalCtx *c, uint32_t cl, uint32_t ni1, uint32_t ni2, Val *out) {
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
            rty = eval_node(c, 0u, a.lvls, a.u32, c->slab->imports[a.u32].type_root);
    } else if (k == N_APP) {
        if ((ok = cn_h(c, cl, a.n0, b.n0, V_PI, &ft) && CV(BX(ft).v[0], a.v[0], b.v[0])))
            rty = apply_clo(c, BX(ft).clo, a.v[0]);
    } else if (k == N_FST || k == N_SND) {
        if ((ok = cn_h(c, cl, a.n0, b.n0, V_SIGMA, &ft))) {
            VBox fb = BX(ft);
            rty = k == N_FST ? fb.v[0] : apply_clo(c, fb.clo, do_e1(c, OP_FST, 0, REN(a.n0, ft)));
        }
    } else if (k == N_LOWER) {
        if ((ok = cn_h(c, cl, a.n0, b.n0, V_LIFT, &ft)))
            rty = BX(ft).v[0];
    } else if (k == N_EMPTY_REC || k == N_BOOL_REC || k == N_NAT_REC || k == N_W64_BIN_REC) {
        uint8_t ht = k == N_EMPTY_REC  ? V_EMPTY
                     : k == N_BOOL_REC ? V_BOOL
                     : k == N_NAT_REC  ? V_NAT
                                       : V_WORD64;
        Val T = VI(ht), b0 = ZV, s2 = ZV;
        if (cn_h(c, cl, a.n0, b.n0, ht, &ft) && CV(mk_arr(c, T, S0), a.v[0], b.v[0])) {
            if (k != N_EMPTY_REC)
                rec_sig(c, ht, a.v[0], &b0, &s2);
            if ((ok = k == N_EMPTY_REC ||
                      (CV(apply_val(c, a.v[0], b0), a.v[1], b.v[1]) && CV(s2, a.v[2], b.v[2]))))
                rty = apply_val(c, a.v[0], REN(a.n0, T));
        }
    } else if (k == N_IW_REC) {
        if ((ok = cn_h(c, cl, a.n0, b.n0, V_IW, &ft) &&
                  conv_iw_ms(c, cl, BX(ft).u32, a.l0, a.v, b.v))) {
            Val iv = BX(ft).v[0];
            rty = app2(c, a.v[0], iv, REN(a.n0, ft));
        }
    } else if (k == N_IW_MAP_IH) {
        if (cn_h(c, cl, a.n0, b.n0, V_NAT, &ft) && conv_iw_p(c, cl, a.u32, b.u32) &&
            conv_iw_ms(c, cl, a.u32, a.l0, a.v, b.v) &&
            CV(mk_arr(c, VI(V_NAT), IW(a.u32).I), a.v[2], b.v[2])) {
            Val nv = REN(a.n0, VI(V_NAT));
            if ((ok = CV(iw_chfin_at(c, a.u32, a.v[2], nv), a.v[3], b.v[3])))
                rty = iw_ihfin_at(c, a.u32, a.v[0], a.l0, a.v[2], nv, a.v[3]);
        }
    } else if (k == N_IW_MAP_INF) {
        if (cn_h(c, cl, a.n0, b.n0, V_BOOL, &ft) && conv_iw_p(c, cl, a.u32, b.u32) &&
            conv_iw_ms(c, cl, a.u32, a.l0, a.v, b.v) && CV(IW(a.u32).I, a.v[2], b.v[2]) &&
            CV(apply_val(c, IW(a.u32).A, a.v[2]), a.v[3], b.v[3])) {
            Val hv = REN(a.n0, VI(V_BOOL));
            if ((ok = CV(iw_chinf_m(c, a.u32, a.v[2], a.v[3], hv), a.v[4], b.v[4])))
                rty = iw_ihinf(c, a.u32, a.v[0], a.l0, a.v[2], a.v[3], a.v[4]);
        }
    } else if (k == N_J_F || k == N_J_S || k == N_K_S) {
        bool isf = k == N_J_F, isk = k == N_K_S;
        uint8_t et = isf ? V_IDF : V_EQS, rt = isf ? V_REFL_F : V_REFL_S;
        if (cn_h(c, cl, a.n0, b.n0, et, &ft)) {
            Val A = BX(ft).v[0], ax = BX(ft).v[1], y = BX(ft).v[2];
            Val eq = mk_bx(c, V_EQS, 0u, A, ax, ax), rf = mk_bx(c, rt, 0u, A, ax, ZV);
            Val mty = isk ? mk_arr(c, eq, S0)
                          : mk_pi_k(c, A, CLO_ID_MOTIVE, et, 0u, L0, A, ax,
                                    SORT(isf ? STAGE_F : STAGE_S, L0));
            if ((ok = CV(mty, a.v[2], b.v[2]) &&
                      CV(isk ? apply_val(c, a.v[2], rf) : app2(c, a.v[2], ax, rf), a.v[3], b.v[3])))
                rty = isk ? apply_val(c, a.v[2], REN(a.n0, eq)) : app2(c, a.v[2], y, REN(a.n0, ft));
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
    }
    leave_st(c);
    return (ok && ctx_ok(c)) ? ((*out = rty), true) : false;
}

static bool conv_lazy_spec(EvalCtx *c, uint32_t cl, uint32_t imp, LevelList lvls, uint32_t sp1,
                           uint32_t sp2) {
    uint32_t sl = c->spines[sp1].len;
    Val *a = (Val *)malloc((size_t)sl * 2u * sizeof(Val));
    if (!a)
        return ctx_err(c, PH_IO, 105u);
    for (uint32_t k = sl, w1 = sp1, w2 = sp2; k;
         k--, w1 = c->spines[w1].prev, w2 = c->spines[w2].prev)
        a[k - 1u] = c->spines[w1].val, a[sl + k - 1u] = c->spines[w2].val;
    Val cty = eval_node(c, 0u, lvls, imp, c->slab->imports[imp].type_root);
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

static bool conv(EvalCtx *c, uint32_t cl, Val ty, Val v1, Val v2) {
    if (!enter_step(c))
        return false;
    Val wty = whnf(c, ty);
    bool ok = false;
    if (!ctx_ok(c))
        ok = false;
    else if (wty.tag == V_UNIT)
        ok = true;
    else if (wty.tag == V_PI) {
        VBox wb = BX(wty);
        Val x = NVAR(wb.v[0], cl);
        ok = ctx_ok(c) &&
             conv(c, cl + 1u, apply_clo(c, wb.clo, x), apply_val(c, v1, x), apply_val(c, v2, x));
    } else if (wty.tag == V_SIGMA) {
        VBox wb = BX(wty);
        Val f1 = do_e1(c, OP_FST, 0, v1), f2 = do_e1(c, OP_FST, 0, v2);
        ok = ctx_ok(c) && CV(wb.v[0], f1, f2) &&
             CV(apply_clo(c, wb.clo, f1), do_e1(c, OP_SND, 0, v1), do_e1(c, OP_SND, 0, v2));
    } else if (wty.tag == V_LIFT) {
        Val A = BX(wty).v[0];
        ok = CV(A, do_e1(c, OP_LIFT_LOWER, 0, v1), do_e1(c, OP_LIFT_LOWER, 0, v2));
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
            spec = same && (!n1 || conv_lazy_spec(c, cl, i1, l1, sp1, sp2));
        }
        ok = spec ? ctx_ok(c)
                  : (ctx_ok(c) && CV(wty, (b1 && (!b2 || i1 >= i2)) ? unfold_def(c, v1) : v1,
                                     (b2 && (!b1 || i2 >= i1)) ? unfold_def(c, v2) : v2));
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
        } else if (tg == V_SORT)
            ok = BX(v1).aux == BX(v2).aux && lvl_eq(c, BX(v1).l0, BX(v2).l0);
        else if (tg == V_PI || tg == V_SIGMA) {
            Val A1 = BX(v1).v[0], A2 = BX(v2).v[0];
            Clos B1 = BX(v1).clo, B2 = BX(v2).clo;
            if (CV(S0, A1, A2)) {
                Val x = NVAR(A1, cl);
                ok = ctx_ok(c) && conv(c, cl + 1u, S0, apply_clo(c, B1, x), apply_clo(c, B2, x));
            }
        } else if (tg == V_LIFT) {
            VBox b1 = BX(v1), b2 = BX(v2);
            ok = lvl_eq(c, b1.l0, b2.l0) &&
                 lvl_eq(c, lvl_max(c, b1.l0, b1.l1), lvl_max(c, b2.l0, b2.l1)) &&
                 CV(SORT(STAGE_S, b1.l0), b1.v[0], b2.v[0]);
        } else if (tg == V_SUCC)
            ok = CV(VI(V_NAT), BX(v1).v[0], BX(v2).v[0]);
        else if (tg == V_IW)
            ok = conv_iw_p(c, cl, BX(v1).u32, BX(v2).u32) &&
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
        } else if (tg == V_NEUTRAL) {
            Val d = ZV;
            ok = conv_neutral(c, cl, BX(v1).u32, BX(v2).u32, &d);
        }
    }
    leave_st(c);
    return ok && ctx_ok(c);
}
#undef CV

/* Type Checking */
static bool check_le(EvalCtx *c, uint32_t cl, Val t1, Val t2) {
    Val w1 = whnf(c, t1), w2 = whnf(c, t2);
    if (!ctx_ok(c))
        return false;
    if (w1.tag == V_SORT && w2.tag == V_SORT)
        return (BX(w1).aux == STAGE_S && BX(w2).aux == STAGE_F) ? ctx_err(c, PH_INFER, 607u)
               : lvl_eq(c, BX(w1).l0, BX(w2).l0)                ? true
                                                                : ctx_err(c, PH_CONV, 701u);
    return conv(c, cl, S0, w1, w2) ? true : ctx_err(c, PH_CONV, 701u);
}
static bool inf_tag(EvalCtx *c, const InferEnv *e, uint32_t r, uint8_t tg, uint32_t err, Val *out) {
    Val t = whnf(c, infer_ref(c, e, r));
    return !ctx_ok(c) ? false : t.tag != tg ? ctx_err(c, PH_INFER, err) : ((*out = t), true);
}
static bool inf_sort(EvalCtx *c, const InferEnv *e, uint32_t r, int rs, uint8_t *os, Level *ou) {
    Val t = ZV;
    return !inf_tag(c, e, r, V_SORT, 602u, &t) ? false
           : (rs >= 0 && (int)BX(t).aux != rs) ? ctx_err(c, PH_INFER, 607u)
                                               : ((*os = BX(t).aux), (*ou = BX(t).l0), true);
}
static bool inf_ty_tag(EvalCtx *c, const InferEnv *e, uint32_t r, uint8_t tg, uint32_t err,
                       Val *out) {
    uint8_t s1 = 0u;
    Level u1 = L0;
    if (!inf_sort(c, e, r, -1, &s1, &u1))
        return false;
    Val v = whnf(c, eval_ref(c, e->val, e->lvls, e->fid, r));
    return !ctx_ok(c) ? false : v.tag != tg ? ctx_err(c, PH_INFER, err) : ((*out = v), true);
}
static bool chk_motive(EvalCtx *c, const InferEnv *e, uint32_t ref, Val d1, uint8_t d2k,
                       uint32_t u32, Val a, Val b, int req_s, uint32_t berr, uint8_t *os,
                       Level *ow) {
    Val wp = ZV;
    if (!inf_tag(c, e, ref, V_PI, 603u, &wp))
        return false;
    VBox wb = BX(wp);
    if (!conv(c, e->len, S0, wb.v[0], d1))
        return ctx_err(c, PH_CONV, 701u);
    Val x1 = NVAR(d1, e->len), ret = whnf(c, apply_clo(c, wb.clo, x1));
    if (!ctx_ok(c))
        return false;
    if (d2k) {
        if (ret.tag != V_PI)
            return ctx_err(c, PH_INFER, berr == 602u ? 603u : 609u);
        Val dom2 = BX(ret).v[0], exp2 = d2k == 1u ? apply_val(c, a, x1)
                                        : d2k == 2u
                                            ? MKIW(u32, x1)
                                            : mk_bx(c, d2k == 3u ? V_IDF : V_EQS, 0u, a, b, x1);
        Clos c2 = BX(ret).clo;
        if (!conv(c, e->len + 1u, S0, dom2, exp2))
            return ctx_err(c, PH_CONV, 701u);
        ret = whnf(c, apply_clo(c, c2, NVAR(exp2, e->len + 1u)));
        if (!ctx_ok(c))
            return false;
    }
    if (ret.tag != V_SORT)
        return ctx_err(c, PH_INFER, berr);
    if (req_s >= 0 && (int)BX(ret).aux != req_s)
        return ctx_err(c, PH_INFER, 607u);
    return (*os = BX(ret).aux), (*ow = BX(ret).l0), true;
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
        res = eval_node(c, 0u, (LevelList){0u, 0u, 0u}, val, c->slab->imports[val].type_root);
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
    uint32_t saved = c->cur_node;
    if (ein->fid == c->active_frame_id)
        c->cur_node = ni;
    const DagFrame *fr = get_fr(c, ein->fid);
    bool closed = !c->slab->mfv[fr->mfv_off + ni];
    if (closed && ein->fid == c->active_frame_id && c->closed_ty[ni].cached)
        return (c->cur_node = saved), leave_st(c), c->closed_ty[ni].val;
    InferEnv ev = *ein;
    if (closed)
        ev.ty = ev.val = ev.len = 0u;
    const InferEnv *e = &ev;
    DagNode nd = c->slab->nodes[fr->nodes_off + ni];
    const uint32_t *ch = nd.child_cnt ? (c->slab->children + nd.child_off) : NULL;
    Val res = ZV, tmp = ZV;
    uint8_t op = nd.op, s1 = 0u, s2 = 0u, pv = op_prim_val(op);
    Level u1 = L0, u2 = L0;
#define EV(k) eval_ref(c, e->val, e->lvls, e->fid, ch[k])
#define CHK(k, t) check_le(c, e->len, infer_ref(c, e, ch[k]), (t))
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
            res = eval_node(c, 0u, il, nd.aux_a, c->slab->imports[nd.aux_a].type_root);
    } else if (op == OP_SORT)
        res = SORT(nd.aux, lvl_add(c, lvl_sw(c, nd.child_off, e->lvls), 1u));
    else if (op == OP_PI || op == OP_SIGMA || op == OP_LAM) {
        if (inf_sort(c, e, ch[0], -1, &s1, &u1)) {
            Val dv = EV(0), xv = NVAR(dv, e->len);
            InferEnv eb = {list_push(c, true, e->ty, dv), list_push(c, true, e->val, xv),
                           e->len + 1u, e->fid, e->lvls};
            if (op == OP_LAM) {
                (void)infer_ref(c, &eb, ch[1]);
                if (ctx_ok(c))
                    res = mk_cl_ast(c, V_PI, dv, CLO_LAM_COD, e->fid, ch[1], e->ty, e->val, e->lvls,
                                    dv);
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
        if (inf_ty_tag(c, e, ch[0], V_SIGMA, 604u, &tmp)) {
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
        if (inf_ty_tag(c, e, ch[0], V_IW, 606u, &tmp)) {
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
#undef EV
#undef CHK
#undef MOT
    if (closed && ctx_ok(c) && ein->fid == c->active_frame_id)
        c->closed_ty[ni] = (CacheEntry){1u, 0u, res};
    c->cur_node = saved;
    leave_st(c);
    return res;
}
#undef BX
#undef IW
#undef ZV
#undef VI
#undef W64
#undef L0
#undef BI
#undef MK_N3
#undef SORT
#undef S0
#undef REN
#undef MKIW
#undef NVAR
#undef IWPI
/* === PURE_MATH_CORE_END === */

/* Driver: EvalCtx, R-VM-SUMMARY, Zone-A TLV/Import/Item pipeline, Windows I/O, CCX, CLI */
static void eval_ctx_free(EvalCtx *c) {
    free(c->boxes);
    free(c->neuts);
    free(c->iws);
    free(c->vms);
    free(c->envs);
    free(c->spines);
    free(c->elvl);
    free(c->eterm);
    free(c->dyn_words);
    free(c->closed_ty);
    free(c->closed_vm);
}
static bool eval_ctx_reset(EvalCtx *c, uint32_t fid, uint32_t oi, bool is_imp) {
    c->owner_idx = oi;
    c->cur_node = c->nbe_steps = c->arena_slots = c->stack_depth = c->live_slice_words = 0u;
    c->boxes_len = c->neuts_len = c->iws_len = c->vms_len = c->elvl_len = c->eterm_len =
        c->dyn_words_len = 0u;
    c->is_import_check = is_imp;
    c->active_frame_id = fid;
    uint32_t nc = get_fr(c, fid)->node_count;
    if (!vec_grow((void **)&c->envs, &c->envs_cap, 1u, sizeof(EnvNode)) ||
        !vec_grow((void **)&c->spines, &c->spines_cap, 1u, sizeof(EnvNode)) ||
        !vec_grow((void **)&c->closed_ty, &c->closed_ty_cap, nc, sizeof(CacheEntry)) ||
        (!is_imp && !vec_grow((void **)&c->closed_vm, &c->closed_vm_cap, nc, sizeof(CacheEntry))))
        return set_err(&c->slab->err, PH_IO, 105u, 0u, 0u);
    safe_memset(&c->envs[0], 0, sizeof(EnvNode));
    safe_memset(&c->spines[0], 0, sizeof(EnvNode));
    c->envs_len = c->spines_len = 1u;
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
    for (uint32_t i = 0u; i < fr->node_count && ctx_ok(c); i++) {
        DagNode nd = c->slab->nodes[fr->nodes_off + i];
        if ((nd.op != OP_SILVM_STEP && nd.op != OP_SILVM_EXEC) || c->slab->mfv[fr->mfv_off + i])
            continue;
        if (!c->closed_vm[i].cached) {
            c->cur_node = i;
            (void)eval_node(c, 0u, idl, fid, i);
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
    InferEnv ie0 = {0u, 0u, 0u, fid, make_id_levels(c, fr->univ_arity)};
    Val tty = whnf(c, infer_node(c, &ie0, fr->type_root));
    if (!ctx_ok(c))
        return false;
    if (tty.tag != V_SORT)
        return ctx_err(c, PH_INFER, 602u);
    if (fr->has_body && !check_le(c, 0u, infer_node(c, &ie0, fr->body_root),
                                  eval_node(c, 0u, ie0.lvls, fid, fr->type_root)))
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
    uint32_t ec = memcmp(h, M, 8u)     ? 201u
                  : s->proto != 0x301u ? 202u
                  : rd_u32(h + 12)     ? 203u
                  : s->slab_caps       ? 204u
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
#ifdef SIV3_FAULT_INJECT
    if (s->fault_target && !s->fault_fired && strcmp(s->fault_target, "merkle") == 0) {
        s->fault_fired = true;
        s->merkle_root[0] ^= 1u;
    }
#endif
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
        if (kd > 1u || (kf >> 2) || ua > MAX_UNIV_ARITY || rd_u16(me + 6) || rd_u64(me + 8) ||
            rd_u64(me + 16) || (k ? (uint64_t)mo != pdag : mo != 0u) || !ml ||
            (uint64_t)mo + ml > (uint64_t)tlen[7] || !nc || nc > MAX_SLAB_NODES || tr >= nc ||
            br >= nc || !chk_zeros(me, 44u, 64u))
            return set_err(&s->err, PH_TLV, 310u, k, 0u);
        pdag = (uint64_t)mo + ml;
        tot_n += nc;
        s->items[k] =
            (DagFrame){nc, tr, br, 0u, 0u, 0u, mo, ml, ua, (uint8_t)kd, 1u, {0}, 0ULL, 0ULL};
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
            if (kd > 1u || ((uint32_t)kf & ~7u) || ua > MAX_UNIV_ARITY)
                ok = set_err(&s->err, PH_IMPORT, 401u, i, 0u);
            else if (rd_u64(ie + 32) || rd_u64(ie + 40))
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
                    *ifr = (DagFrame){nc, tr, br,          0u,          0u,  0u,   0u,
                                      0u, ua, (uint8_t)kd, (uint8_t)kd, {0}, 0ULL, 0ULL};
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
#ifdef SIV3_FAULT_INJECT
        if (s->fault_target && !s->fault_fired && strcmp(s->fault_target, "r0") == 0) {
            s->fault_fired = true;
            rk[0] ^= 1u;
        }
#endif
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
#ifdef SIV3_FAULT_INJECT
            if (s->fault_target && !s->fault_fired &&
                (strcmp(s->fault_target, "rk") == 0 || strcmp(s->fault_target, "rn") == 0)) {
                s->fault_fired = true;
                rk[0] ^= 1u;
            }
#endif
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
#ifdef SIV3_FAULT_INJECT
    const char *ft;
#endif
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
#ifdef SIV3_FAULT_INJECT
    j->slab.fault_target = j->ft;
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
        }
#ifdef SIV3_FAULT_INJECT
        else if (strcmp(argv[i], "--fault-inject") == 0 && i + 1 < argc)
            job->ft = argv[++i];
#endif
        else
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
