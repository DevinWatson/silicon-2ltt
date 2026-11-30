/* Standalone Binary `.slab` Statement Pretty-Printer & Two-Bucket Axiom Auditor (`siv3_pp.c`).
 *
 * Clean-sheet Round-3 Track 1 Foundational Audit Tool.
 * Reads Zone-A and optional Zone-B bytes directly from any `.slab` file (Module A `caps=0`
 * and Module B Cubical `caps=1`), pretty-prints every `KIND_DEF` and `KIND_CLAIM` (`KIND_THM`)
 * in deterministic Lean-like syntax, and emits an explicit Two-Bucket Axiom Audit:
 *   - Bucket 1: `primitive_silicon_axioms_used` (`0x52` OP_SILVM_EXEC & `0x53..0x70` all 30 OP_AX_*)
 *   - Bucket 2: `classical_axioms_used` (`axiom_mask` bits, explicit LEM params, plus
 *               `has_wordslice_in_claim_type`, `has_w64_in_claim_type`, `has_silvm_in_claim_type`)
 *
 * Strictly zero floats (`0` `_fltused`, `0` x86 FP instructions).
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MAX_ZONE_A_LEN = 33554432u,
    MIN_ZONE_A_LEN = 4096u,
    MAX_SLAB_NODES = 16777216u,
    MAX_ITEM_COUNT = 1048576u,
    MAX_TLV_COUNT = 64u,
    MAX_IMPORT_SIGS = 65536u,
    MAX_UNIV_ARITY = 64u,
    MAX_SLICE_WORDS = 2097152u,
    LEVEL_MAX = 65534u,
    MAX_DB_IDX = 65536u,
    MAX_ICTX_LEN = 32u,
    MAX_SYS_BRANCHES = 16u,
    DEFAULT_MAX_EXPR_CHARS = 4096u
};

/* Module A opcodes (0x01..0x70) */
enum {
    OP_VAR = 0x01,
    OP_CONST = 0x02,
    OP_SORT = 0x03,
    OP_PI = 0x04,
    OP_LAM = 0x05,
    OP_APP = 0x06,
    OP_SIGMA = 0x07,
    OP_PAIR = 0x08,
    OP_FST = 0x09,
    OP_SND = 0x0A,
    OP_LIFT = 0x0B,
    OP_LIFT_INTRO = 0x0C,
    OP_LIFT_LOWER = 0x0D,
    OP_EMPTY = 0x11,
    OP_EMPTY_REC = 0x12,
    OP_UNIT = 0x13,
    OP_TT = 0x14,
    OP_BOOL = 0x15,
    OP_FALSE = 0x16,
    OP_TRUE = 0x17,
    OP_BOOL_REC = 0x18,
    OP_NAT = 0x19,
    OP_ZERO = 0x1A,
    OP_SUCC = 0x1B,
    OP_NAT_REC = 0x1C,
    OP_IW = 0x20,
    OP_SUP = 0x21,
    OP_IW_REC = 0x22,
    OP_IDF = 0x28,
    OP_REFL_F = 0x29,
    OP_J_F = 0x2A,
    OP_EQS = 0x2B,
    OP_REFL_S = 0x2C,
    OP_J_S = 0x2D,
    OP_K_S = 0x2E,
    OP_WORD64 = 0x30,
    OP_W64_LIT = 0x31,
    OP_WORD_SLICE = 0x32,
    OP_WORD_SLICE_LIT = 0x33,
    OP_VM_STATE = 0x34,
    OP_MK_VM_STATE = 0x35,
    OP_VM_PC = 0x36,
    OP_VM_STATUS = 0x37,
    OP_VM_REG = 0x38,
    OP_VM_MEM = 0x39,
    OP_W64_ADD_LO = 0x3A,
    OP_W64_ADD_COUT = 0x3B,
    OP_W64_SUB_LO = 0x3C,
    OP_W64_SUB_BOUT = 0x3D,
    OP_W64_MUL_LO = 0x3E,
    OP_W64_MUL_HI = 0x3F,
    OP_W64_CLMUL_LO = 0x40,
    OP_W64_CLMUL_HI = 0x41,
    OP_W64_CLZ = 0x42,
    OP_W64_SHL = 0x43,
    OP_W64_SHR = 0x44,
    OP_W64_AND = 0x45,
    OP_W64_OR = 0x46,
    OP_W64_XOR = 0x47,
    OP_W64_CMOV = 0x48,
    OP_W64_EQ = 0x49,
    OP_W64_LT = 0x4A,
    OP_W64_BIT = 0x4B,
    OP_W64_BIN_REC = 0x4C,
    OP_SLICE_LEN = 0x4D,
    OP_SLICE_GET = 0x4E,
    OP_SLICE_SET = 0x4F,
    OP_SLICE_ZERO = 0x50,
    OP_SILVM_STEP = 0x51,
    OP_SILVM_EXEC = 0x52,
    OP_AX_FIRST = 0x53,
    OP_AX_LAST = 0x70
};

/* Module B opcodes (0x80..0xAD) */
enum {
    OP_I0 = 0x80,
    OP_I1 = 0x81,
    OP_IVAR = 0x82,
    OP_IMIN = 0x83,
    OP_IMAX = 0x84,
    OP_IREV = 0x85,
    OP_F0 = 0x86,
    OP_F1 = 0x87,
    OP_FEQ0 = 0x88,
    OP_FEQ1 = 0x89,
    OP_FAND = 0x8A,
    OP_FOR = 0x8B,
    OP_SYS = 0x8C,
    OP_PATH = 0x8D,
    OP_PLAM = 0x8E,
    OP_PAPP = 0x8F,
    OP_TRANSP = 0x90,
    OP_HCOMP = 0x91,
    OP_GLUE = 0x92,
    OP_GLUE_INTRO = 0x93,
    OP_UNGLUE = 0x94,
    OP_IDF_BOX = 0x95,
    OP_IDF_UNBOX = 0x96,
    OP_PUSHOUT = 0x98,
    OP_PO_INL = 0x99,
    OP_PO_INR = 0x9A,
    OP_PO_PUSH = 0x9B,
    OP_PO_REC = 0x9C,
    OP_SETQUOT = 0xA0,
    OP_QMK = 0xA1,
    OP_QEQ = 0xA2,
    OP_QTRUNC = 0xA3,
    OP_SETQUOT_REC = 0xA4,
    OP_PROPTRUNC = 0xA5,
    OP_TMK = 0xA6,
    OP_TSQUASH = 0xA7,
    OP_PROPTRUNC_REC = 0xA8,
    OP_IM = 0xA9,
    OP_IM_HEAD = 0xAA,
    OP_IM_TAIL = 0xAB,
    OP_IM_COREC = 0xAC,
    OP_IM_BISIM = 0xAD
};

static const uint8_t OP_ARITY_A[113] = {
    255, 0,   0, 0, 2, 2, 2,   2,   3,   1, 1, 1, 2,   1,   255, 255, 255, 0, 2, 0, 0, 0, 0,
    0,   4,   0, 0, 1, 4, 255, 255, 255, 8, 4, 3, 255, 255, 255, 255, 255, 3, 2, 6, 3, 2, 6,
    5,   255, 0, 0, 0, 0, 0,   19,  1,   1, 1, 1, 3,   3,   3,   3,   2,   2, 2, 2, 1, 2, 2,
    2,   2,   2, 3, 2, 2, 2,   4,   1,   2, 3, 1, 3,   4,   5,   5,   5,   1, 3, 3, 4, 5, 3,
    4,   1,   2, 3, 3, 3, 3,   3,   3,   1, 3, 2, 1,   3,   3,   3,   3,   2, 2, 2, 2};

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

static const char *const SILICON_AXIOM_NAMES[31] = {
    "OP_SILVM_EXEC",           /* 0x52 */
    "OP_AX_W64_BIN_REC_STEP_F",/* 0x53 */
    "OP_AX_W64_BIN_REC_STEP_S",/* 0x54 */
    "OP_AX_SILVM_EXEC_STEP",   /* 0x55 */
    "OP_AX_VM_STATE_ETA",      /* 0x56 */
    "OP_AX_W64_EXT",           /* 0x57 */
    "OP_AX_SLICE_LEN_SET",     /* 0x58 */
    "OP_AX_SLICE_GET_SET_EQ",  /* 0x59 */
    "OP_AX_SLICE_GET_SET_NE",  /* 0x5A */
    "OP_AX_SLICE_GET_OOB",     /* 0x5B */
    "OP_AX_SLICE_SET_OOB",     /* 0x5C */
    "OP_AX_SLICE_LEN_ZERO",    /* 0x5D */
    "OP_AX_SLICE_GET_ZERO",    /* 0x5E */
    "OP_AX_W64_AND_BIT",       /* 0x5F */
    "OP_AX_W64_OR_BIT",        /* 0x60 */
    "OP_AX_W64_XOR_BIT",       /* 0x61 */
    "OP_AX_W64_SHL_BIT",       /* 0x62 */
    "OP_AX_W64_SHR_BIT",       /* 0x63 */
    "OP_AX_W64_CMOV_SPEC",     /* 0x64 */
    "OP_AX_W64_EQ_REFL",       /* 0x65 */
    "OP_AX_W64_EQ_SOUND",      /* 0x66 */
    "OP_AX_W64_LT_SPEC",       /* 0x67 */
    "OP_AX_W64_CLZ_SPEC",      /* 0x68 */
    "OP_AX_W64_ADD_LO_SPEC",   /* 0x69 */
    "OP_AX_W64_ADD_COUT_SPEC", /* 0x6A */
    "OP_AX_W64_SUB_LO_SPEC",   /* 0x6B */
    "OP_AX_W64_SUB_BOUT_SPEC", /* 0x6C */
    "OP_AX_W64_MUL_LO_SPEC",   /* 0x6D */
    "OP_AX_W64_MUL_HI_SPEC",   /* 0x6E */
    "OP_AX_W64_CLMUL_LO_SPEC", /* 0x6F */
    "OP_AX_W64_CLMUL_HI_SPEC"  /* 0x70 */
};

static uint8_t op_arity(uint8_t op) {
    if (op <= 0x70u)
        return OP_ARITY_A[op];
    if (op >= 0x80u && op <= 0xADu)
        return OP_ARITY_B[op - 0x80u];
    return 255u;
}

static bool is_term_bind_slot(uint8_t op, uint32_t c) {
    return (op == OP_PI || op == OP_LAM || op == OP_SIGMA) && c == 1u;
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

static void safe_memcpy(void *d, const void *s, size_t n) {
    if (n)
        memcpy(d, s, n);
}

/* Official Pure-Integer BLAKE3-256 */
static const uint32_t B3_IV[8] = {0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
                                  0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u};
static const uint8_t B3_PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
static const uint8_t B3_G[8][4] = {{0, 4, 8, 12},  {1, 5, 9, 13},  {2, 6, 10, 14}, {3, 7, 11, 15},
                                   {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13},  {3, 4, 9, 14}};

static uint32_t b3_rotr(uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); }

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
            s[d] = b3_rotr(s[d] ^ s[a], 16u);
            s[c] += s[d];
            s[b] = b3_rotr(s[b] ^ s[c], 12u);
            s[a] += s[b] + m[i * 2u + 1u];
            s[d] = b3_rotr(s[d] ^ s[a], 8u);
            s[c] += s[d];
            s[b] = b3_rotr(s[b] ^ s[c], 7u);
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
    memset(h, 0, sizeof(*h));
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

static void b3_hash(const uint8_t *in, size_t len, uint8_t out[32]) {
    B3Hasher h;
    b3_init_w(&h, B3_IV, 0u);
    b3_update(&h, in, len);
    b3_final(&h, out);
}

static void b3_init_k(B3Hasher *h, const uint8_t k[32], uint8_t fl) {
    uint32_t kw[8];
    for (uint32_t i = 0u; i < 8u; i++)
        kw[i] = rd_u32(k + (size_t)i * 4u);
    b3_init_w(h, kw, fl);
}

static void b3_derive(const char *ctx, size_t cl, const uint8_t *in, size_t len, uint8_t out[32]) {
    B3Hasher ch, h;
    uint8_t ck[32];
    b3_init_w(&ch, B3_IV, 32u);
    b3_update(&ch, (const uint8_t *)ctx, cl);
    b3_final(&ch, ck);
    b3_init_k(&h, ck, 64u);
    b3_update(&h, in, len);
    b3_final(&h, out);
}

static void b3_keyed_init(B3Hasher *h, const uint8_t k[32]) { b3_init_k(h, k, 16u); }

static void hex_encode(const uint8_t *src, size_t n, char *dst) {
    static const char HX[16] = "0123456789abcdef";
    for (size_t i = 0u; i < n; i++) {
        dst[i * 2u] = HX[src[i] >> 4];
        dst[i * 2u + 1u] = HX[src[i] & 0xFu];
    }
    dst[n * 2u] = '\0';
}

/* Dynamic growable vector & string buffer */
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
    char *data;
    size_t len;
    size_t cap;
    size_t limit; /* 0 = unlimited */
    bool truncated;
} StrBuf;

static void sb_init(StrBuf *sb, size_t limit) {
    sb->data = NULL;
    sb->len = 0u;
    sb->cap = 0u;
    sb->limit = limit;
    sb->truncated = false;
}

static void sb_free(StrBuf *sb) {
    free(sb->data);
    sb->data = NULL;
    sb->len = 0u;
    sb->cap = 0u;
}

static bool sb_reserve(StrBuf *sb, size_t extra) {
    size_t need = sb->len + extra + 32u;
    if (need <= sb->cap)
        return true;
    size_t nc = sb->cap ? sb->cap : 256u;
    while (nc < need)
        nc *= 2u;
    char *np = (char *)realloc(sb->data, nc);
    if (!np)
        return false;
    sb->data = np;
    sb->cap = nc;
    return true;
}

static void sb_append_n(StrBuf *sb, const char *s, size_t n) {
    if (sb->truncated)
        return;
    if (sb->limit > 0u && sb->len + n > sb->limit) {
        size_t take = sb->limit > sb->len ? (sb->limit - sb->len) : 0u;
        if (take > 0u && sb_reserve(sb, take + 16u)) {
            safe_memcpy(sb->data + sb->len, s, take);
            sb->len += take;
        }
        const char *tr = "...<truncated>";
        size_t trl = strlen(tr);
        if (sb_reserve(sb, trl + 1u)) {
            safe_memcpy(sb->data + sb->len, tr, trl);
            sb->len += trl;
            sb->data[sb->len] = '\0';
        }
        sb->truncated = true;
        return;
    }
    if (!sb_reserve(sb, n + 1u))
        return;
    safe_memcpy(sb->data + sb->len, s, n);
    sb->len += n;
    sb->data[sb->len] = '\0';
}

static void sb_puts(StrBuf *sb, const char *s) { sb_append_n(sb, s, strlen(s)); }
static void sb_putc(StrBuf *sb, char c) { sb_append_n(sb, &c, 1u); }

static void sb_put_u64(StrBuf *sb, uint64_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%llu", (unsigned long long)v);
    if (n > 0)
        sb_append_n(sb, tmp, (size_t)n);
}

static void sb_put_hex64(StrBuf *sb, uint64_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "0x%llx", (unsigned long long)v);
    if (n > 0)
        sb_append_n(sb, tmp, (size_t)n);
}

/* Parsed Slab Structures */
typedef struct {
    uint16_t param, pad;
    uint32_t off;
} LevelTerm;

typedef struct {
    uint32_t c_eff, terms_off;
    uint16_t k, pad;
} Level;

typedef struct {
    uint8_t op, aux;
    uint16_t child_cnt;
    uint32_t child_off, aux_a, aux_b;
    uint64_t lit_u64;
} DagNode;

typedef struct {
    uint32_t node_count, type_root, body_root, nodes_off, rank;
    uint16_t univ_arity, kind_flags;
    uint8_t kind, has_body, cid[32];
    uint64_t caps, axiom_mask;
} DagFrame;

typedef struct {
    uint16_t tag;
    uint32_t off, len;
} ZoneBTlv;

typedef struct {
    uint8_t *raw;
    size_t file_len;
    uint32_t zone_a_len, proto, flags, item_count, import_count, arena_word_count;
    uint16_t tlv_count;
    uint64_t slab_caps;
    uint8_t merkle_root[32], k_node[32];
    const uint8_t *word_slice_bytes;
    DagFrame *imports, *items;
    uint32_t *children;
    DagNode *nodes;
    Level *levels;
    LevelTerm *lterms;
    uint32_t nodes_len, nodes_cap, children_len, children_cap;
    uint32_t levels_len, levels_cap, lterms_len, lterms_cap;
    bool has_zone_b;
    uint32_t zone_b_len, zone_b_tlv_count;
    bool zone_b_merkle_ok;
    ZoneBTlv zone_b_tlvs[64];
} Slab;

static bool dec_uleb(const uint8_t *b, uint32_t *pos, uint32_t end, uint32_t *out) {
    uint32_t v = 0u;
    for (uint32_t i = 0u; i < 5u; i++) {
        if (*pos >= end)
            return false;
        uint8_t c = b[(*pos)++];
        if (i == 4u && (c & 0xF0u))
            return false;
        v |= ((uint32_t)(c & 0x7Fu) << (i * 7u));
        if (!(c & 0x80u)) {
            if (i > 0u && c == 0u)
                return false;
            *out = v;
            return true;
        }
    }
    return false;
}

static bool dec_level(Slab *s, const uint8_t *b, uint32_t *pos, uint32_t end, uint16_t ua,
                      uint32_t *out_idx) {
    uint32_t ce = 0u, k = 0u;
    if (!dec_uleb(b, pos, end, &ce) || !dec_uleb(b, pos, end, &k))
        return false;
    if (ce >= 65535u || k > (uint32_t)ua || k > MAX_UNIV_ARITY)
        return false;
    uint32_t toff = s->lterms_len, lidx = s->levels_len;
    if (!vec_grow((void **)&s->lterms, &s->lterms_cap, toff + k, sizeof(LevelTerm)) ||
        !vec_grow((void **)&s->levels, &s->levels_cap, lidx + 1u, sizeof(Level)))
        return false;
    uint32_t prev_p = 0u, max_o = 0u;
    for (uint32_t j = 0u; j < k; j++) {
        uint32_t p = 0u, o = 0u;
        if (!dec_uleb(b, pos, end, &p) || !dec_uleb(b, pos, end, &o))
            return false;
        if (p >= (uint32_t)ua || o >= 65535u || (j > 0u && p <= prev_p))
            return false;
        prev_p = p;
        if (o > max_o)
            max_o = o;
        s->lterms[toff + j] = (LevelTerm){(uint16_t)p, 0u, o};
    }
    if (k > 0u && ce != 0u && ce <= max_o)
        return false;
    s->lterms_len = toff + k;
    s->levels[lidx] = (Level){ce, toff, (uint16_t)k, 0u};
    s->levels_len = lidx + 1u;
    *out_idx = lidx;
    return true;
}

static bool dec_frame_nodes(Slab *s, const uint8_t *b, uint32_t pos, uint32_t end, uint32_t ncnt,
                            uint16_t ua, uint32_t max_imp, uint32_t *out_nodes_off) {
    uint32_t noff = s->nodes_len;
    if (!vec_grow((void **)&s->nodes, &s->nodes_cap, noff + ncnt, sizeof(DagNode)))
        return false;
    s->nodes_len = noff + ncnt;
    for (uint32_t i = 0u; i < ncnt; i++) {
        if (pos >= end)
            return false;
        uint8_t op = b[pos++];
        uint8_t ar = op_arity(op);
        if (ar == 255u)
            return false;
        DagNode nd;
        memset(&nd, 0, sizeof(nd));
        nd.op = op;
        uint32_t child_cnt = (uint32_t)ar;

        if (op == OP_VAR) {
            if (!dec_uleb(b, &pos, end, &nd.aux_a) || nd.aux_a >= MAX_DB_IDX)
                return false;
        } else if (op == OP_CONST) {
            uint32_t imp_idx = 0u, lc = 0u;
            if (!dec_uleb(b, &pos, end, &imp_idx) || !dec_uleb(b, &pos, end, &lc))
                return false;
            if (imp_idx >= max_imp || lc > MAX_UNIV_ARITY)
                return false;
            uint32_t lstart = s->levels_len;
            for (uint32_t j = 0u; j < lc; j++) {
                uint32_t li = 0u;
                if (!dec_level(s, b, &pos, end, ua, &li))
                    return false;
            }
            nd.aux_a = imp_idx;
            nd.aux_b = lstart;
            nd.aux = (uint8_t)lc;
        } else if (op == OP_SORT) {
            if (pos >= end)
                return false;
            nd.aux = b[pos++];
            if (nd.aux > 1u)
                return false;
            if (!dec_level(s, b, &pos, end, ua, &nd.aux_a))
                return false;
        } else if (op == OP_LIFT || op == OP_LIFT_INTRO) {
            if (!dec_level(s, b, &pos, end, ua, &nd.aux_a) ||
                !dec_level(s, b, &pos, end, ua, &nd.aux_b))
                return false;
        } else if (op == OP_IW) {
            if (pos >= end)
                return false;
            nd.aux = b[pos++];
            if (nd.aux > 1u)
                return false;
        } else if (op == OP_W64_LIT) {
            if (pos + 8u > end)
                return false;
            nd.lit_u64 = rd_u64(b + pos);
            pos += 8u;
        } else if (op == OP_WORD_SLICE_LIT) {
            if (!dec_uleb(b, &pos, end, &nd.aux_a) || !dec_uleb(b, &pos, end, &nd.aux_b))
                return false;
            if (nd.aux_b > MAX_SLICE_WORDS ||
                (uint64_t)nd.aux_a + (uint64_t)nd.aux_b > (uint64_t)s->arena_word_count)
                return false;
        } else if (op == OP_VM_REG) {
            if (pos >= end)
                return false;
            nd.aux = b[pos++];
            if (nd.aux >= 16u)
                return false;
        } else if (op == OP_IVAR) {
            if (!dec_uleb(b, &pos, end, &nd.aux_a) || nd.aux_a >= MAX_ICTX_LEN)
                return false;
        } else if (op == OP_SYS) {
            if (pos >= end)
                return false;
            uint8_t bc = b[pos++];
            if (bc > MAX_SYS_BRANCHES)
                return false;
            nd.aux = bc;
            child_cnt = 1u + 2u * (uint32_t)bc;
        }

        nd.child_cnt = (uint16_t)child_cnt;
        nd.child_off = s->children_len;
        if (!vec_grow((void **)&s->children, &s->children_cap, s->children_len + child_cnt,
                      sizeof(uint32_t)))
            return false;
        for (uint32_t c = 0u; c < child_cnt; c++) {
            uint32_t ref = 0u;
            if (!dec_uleb(b, &pos, end, &ref))
                return false;
            uint32_t tag = ref & 3u, val = ref >> 2;
            if (tag == 0u && val >= i)
                return false;
            if (tag == 1u && val >= max_imp)
                return false;
            if (tag == 2u)
                return false;
            if (tag == 3u) {
                bool is_prim = (val >= 1u && val <= 11u);
                bool is_var = (val >= 256u && val < 256u + MAX_DB_IDX);
                if (!is_prim && !is_var)
                    return false;
            }
            s->children[s->children_len++] = ref;
        }
        s->nodes[noff + i] = nd;
    }
    if (pos != end)
        return false;
    *out_nodes_off = noff;
    return true;
}

static void enc_level_hash(const Slab *s, uint32_t lidx, B3Hasher *h) {
    const Level *lv = &s->levels[lidx];
    uint8_t buf[6];
    wr_u32(buf, lv->c_eff);
    wr_u16(buf + 4, lv->k);
    b3_update(h, buf, 6u);
    for (uint32_t i = 0u; i < lv->k; i++) {
        const LevelTerm *lt = &s->lterms[lv->terms_off + i];
        wr_u16(buf, lt->param);
        wr_u32(buf + 2, lt->off);
        b3_update(h, buf, 6u);
    }
}

static void hash_term_ref(const Slab *s, uint32_t ref, const uint8_t *local_hashes,
                          uint8_t out[32]) {
    uint32_t tag = ref & 3u, val = ref >> 2;
    if (tag == 0u) {
        safe_memcpy(out, local_hashes + (size_t)val * 32u, 32u);
        return;
    }
    B3Hasher h;
    b3_keyed_init(&h, s->k_node);
    if (tag == 1u) {
        uint8_t hdr[35];
        hdr[0] = OP_CONST;
        safe_memcpy(hdr + 1, s->imports[val].cid, 32u);
        hdr[33] = 0u;
        hdr[34] = 0u;
        b3_update(&h, hdr, 35u);
    } else {
        if (val >= 1u && val <= 11u) {
            uint8_t op = PRIM_OP[val];
            b3_update(&h, &op, 1u);
        } else {
            uint8_t buf[5];
            buf[0] = OP_VAR;
            wr_u32(buf + 1, val - 256u);
            b3_update(&h, buf, 5u);
        }
    }
    b3_final(&h, out);
}

static bool compute_frame_cid(const Slab *s, DagFrame *fr) {
    uint8_t *hs = (uint8_t *)malloc((size_t)fr->node_count * 32u);
    if (!hs)
        return false;
    for (uint32_t i = 0u; i < fr->node_count; i++) {
        const DagNode *nd = &s->nodes[fr->nodes_off + i];
        B3Hasher h;
        b3_keyed_init(&h, s->k_node);
        b3_update(&h, &nd->op, 1u);
        if (nd->op == OP_VAR || nd->op == OP_IVAR) {
            uint8_t b[4];
            wr_u32(b, nd->aux_a);
            b3_update(&h, b, 4u);
        } else if (nd->op == OP_CONST) {
            b3_update(&h, s->imports[nd->aux_a].cid, 32u);
            uint8_t ab[2];
            wr_u16(ab, (uint16_t)nd->aux);
            b3_update(&h, ab, 2u);
            for (uint32_t j = 0u; j < nd->aux; j++)
                enc_level_hash(s, nd->aux_b + j, &h);
        } else if (nd->op == OP_SORT) {
            b3_update(&h, &nd->aux, 1u);
            enc_level_hash(s, nd->aux_a, &h);
        } else if (nd->op == OP_LIFT || nd->op == OP_LIFT_INTRO) {
            enc_level_hash(s, nd->aux_a, &h);
            enc_level_hash(s, nd->aux_b, &h);
        } else if (nd->op == OP_IW || nd->op == OP_VM_REG || nd->op == OP_SYS) {
            b3_update(&h, &nd->aux, 1u);
        } else if (nd->op == OP_W64_LIT) {
            uint8_t b[8];
            wr_u64(b, nd->lit_u64);
            b3_update(&h, b, 8u);
        } else if (nd->op == OP_WORD_SLICE_LIT) {
            uint8_t b[4];
            wr_u32(b, nd->aux_b);
            b3_update(&h, b, 4u);
            if (nd->aux_b > 0u) {
                b3_update(&h, s->word_slice_bytes + (size_t)nd->aux_a * 8u,
                          (size_t)nd->aux_b * 8u);
            }
        }
        for (uint32_t c = 0u; c < nd->child_cnt; c++) {
            uint8_t ch[32];
            hash_term_ref(s, s->children[nd->child_off + c], hs, ch);
            b3_update(&h, ch, 32u);
        }
        b3_final(&h, hs + (size_t)i * 32u);
    }

    if (fr->kind == 0u) {
        uint8_t pre[50];
        wr_u64(pre, fr->caps);
        wr_u64(pre + 8, fr->axiom_mask);
        wr_u16(pre + 16, fr->univ_arity);
        safe_memcpy(pre + 18, hs + (size_t)fr->type_root * 32u, 32u);
        b3_derive("SLIR3:THM", 9u, pre, 50u, fr->cid);
    } else {
        uint8_t pre[82];
        wr_u64(pre, fr->caps);
        wr_u64(pre + 8, fr->axiom_mask);
        wr_u16(pre + 16, fr->univ_arity);
        safe_memcpy(pre + 18, hs + (size_t)fr->type_root * 32u, 32u);
        safe_memcpy(pre + 50, hs + (size_t)fr->body_root * 32u, 32u);
        b3_derive("SLIR3:DEF", 9u, pre, 82u, fr->cid);
    }
    free(hs);
    return true;
}

static bool load_slab(const char *path, Slab *s, char *err_buf, size_t err_cap) {
    memset(s, 0, sizeof(*s));
    FILE *f = fopen(path, "rb");
    if (!f) {
        snprintf(err_buf, err_cap, "failed to open file: %s", path);
        return false;
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        fclose(f);
        snprintf(err_buf, err_cap, "fseek failed");
        return false;
    }
    long fl = ftell(f);
    if (fl < 64) {
        fclose(f);
        snprintf(err_buf, err_cap, "file too small (< 64 bytes)");
        return false;
    }
    rewind(f);
    s->file_len = (size_t)fl;
    s->raw = (uint8_t *)malloc(s->file_len);
    if (!s->raw) {
        fclose(f);
        snprintf(err_buf, err_cap, "oom reading file");
        return false;
    }
    if (fread(s->raw, 1u, s->file_len, f) != s->file_len) {
        fclose(f);
        snprintf(err_buf, err_cap, "short read");
        return false;
    }
    fclose(f);

    static const uint8_t MAGIC_A[8] = {0x53, 0x4C, 0x41, 0x42, 0x03, 0x01, 0x00, 0x00};
    if (memcmp(s->raw, MAGIC_A, 8u) != 0) {
        snprintf(err_buf, err_cap, "bad Zone-A magic");
        return false;
    }
    s->proto = rd_u32(s->raw + 8);
    s->flags = rd_u32(s->raw + 12);
    s->slab_caps = rd_u64(s->raw + 16);
    s->zone_a_len = rd_u32(s->raw + 24);
    s->item_count = rd_u32(s->raw + 28);
    s->tlv_count = rd_u16(s->raw + 32);
    if (s->proto != 0x00000301u || s->zone_a_len < MIN_ZONE_A_LEN ||
        s->zone_a_len > MAX_ZONE_A_LEN || (size_t)s->zone_a_len > s->file_len ||
        s->item_count == 0u || s->item_count > MAX_ITEM_COUNT ||
        s->tlv_count == 0u || s->tlv_count > MAX_TLV_COUNT) {
        snprintf(err_buf, err_cap, "invalid Zone-A header fields");
        return false;
    }

    b3_derive("SLIR3:SLAB", 10u, s->raw, s->zone_a_len, s->merkle_root);
    b3_derive("SLIR3:NODE", 10u, (const uint8_t *)"", 0u, s->k_node);

    uint32_t tlv_off[8] = {0}, tlv_len[8] = {0};
    bool tlv_has[8] = {false};
    if (64u + 16u * (uint32_t)s->tlv_count > s->zone_a_len) {
        snprintf(err_buf, err_cap, "TLV directory OOB");
        return false;
    }
    for (uint32_t i = 0u; i < (uint32_t)s->tlv_count; i++) {
        const uint8_t *e = s->raw + 64u + 16u * i;
        uint16_t tag = rd_u16(e);
        uint32_t off = rd_u32(e + 4);
        uint32_t len = rd_u32(e + 8);
        if (tag < 1u || tag > 7u || (uint64_t)off + (uint64_t)len > (uint64_t)s->zone_a_len) {
            snprintf(err_buf, err_cap, "invalid Zone-A TLV tag/bounds");
            return false;
        }
        tlv_has[tag] = true;
        tlv_off[tag] = off;
        tlv_len[tag] = len;
    }
    if (!tlv_has[6] || !tlv_has[7]) {
        snprintf(err_buf, err_cap, "missing ITEM_TABLE or ITEM_DAG_ARENA");
        return false;
    }

    if (tlv_has[5]) {
        if ((tlv_len[5] & 7u) != 0u) {
            snprintf(err_buf, err_cap, "WORD_SLICES not 8-byte aligned");
            return false;
        }
        s->word_slice_bytes = s->raw + tlv_off[5];
        s->arena_word_count = tlv_len[5] / 8u;
    }

    if (tlv_has[1]) {
        if (tlv_len[1] < 8u) {
            snprintf(err_buf, err_cap, "IMPORT_SIGS too short");
            return false;
        }
        s->import_count = rd_u32(s->raw + tlv_off[1]);
        if (s->import_count > MAX_IMPORT_SIGS || tlv_len[1] != 8u + 64u * s->import_count) {
            snprintf(err_buf, err_cap, "IMPORT_SIGS length mismatch");
            return false;
        }
        if (s->import_count > 0u) {
            if (!tlv_has[4]) {
                snprintf(err_buf, err_cap, "missing IMPORT_AST_ARENA");
                return false;
            }
            s->imports = (DagFrame *)calloc(s->import_count, sizeof(DagFrame));
            if (!s->imports) {
                snprintf(err_buf, err_cap, "oom imports");
                return false;
            }
            for (uint32_t i = 0u; i < s->import_count; i++) {
                const uint8_t *e = s->raw + tlv_off[1] + 8u + 64u * i;
                DagFrame *im = &s->imports[i];
                safe_memcpy(im->cid, e, 32u);
                im->caps = rd_u64(e + 32);
                im->axiom_mask = rd_u64(e + 40);
                im->rank = rd_u32(e + 48);
                im->univ_arity = rd_u16(e + 52);
                im->kind_flags = rd_u16(e + 54);
                im->kind = (uint8_t)(im->kind_flags & 3u);
                im->has_body = (im->kind == 1u) ? 1u : 0u;
                uint32_t aoff = rd_u32(e + 56);
                uint32_t alen = rd_u32(e + 60);
                if ((uint64_t)aoff + (uint64_t)alen > (uint64_t)tlv_len[4] || alen < 8u) {
                    snprintf(err_buf, err_cap, "import %u slice OOB", i);
                    return false;
                }
                const uint8_t *sl = s->raw + tlv_off[4] + aoff;
                im->node_count = rd_u32(sl);
                im->type_root = rd_u32(sl + 4);
                uint32_t hdr_sz = 8u;
                if (im->has_body) {
                    if (alen < 12u) {
                        snprintf(err_buf, err_cap, "import %u DEF slice truncated", i);
                        return false;
                    }
                    im->body_root = rd_u32(sl + 8);
                    hdr_sz = 12u;
                }
                if (!dec_frame_nodes(s, sl, hdr_sz, alen, im->node_count, im->univ_arity, i,
                                     &im->nodes_off)) {
                    snprintf(err_buf, err_cap, "import %u DAG decode error", i);
                    return false;
                }
            }
        }
    }

    if (tlv_len[6] != 64u * s->item_count) {
        snprintf(err_buf, err_cap, "ITEM_TABLE length mismatch");
        return false;
    }
    s->items = (DagFrame *)calloc(s->item_count, sizeof(DagFrame));
    if (!s->items) {
        snprintf(err_buf, err_cap, "oom items");
        return false;
    }
    for (uint32_t k = 0u; k < s->item_count; k++) {
        const uint8_t *e = s->raw + tlv_off[6] + 64u * k;
        DagFrame *m = &s->items[k];
        m->kind_flags = (uint16_t)(rd_u32(e) & 0xFFFFu);
        m->kind = (uint8_t)(m->kind_flags & 3u);
        m->has_body = 1u;
        m->univ_arity = rd_u16(e + 4);
        m->caps = rd_u64(e + 8);
        m->axiom_mask = rd_u64(e + 16);
        uint32_t doff = rd_u32(e + 24);
        uint32_t dlen = rd_u32(e + 28);
        m->node_count = rd_u32(e + 32);
        m->type_root = rd_u32(e + 36);
        m->body_root = rd_u32(e + 40);
        if ((uint64_t)doff + (uint64_t)dlen > (uint64_t)tlv_len[7]) {
            snprintf(err_buf, err_cap, "item %u DAG slice OOB", k);
            return false;
        }
        const uint8_t *sl = s->raw + tlv_off[7] + doff;
        if (!dec_frame_nodes(s, sl, 0u, dlen, m->node_count, m->univ_arity, s->import_count,
                             &m->nodes_off)) {
            snprintf(err_buf, err_cap, "item %u DAG decode error", k);
            return false;
        }
        if (!compute_frame_cid(s, m)) {
            snprintf(err_buf, err_cap, "item %u CID computation failed", k);
            return false;
        }
    }

    /* Optional Zone B */
    if (s->file_len >= (size_t)s->zone_a_len + 64u &&
        memcmp(s->raw + s->zone_a_len, "SZB3", 4u) == 0) {
        const uint8_t *zb = s->raw + s->zone_a_len;
        size_t zb_avail = s->file_len - (size_t)s->zone_a_len;
        uint32_t zbl = rd_u32(zb + 4);
        uint32_t ztc = rd_u32(zb + 8);
        if (zbl >= 64u && (size_t)zbl <= zb_avail && ztc <= 64u &&
            64u + 16u * ztc <= zbl) {
            s->has_zone_b = true;
            s->zone_b_len = zbl;
            s->zone_b_tlv_count = ztc;
            s->zone_b_merkle_ok = (memcmp(zb + 16, s->merkle_root, 32u) == 0);
            for (uint32_t i = 0u; i < ztc; i++) {
                const uint8_t *te = zb + 64u + 16u * i;
                s->zone_b_tlvs[i].tag = rd_u16(te);
                s->zone_b_tlvs[i].off = rd_u32(te + 4);
                s->zone_b_tlvs[i].len = rd_u32(te + 8);
            }
        }
    }
    return true;
}

static void free_slab(Slab *s) {
    free(s->raw);
    free(s->imports);
    free(s->items);
    free(s->children);
    free(s->nodes);
    free(s->levels);
    free(s->lterms);
}

/* -------------------------------------------------------------------------
 * Two-Bucket Transitive Reachability & Axiom / Encoding Auditor
 * ------------------------------------------------------------------------- */

enum {
    LEM_NONE = 0u,
    LEM_HPROP = 1u,
    LEM_TYPE_LEVEL = 2u
};

static const char *lem_strength_str(uint8_t s) {
    if (s == LEM_HPROP)
        return "hprop";
    if (s == LEM_TYPE_LEVEL)
        return "type_level";
    return "none";
}

typedef struct {
    uint32_t op_counts[256];
    uint64_t effective_axiom_mask;
    uint64_t effective_caps;
    uint32_t reachable_imports;
    uint32_t silvm_step_uses;
    uint32_t cubical_op_uses;
    bool has_wordslice;
    bool has_w64;
    bool has_silvm;
    bool has_cubical;
    bool has_explicit_lem_param;
    uint8_t lem_strength;
} AuditStats;

static void record_opcode_in_stats(AuditStats *st, uint8_t op) {
    st->op_counts[op]++;
    if (op == OP_WORD_SLICE || op == OP_WORD_SLICE_LIT || op == OP_SLICE_LEN ||
        op == OP_SLICE_GET || op == OP_SLICE_SET || op == OP_SLICE_ZERO) {
        st->has_wordslice = true;
    }
    if (op == OP_WORD64 || op == OP_W64_LIT || (op >= OP_W64_ADD_LO && op <= OP_W64_BIN_REC)) {
        st->has_w64 = true;
    }
    if ((op >= OP_VM_STATE && op <= OP_VM_MEM) || op == OP_SILVM_STEP || op == OP_SILVM_EXEC) {
        st->has_silvm = true;
    }
    if (op == OP_SILVM_STEP)
        st->silvm_step_uses++;
    if (op >= 0x80u && op <= 0xADu) {
        st->has_cubical = true;
        st->cubical_op_uses++;
    }
}

static void walk_frame_audit(const Slab *s, const DagFrame *fr, uint32_t r0, bool has_r1,
                             uint32_t r1, bool *vis_imp, AuditStats *st);

static void visit_import_audit(const Slab *s, uint32_t imp_idx, bool *vis_imp, AuditStats *st) {
    if (imp_idx >= s->import_count || vis_imp[imp_idx])
        return;
    vis_imp[imp_idx] = true;
    const DagFrame *im = &s->imports[imp_idx];
    st->reachable_imports++;
    st->effective_axiom_mask |= im->axiom_mask;
    st->effective_caps |= im->caps;
    walk_frame_audit(s, im, im->type_root, im->has_body != 0u, im->body_root, vis_imp, st);
}

static void walk_frame_audit(const Slab *s, const DagFrame *fr, uint32_t r0, bool has_r1,
                             uint32_t r1, bool *vis_imp, AuditStats *st) {
    uint8_t *vis = (uint8_t *)calloc(fr->node_count, 1u);
    uint32_t *stk = (uint32_t *)malloc((size_t)fr->node_count * sizeof(uint32_t));
    if (!vis || !stk) {
        free(vis);
        free(stk);
        return;
    }
    uint32_t sp = 0u;
    if (r0 < fr->node_count) {
        vis[r0] = 1u;
        stk[sp++] = r0;
    }
    if (has_r1 && r1 < fr->node_count && !vis[r1]) {
        vis[r1] = 1u;
        stk[sp++] = r1;
    }
    while (sp > 0u) {
        uint32_t ni = stk[--sp];
        const DagNode *nd = &s->nodes[fr->nodes_off + ni];
        record_opcode_in_stats(st, nd->op);
        if (nd->op == OP_CONST)
            visit_import_audit(s, nd->aux_a, vis_imp, st);
        for (uint32_t c = 0u; c < nd->child_cnt; c++) {
            uint32_t ref = s->children[nd->child_off + c];
            uint32_t tag = ref & 3u, val = ref >> 2;
            if (tag == 0u) {
                if (val < fr->node_count && !vis[val]) {
                    vis[val] = 1u;
                    stk[sp++] = val;
                }
            } else if (tag == 1u) {
                visit_import_audit(s, val, vis_imp, st);
            } else if (tag == 3u) {
                if (val >= 1u && val <= 11u)
                    record_opcode_in_stats(st, PRIM_OP[val]);
            }
        }
    }
    free(vis);
    free(stk);
}

/* Syntactic detector for explicit LEM parameter `(P : Sort(F, 0)) -> Or P (Not P)`
 * where `Or P (Not P)` is `Sigma (tag : Bool), Bool.rec _ P (P -> Empty) tag` (or direct DEF head). */
static bool resolve_ref_node(const Slab *s, const DagFrame *fr, uint32_t ref,
                             const DagFrame **out_fr, const DagNode **out_nd, uint32_t depth) {
    if (depth > 16u)
        return false;
    uint32_t tag = ref & 3u, val = ref >> 2;
    if (tag == 0u && val < fr->node_count) {
        const DagNode *nd = &s->nodes[fr->nodes_off + val];
        if (nd->op == OP_CONST && nd->aux == 0u && nd->aux_a < s->import_count &&
            s->imports[nd->aux_a].has_body) {
            const DagFrame *im = &s->imports[nd->aux_a];
            return resolve_ref_node(s, im, (im->body_root << 2) | 0u, out_fr, out_nd, depth + 1u);
        }
        *out_fr = fr;
        *out_nd = nd;
        return true;
    }
    if (tag == 1u && val < s->import_count && s->imports[val].has_body) {
        const DagFrame *im = &s->imports[val];
        return resolve_ref_node(s, im, (im->body_root << 2) | 0u, out_fr, out_nd, depth + 1u);
    }
    return false;
}

static bool ref_is_var(const Slab *s, const DagFrame *fr, uint32_t ref, uint32_t db) {
    uint32_t tag = ref & 3u, val = ref >> 2;
    if (tag == 3u && val == 256u + db)
        return true;
    if (tag == 0u && val < fr->node_count) {
        const DagNode *nd = &s->nodes[fr->nodes_off + val];
        return nd->op == OP_VAR && nd->aux_a == db;
    }
    return false;
}

static bool ref_is_prim(const Slab *s, const DagFrame *fr, uint32_t ref, uint8_t op) {
    uint32_t tag = ref & 3u, val = ref >> 2;
    if (tag == 3u && val >= 1u && val <= 11u)
        return PRIM_OP[val] == op;
    if (tag == 0u && val < fr->node_count)
        return s->nodes[fr->nodes_off + val].op == op;
    return false;
}

static bool is_not_of_var(const Slab *s, const DagFrame *fr, uint32_t ref, uint32_t db) {
    const DagFrame *f2 = NULL;
    const DagNode *n2 = NULL;
    if (!resolve_ref_node(s, fr, ref, &f2, &n2, 0u))
        return false;
    if (n2->op == OP_PI && n2->child_cnt == 2u) {
        uint32_t dom = s->children[n2->child_off];
        uint32_t cod = s->children[n2->child_off + 1u];
        return ref_is_var(s, f2, dom, db) && ref_is_prim(s, f2, cod, OP_EMPTY);
    }
    /* Also recognize APP(def_Not, var db) where def_Not := fun (P : Sort(F,0)) => P -> Empty */
    if (n2->op == OP_APP && n2->child_cnt == 2u) {
        if (!ref_is_var(s, f2, s->children[n2->child_off + 1u], db))
            return false;
        const DagFrame *ff = NULL;
        const DagNode *nf = NULL;
        if (!resolve_ref_node(s, f2, s->children[n2->child_off], &ff, &nf, 0u))
            return false;
        if (nf->op != OP_LAM || nf->child_cnt != 2u)
            return false;
        return is_not_of_var(s, ff, s->children[nf->child_off + 1u], 0u);
    }
    return false;
}

static bool is_or_sig_body(const Slab *s, const DagFrame *fc, const DagNode *nc, uint32_t db_a,
                           uint32_t db_b) {
    if (nc->op != OP_SIGMA || nc->child_cnt != 2u)
        return false;
    if (!ref_is_prim(s, fc, s->children[nc->child_off], OP_BOOL))
        return false;
    const DagFrame *fb = NULL;
    const DagNode *nb = NULL;
    if (!resolve_ref_node(s, fc, s->children[nc->child_off + 1u], &fb, &nb, 0u))
        return false;
    if (nb->op != OP_BOOL_REC || nb->child_cnt != 4u)
        return false;
    uint32_t bf = s->children[nb->child_off + 1u];
    uint32_t bt = s->children[nb->child_off + 2u];
    uint32_t sc = s->children[nb->child_off + 3u];
    if (!ref_is_var(s, fb, sc, 0u))
        return false;
    return (ref_is_var(s, fb, bf, db_a) && ref_is_var(s, fb, bt, db_b)) ||
           (ref_is_var(s, fb, bf, db_b) && ref_is_var(s, fb, bt, db_a));
}

static bool is_isprop_of_var(const Slab *s, const DagFrame *fr, uint32_t ref, uint32_t p_db,
                             uint32_t depth) {
    if (depth > 8u)
        return false;
    const DagFrame *f_ip = NULL;
    const DagNode *n_ip = NULL;
    if (!resolve_ref_node(s, fr, ref, &f_ip, &n_ip, 0u))
        return false;
    /* (1) Direct: forall (x : P) (y : P), IdF/EqS/Path P x y */
    if (n_ip->op == OP_PI && n_ip->child_cnt == 2u) {
        if (!ref_is_var(s, f_ip, s->children[n_ip->child_off], p_db))
            return false;
        const DagFrame *f_ip2 = NULL;
        const DagNode *n_ip2 = NULL;
        if (!resolve_ref_node(s, f_ip, s->children[n_ip->child_off + 1u], &f_ip2, &n_ip2, 0u))
            return false;
        if (n_ip2->op != OP_PI || n_ip2->child_cnt != 2u)
            return false;
        if (!ref_is_var(s, f_ip2, s->children[n_ip2->child_off], p_db + 1u))
            return false;
        const DagFrame *f_eq = NULL;
        const DagNode *n_eq = NULL;
        if (!resolve_ref_node(s, f_ip2, s->children[n_ip2->child_off + 1u], &f_eq, &n_eq, 0u))
            return false;
        if ((n_eq->op == OP_IDF || n_eq->op == OP_EQS || n_eq->op == OP_PATH) &&
            n_eq->child_cnt == 3u) {
            uint32_t ty_ref = s->children[n_eq->child_off];
            uint32_t lhs_ref = s->children[n_eq->child_off + 1u];
            uint32_t rhs_ref = s->children[n_eq->child_off + 2u];
            if (!ref_is_var(s, f_eq, ty_ref, p_db + 2u))
                return false;
            bool xy = ref_is_var(s, f_eq, lhs_ref, 1u) && ref_is_var(s, f_eq, rhs_ref, 0u);
            bool yx = ref_is_var(s, f_eq, lhs_ref, 0u) && ref_is_var(s, f_eq, rhs_ref, 1u);
            return xy || yx;
        }
        return false;
    }
    /* (2) Applied definition: APP(def_IsProp, var p_db) */
    if (n_ip->op == OP_APP && n_ip->child_cnt == 2u) {
        if (!ref_is_var(s, f_ip, s->children[n_ip->child_off + 1u], p_db))
            return false;
        const DagFrame *ff = NULL;
        const DagNode *nf = NULL;
        if (!resolve_ref_node(s, f_ip, s->children[n_ip->child_off], &ff, &nf, 0u))
            return false;
        if (nf->op != OP_LAM || nf->child_cnt != 2u)
            return false;
        return is_isprop_of_var(s, ff, s->children[nf->child_off + 1u], 0u, depth + 1u);
    }
    return false;
}

static bool is_lem_concl_for_var(const Slab *s, const DagFrame *fc, const DagNode *nc,
                                 uint32_t p_db) {
    if (nc->op == OP_SIGMA && nc->child_cnt == 2u) {
        if (!ref_is_prim(s, fc, s->children[nc->child_off], OP_BOOL))
            return false;
        const DagFrame *fb = NULL;
        const DagNode *nb = NULL;
        if (!resolve_ref_node(s, fc, s->children[nc->child_off + 1u], &fb, &nb, 0u))
            return false;
        if (nb->op != OP_BOOL_REC || nb->child_cnt != 4u)
            return false;
        uint32_t bf = s->children[nb->child_off + 1u];
        uint32_t bt = s->children[nb->child_off + 2u];
        uint32_t sc = s->children[nb->child_off + 3u];
        if (!ref_is_var(s, fb, sc, 0u))
            return false;
        bool order1 = ref_is_var(s, fb, bf, p_db + 1u) && is_not_of_var(s, fb, bt, p_db + 1u);
        bool order2 = is_not_of_var(s, fb, bf, p_db + 1u) && ref_is_var(s, fb, bt, p_db + 1u);
        return order1 || order2;
    }
    if (nc->op == OP_APP && nc->child_cnt == 2u) {
        uint32_t arg2 = s->children[nc->child_off + 1u];
        const DagFrame *f_ap1 = NULL;
        const DagNode *n_ap1 = NULL;
        if (!resolve_ref_node(s, fc, s->children[nc->child_off], &f_ap1, &n_ap1, 0u))
            return false;
        if (n_ap1->op != OP_APP || n_ap1->child_cnt != 2u)
            return false;
        uint32_t arg1 = s->children[n_ap1->child_off + 1u];
        bool ok_args = (ref_is_var(s, f_ap1, arg1, p_db) && is_not_of_var(s, fc, arg2, p_db)) ||
                       (is_not_of_var(s, f_ap1, arg1, p_db) && ref_is_var(s, fc, arg2, p_db));
        if (!ok_args)
            return false;
        const DagFrame *fo1 = NULL;
        const DagNode *no1 = NULL;
        if (!resolve_ref_node(s, f_ap1, s->children[n_ap1->child_off], &fo1, &no1, 0u))
            return false;
        if (no1->op != OP_LAM || no1->child_cnt != 2u)
            return false;
        const DagFrame *fo2 = NULL;
        const DagNode *no2 = NULL;
        if (!resolve_ref_node(s, fo1, s->children[no1->child_off + 1u], &fo2, &no2, 0u))
            return false;
        if (no2->op != OP_LAM || no2->child_cnt != 2u)
            return false;
        const DagFrame *fsig = NULL;
        const DagNode *nsig = NULL;
        if (!resolve_ref_node(s, fo2, s->children[no2->child_off + 1u], &fsig, &nsig, 0u))
            return false;
        return is_or_sig_body(s, fsig, nsig, 2u, 1u);
    }
    if (nc->op == OP_PI && nc->child_cnt == 2u) {
        /* DNE: ((P -> Empty) -> Empty) -> P */
        if (!ref_is_var(s, fc, s->children[nc->child_off + 1u], p_db + 1u))
            return false;
        const DagFrame *fnn = NULL;
        const DagNode *nnn = NULL;
        if (!resolve_ref_node(s, fc, s->children[nc->child_off], &fnn, &nnn, 0u))
            return false;
        if (nnn->op == OP_PI && nnn->child_cnt == 2u) {
            return is_not_of_var(s, fnn, s->children[nnn->child_off], p_db) &&
                   ref_is_prim(s, fnn, s->children[nnn->child_off + 1u], OP_EMPTY);
        }
    }
    return false;
}

static uint8_t classify_lem_param_type(const Slab *s, const DagFrame *fr, uint32_t ref) {
    const DagFrame *f1 = NULL;
    const DagNode *n1 = NULL;
    if (!resolve_ref_node(s, fr, ref, &f1, &n1, 0u))
        return LEM_NONE;
    if (n1->op != OP_PI || n1->child_cnt != 2u)
        return LEM_NONE;
    const DagFrame *fd = NULL;
    const DagNode *nd = NULL;
    if (!resolve_ref_node(s, f1, s->children[n1->child_off], &fd, &nd, 0u))
        return LEM_NONE;
    if (nd->op != OP_SORT || nd->aux != 0u)
        return LEM_NONE;
    /* Codomain:
     *   - type_level: Or P (Not P) or DNE P directly for all P : Sort(F, u)
     *   - hprop: IsProp P -> Or P (Not P) / DNE P, or PropTrunc (Or P (Not P)) */
    const DagFrame *fc = NULL;
    const DagNode *nc = NULL;
    if (!resolve_ref_node(s, f1, s->children[n1->child_off + 1u], &fc, &nc, 0u))
        return LEM_NONE;
    if (is_lem_concl_for_var(s, fc, nc, 0u))
        return LEM_TYPE_LEVEL;
    if (nc->op == OP_PI && nc->child_cnt == 2u) {
        if (is_isprop_of_var(s, fc, s->children[nc->child_off], 0u, 0u)) {
            const DagFrame *fc2 = NULL;
            const DagNode *nc2 = NULL;
            if (resolve_ref_node(s, fc, s->children[nc->child_off + 1u], &fc2, &nc2, 0u) &&
                is_lem_concl_for_var(s, fc2, nc2, 1u)) {
                return LEM_HPROP;
            }
        }
    }
    if (nc->op == OP_PROPTRUNC && nc->child_cnt == 1u) {
        const DagFrame *fpt = NULL;
        const DagNode *npt = NULL;
        if (resolve_ref_node(s, fc, s->children[nc->child_off], &fpt, &npt, 0u) &&
            is_lem_concl_for_var(s, fpt, npt, 0u)) {
            return LEM_HPROP;
        }
    }
    return LEM_NONE;
}

static uint8_t detect_lem_strength_in_claim(const Slab *s, const DagFrame *fr, uint32_t root_ref,
                                            uint32_t depth) {
    if (depth > 16u)
        return LEM_NONE;
    const DagFrame *f1 = NULL;
    const DagNode *n1 = NULL;
    if (!resolve_ref_node(s, fr, root_ref, &f1, &n1, 0u))
        return LEM_NONE;
    if (n1->op != OP_PI || n1->child_cnt != 2u)
        return LEM_NONE;
    uint8_t cur = classify_lem_param_type(s, f1, s->children[n1->child_off]);
    uint8_t rest =
        detect_lem_strength_in_claim(s, f1, s->children[n1->child_off + 1u], depth + 1u);
    return cur > rest ? cur : rest;
}

static void audit_item(const Slab *s, uint32_t item_idx, AuditStats *type_st, AuditStats *full_st) {
    memset(type_st, 0, sizeof(*type_st));
    memset(full_st, 0, sizeof(*full_st));
    const DagFrame *m = &s->items[item_idx];
    type_st->effective_axiom_mask = m->axiom_mask;
    type_st->effective_caps = m->caps;
    full_st->effective_axiom_mask = m->axiom_mask;
    full_st->effective_caps = m->caps;

    bool *vis_imp_t = s->import_count ? (bool *)calloc(s->import_count, sizeof(bool)) : NULL;
    bool *vis_imp_f = s->import_count ? (bool *)calloc(s->import_count, sizeof(bool)) : NULL;
    walk_frame_audit(s, m, m->type_root, false, 0u, vis_imp_t, type_st);
    walk_frame_audit(s, m, m->type_root, true, m->body_root, vis_imp_f, full_st);
    type_st->lem_strength = detect_lem_strength_in_claim(s, m, (m->type_root << 2) | 0u, 0u);
    type_st->has_explicit_lem_param = (type_st->lem_strength != LEM_NONE);
    full_st->lem_strength = type_st->lem_strength;
    full_st->has_explicit_lem_param = type_st->has_explicit_lem_param;
    free(vis_imp_t);
    free(vis_imp_f);
}

/* -------------------------------------------------------------------------
 * Deterministic Lean-Like Pretty-Printer (1-to-1 with `siv3_pp.py`)
 * ------------------------------------------------------------------------- */

static bool ref_uses_var(const Slab *s, const DagFrame *fr, uint32_t ref, uint32_t target_db,
                         uint64_t *seen_mask) {
    uint32_t tag = ref & 3u, val = ref >> 2;
    if (tag == 3u)
        return (val >= 256u) && ((val - 256u) == target_db);
    if (tag != 0u || val >= fr->node_count)
        return false;
    if (target_db >= 64u)
        return true;
    uint64_t bit = 1ULL << target_db;
    if (seen_mask[val] & bit)
        return false;
    seen_mask[val] |= bit;
    const DagNode *nd = &s->nodes[fr->nodes_off + val];
    if (nd->op == OP_VAR)
        return nd->aux_a == target_db;
    for (uint32_t c = 0u; c < nd->child_cnt; c++) {
        uint32_t nt = target_db + (is_term_bind_slot(nd->op, c) ? 1u : 0u);
        if (ref_uses_var(s, fr, s->children[nd->child_off + c], nt, seen_mask))
            return true;
    }
    return false;
}

static bool frame_uses_var0(const Slab *s, const DagFrame *fr, uint32_t ref) {
    uint64_t *seen = (uint64_t *)calloc(fr->node_count, sizeof(uint64_t));
    if (!seen)
        return true;
    bool res = ref_uses_var(s, fr, ref, 0u, seen);
    free(seen);
    return res;
}

static bool try_nat_numeral(const Slab *s, const DagFrame *fr, uint32_t ref, uint64_t *out_n) {
    uint64_t n = 0u;
    uint32_t cur = ref;
    while (n < 100000ULL) {
        uint32_t tag = cur & 3u, val = cur >> 2;
        if (tag == 3u && val == 8u) { /* inline zero */
            *out_n = n;
            return true;
        }
        if (tag != 0u || val >= fr->node_count)
            return false;
        const DagNode *nd = &s->nodes[fr->nodes_off + val];
        if (nd->op == OP_ZERO) {
            *out_n = n;
            return true;
        }
        if (nd->op == OP_SUCC && nd->child_cnt == 1u) {
            n++;
            cur = s->children[nd->child_off];
            continue;
        }
        return false;
    }
    return false;
}

static void pp_level(const Slab *s, uint32_t lidx, StrBuf *sb) {
    const Level *lv = &s->levels[lidx];
    if (lv->k == 0u) {
        sb_put_u64(sb, lv->c_eff);
        return;
    }
    uint32_t parts = (lv->c_eff > 0u ? 1u : 0u) + (uint32_t)lv->k;
    if (parts > 1u)
        sb_puts(sb, "max(");
    uint32_t emitted = 0u;
    if (lv->c_eff > 0u) {
        sb_put_u64(sb, lv->c_eff);
        emitted++;
    }
    for (uint32_t i = 0u; i < lv->k; i++) {
        if (emitted > 0u)
            sb_puts(sb, ", ");
        const LevelTerm *lt = &s->lterms[lv->terms_off + i];
        if (lt->off == 0u) {
            sb_putc(sb, 'u');
            sb_put_u64(sb, lt->param);
        } else {
            sb_puts(sb, "(u");
            sb_put_u64(sb, lt->param);
            sb_puts(sb, " + ");
            sb_put_u64(sb, lt->off);
            sb_putc(sb, ')');
        }
        emitted++;
    }
    if (parts > 1u)
        sb_putc(sb, ')');
}

static void pp_ref(const Slab *s, const DagFrame *fr, uint32_t ref, uint32_t tdepth,
                   uint32_t idepth, StrBuf *sb);

static void pp_call(const Slab *s, const DagFrame *fr, const char *name, const DagNode *nd,
                    uint32_t tdepth, uint32_t idepth, StrBuf *sb) {
    sb_putc(sb, '(');
    sb_puts(sb, name);
    for (uint32_t c = 0u; c < nd->child_cnt && !sb->truncated; c++) {
        sb_putc(sb, ' ');
        pp_ref(s, fr, s->children[nd->child_off + c], tdepth, idepth, sb);
    }
    sb_putc(sb, ')');
}

static void pp_prim_name(uint8_t op, StrBuf *sb) {
    switch (op) {
        case OP_EMPTY: sb_puts(sb, "Empty"); break;
        case OP_UNIT: sb_puts(sb, "Unit"); break;
        case OP_TT: sb_puts(sb, "tt"); break;
        case OP_BOOL: sb_puts(sb, "Bool"); break;
        case OP_FALSE: sb_puts(sb, "false"); break;
        case OP_TRUE: sb_puts(sb, "true"); break;
        case OP_NAT: sb_puts(sb, "Nat"); break;
        case OP_ZERO: sb_puts(sb, "0"); break;
        case OP_WORD64: sb_puts(sb, "Word64"); break;
        case OP_WORD_SLICE: sb_puts(sb, "WordSlice"); break;
        case OP_VM_STATE: sb_puts(sb, "VMState"); break;
        default: sb_puts(sb, "?"); break;
    }
}

static void pp_var_idx(uint32_t db, uint32_t tdepth, StrBuf *sb) {
    if (db < tdepth) {
        sb_putc(sb, 'x');
        sb_put_u64(sb, (uint64_t)(tdepth - 1u - db));
    } else {
        sb_puts(sb, "#db");
        sb_put_u64(sb, db);
    }
}

static void pp_ivar_idx(uint32_t dim, uint32_t idepth, StrBuf *sb) {
    if (dim < idepth) {
        sb_putc(sb, 'i');
        sb_put_u64(sb, (uint64_t)(idepth - 1u - dim));
    } else {
        sb_puts(sb, "#idb");
        sb_put_u64(sb, dim);
    }
}

static void pp_import_ref(const Slab *s, uint32_t imp_idx, StrBuf *sb) {
    if (imp_idx < s->import_count) {
        sb_puts(sb, s->imports[imp_idx].kind == 1u ? "def#" : "thm#");
        sb_put_u64(sb, imp_idx);
    } else {
        sb_puts(sb, "imp#");
        sb_put_u64(sb, imp_idx);
    }
}

static const char *named_op_str(uint8_t op) {
    switch (op) {
        case OP_FST: return "fst";
        case OP_SND: return "snd";
        case OP_LIFT_LOWER: return "lower";
        case OP_EMPTY_REC: return "Empty.rec";
        case OP_BOOL_REC: return "Bool.rec";
        case OP_SUCC: return "succ";
        case OP_NAT_REC: return "Nat.rec";
        case OP_SUP: return "sup";
        case OP_IW_REC: return "IW.rec";
        case OP_IDF: return "IdF";
        case OP_REFL_F: return "reflF";
        case OP_J_F: return "J_f";
        case OP_EQS: return "EqS";
        case OP_REFL_S: return "reflS";
        case OP_J_S: return "J_s";
        case OP_K_S: return "K_s";
        case OP_MK_VM_STATE: return "mk_vm_state";
        case OP_VM_PC: return "vm_pc";
        case OP_VM_STATUS: return "vm_status";
        case OP_VM_MEM: return "vm_mem";
        case OP_W64_ADD_LO: return "w64_add_lo";
        case OP_W64_ADD_COUT: return "w64_add_cout";
        case OP_W64_SUB_LO: return "w64_sub_lo";
        case OP_W64_SUB_BOUT: return "w64_sub_bout";
        case OP_W64_MUL_LO: return "w64_mul_lo";
        case OP_W64_MUL_HI: return "w64_mul_hi";
        case OP_W64_CLMUL_LO: return "w64_clmul_lo";
        case OP_W64_CLMUL_HI: return "w64_clmul_hi";
        case OP_W64_CLZ: return "w64_clz";
        case OP_W64_SHL: return "w64_shl";
        case OP_W64_SHR: return "w64_shr";
        case OP_W64_AND: return "w64_and";
        case OP_W64_OR: return "w64_or";
        case OP_W64_XOR: return "w64_xor";
        case OP_W64_CMOV: return "w64_cmov";
        case OP_W64_EQ: return "w64_eq";
        case OP_W64_LT: return "w64_lt";
        case OP_W64_BIT: return "w64_bit";
        case OP_W64_BIN_REC: return "w64_bin_rec";
        case OP_SLICE_LEN: return "slice_len";
        case OP_SLICE_GET: return "slice_get";
        case OP_SLICE_SET: return "slice_set";
        case OP_SLICE_ZERO: return "slice_zero";
        case OP_SILVM_STEP: return "SilVM.step";
        case OP_SILVM_EXEC: return "SilVM.exec";
        case OP_GLUE: return "Glue";
        case OP_GLUE_INTRO: return "glue";
        case OP_UNGLUE: return "unglue";
        case OP_IDF_BOX: return "IdF.box";
        case OP_IDF_UNBOX: return "IdF.unbox";
        case OP_PUSHOUT: return "Pushout";
        case OP_PO_INL: return "po.inl";
        case OP_PO_INR: return "po.inr";
        case OP_PO_PUSH: return "po.push";
        case OP_PO_REC: return "po.rec";
        case OP_SETQUOT: return "SetQuot";
        case OP_QMK: return "qmk";
        case OP_QEQ: return "qeq";
        case OP_QTRUNC: return "qtrunc";
        case OP_SETQUOT_REC: return "SetQuot.rec";
        case OP_PROPTRUNC: return "PropTrunc";
        case OP_TMK: return "tmk";
        case OP_TSQUASH: return "tsquash";
        case OP_PROPTRUNC_REC: return "PropTrunc.rec";
        case OP_IM: return "IM";
        case OP_IM_HEAD: return "IM.head";
        case OP_IM_TAIL: return "IM.tail";
        case OP_IM_COREC: return "IM.corec";
        case OP_IM_BISIM: return "IM.bisim";
        default: return NULL;
    }
}

static void pp_ref(const Slab *s, const DagFrame *fr, uint32_t ref, uint32_t tdepth,
                   uint32_t idepth, StrBuf *sb) {
    if (sb->truncated)
        return;
    uint32_t tag = ref & 3u, val = ref >> 2;
    if (tag == 1u) {
        pp_import_ref(s, val, sb);
        return;
    }
    if (tag == 3u) {
        if (val >= 1u && val <= 11u) {
            pp_prim_name(PRIM_OP[val], sb);
        } else {
            pp_var_idx(val - 256u, tdepth, sb);
        }
        return;
    }
    if (tag != 0u || val >= fr->node_count) {
        sb_puts(sb, "<badref>");
        return;
    }

    const DagNode *nd = &s->nodes[fr->nodes_off + val];
    if (nd->op == OP_SUCC || nd->op == OP_ZERO) {
        uint64_t nat_v = 0u;
        if (try_nat_numeral(s, fr, ref, &nat_v)) {
            sb_put_u64(sb, nat_v);
            return;
        }
    }

    switch (nd->op) {
        case OP_VAR:
            pp_var_idx(nd->aux_a, tdepth, sb);
            return;
        case OP_CONST:
            pp_import_ref(s, nd->aux_a, sb);
            if (nd->aux > 0u) {
                sb_puts(sb, ".{");
                for (uint32_t j = 0u; j < nd->aux; j++) {
                    if (j > 0u)
                        sb_puts(sb, ", ");
                    pp_level(s, nd->aux_b + j, sb);
                }
                sb_putc(sb, '}');
            }
            return;
        case OP_SORT:
            sb_puts(sb, nd->aux == 0u ? "Sort(F, " : "Sort(S, ");
            pp_level(s, nd->aux_a, sb);
            sb_putc(sb, ')');
            return;
        case OP_PI: {
            uint32_t dom = s->children[nd->child_off];
            uint32_t cod = s->children[nd->child_off + 1u];
            if (frame_uses_var0(s, fr, cod)) {
                sb_puts(sb, "(forall (x");
                sb_put_u64(sb, tdepth);
                sb_puts(sb, " : ");
                pp_ref(s, fr, dom, tdepth, idepth, sb);
                sb_puts(sb, "), ");
                pp_ref(s, fr, cod, tdepth + 1u, idepth, sb);
                sb_putc(sb, ')');
            } else {
                sb_putc(sb, '(');
                pp_ref(s, fr, dom, tdepth, idepth, sb);
                sb_puts(sb, " -> ");
                pp_ref(s, fr, cod, tdepth + 1u, idepth, sb);
                sb_putc(sb, ')');
            }
            return;
        }
        case OP_LAM: {
            uint32_t dom = s->children[nd->child_off];
            uint32_t body = s->children[nd->child_off + 1u];
            sb_puts(sb, "(fun (x");
            sb_put_u64(sb, tdepth);
            sb_puts(sb, " : ");
            pp_ref(s, fr, dom, tdepth, idepth, sb);
            sb_puts(sb, ") => ");
            pp_ref(s, fr, body, tdepth + 1u, idepth, sb);
            sb_putc(sb, ')');
            return;
        }
        case OP_APP: {
            /* Flatten left-nested OP_APP chain deterministically */
            uint32_t args_cap = 16u, args_len = 0u;
            uint32_t *args = (uint32_t *)malloc(args_cap * sizeof(uint32_t));
            if (!args)
                return;
            uint32_t cur = ref;
            while (true) {
                uint32_t ct = cur & 3u, cv = cur >> 2;
                if (ct != 0u || cv >= fr->node_count)
                    break;
                const DagNode *cn = &s->nodes[fr->nodes_off + cv];
                if (cn->op != OP_APP)
                    break;
                if (!vec_grow((void **)&args, &args_cap, args_len + 1u, sizeof(uint32_t)))
                    break;
                args[args_len++] = s->children[cn->child_off + 1u];
                cur = s->children[cn->child_off];
            }
            sb_putc(sb, '(');
            pp_ref(s, fr, cur, tdepth, idepth, sb);
            for (uint32_t k = args_len; k > 0u && !sb->truncated; k--) {
                sb_putc(sb, ' ');
                pp_ref(s, fr, args[k - 1u], tdepth, idepth, sb);
            }
            sb_putc(sb, ')');
            free(args);
            return;
        }
        case OP_SIGMA: {
            uint32_t a = s->children[nd->child_off];
            uint32_t b = s->children[nd->child_off + 1u];
            if (frame_uses_var0(s, fr, b)) {
                sb_puts(sb, "(Sigma (x");
                sb_put_u64(sb, tdepth);
                sb_puts(sb, " : ");
                pp_ref(s, fr, a, tdepth, idepth, sb);
                sb_puts(sb, "), ");
                pp_ref(s, fr, b, tdepth + 1u, idepth, sb);
                sb_putc(sb, ')');
            } else {
                sb_putc(sb, '(');
                pp_ref(s, fr, a, tdepth, idepth, sb);
                sb_puts(sb, " * ");
                pp_ref(s, fr, b, tdepth + 1u, idepth, sb);
                sb_putc(sb, ')');
            }
            return;
        }
        case OP_PAIR:
            sb_puts(sb, "Pair(");
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth, sb);
            sb_puts(sb, ", ");
            pp_ref(s, fr, s->children[nd->child_off + 2u], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_LIFT:
            sb_puts(sb, "(Lift.{");
            pp_level(s, nd->aux_a, sb);
            sb_puts(sb, ", ");
            pp_level(s, nd->aux_b, sb);
            sb_puts(sb, "} ");
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_LIFT_INTRO:
            sb_puts(sb, "(lift.{");
            pp_level(s, nd->aux_a, sb);
            sb_puts(sb, ", ");
            pp_level(s, nd->aux_b, sb);
            sb_puts(sb, "} ");
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_putc(sb, ' ');
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_IW:
            sb_puts(sb, nd->aux == 0u ? "(IW^F" : "(IW^S");
            for (uint32_t c = 0u; c < 8u && !sb->truncated; c++) {
                sb_putc(sb, ' ');
                pp_ref(s, fr, s->children[nd->child_off + c], tdepth, idepth, sb);
            }
            sb_putc(sb, ')');
            return;
        case OP_W64_LIT:
            if (nd->lit_u64 < 65536ULL)
                sb_put_u64(sb, nd->lit_u64);
            else
                sb_put_hex64(sb, nd->lit_u64);
            sb_puts(sb, "u64");
            return;
        case OP_WORD_SLICE_LIT: {
            uint8_t digest[32];
            char h16[17];
            b3_hash(s->word_slice_bytes + (size_t)nd->aux_a * 8u, (size_t)nd->aux_b * 8u, digest);
            hex_encode(digest, 8u, h16);
            sb_puts(sb, "WordSliceLit[len=");
            sb_put_u64(sb, nd->aux_b);
            sb_puts(sb, ", b3=");
            sb_puts(sb, h16);
            sb_putc(sb, ']');
            return;
        }
        case OP_VM_REG:
            sb_puts(sb, "(vm_reg[");
            sb_put_u64(sb, nd->aux);
            sb_puts(sb, "] ");
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_EMPTY:
        case OP_UNIT:
        case OP_TT:
        case OP_BOOL:
        case OP_FALSE:
        case OP_TRUE:
        case OP_NAT:
        case OP_ZERO:
        case OP_WORD64:
        case OP_WORD_SLICE:
        case OP_VM_STATE:
            pp_prim_name(nd->op, sb);
            return;
        /* Module B special syntax */
        case OP_I0: sb_puts(sb, "I0"); return;
        case OP_I1: sb_puts(sb, "I1"); return;
        case OP_IVAR: pp_ivar_idx(nd->aux_a, idepth, sb); return;
        case OP_IMIN:
            sb_putc(sb, '(');
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_puts(sb, " /\\ ");
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_IMAX:
            sb_putc(sb, '(');
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_puts(sb, " \\/ ");
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_IREV:
            sb_puts(sb, "(~");
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_F0: sb_puts(sb, "F0"); return;
        case OP_F1: sb_puts(sb, "F1"); return;
        case OP_FEQ0:
            sb_putc(sb, '(');
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_puts(sb, " = 0)");
            return;
        case OP_FEQ1:
            sb_putc(sb, '(');
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_puts(sb, " = 1)");
            return;
        case OP_FAND:
            sb_putc(sb, '(');
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_puts(sb, " /\\ ");
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_FOR:
            sb_putc(sb, '(');
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_puts(sb, " \\/ ");
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_SYS:
            sb_puts(sb, "Sys[");
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            for (uint32_t b = 0u; b < nd->aux && !sb->truncated; b++) {
                sb_puts(sb, "; ");
                pp_ref(s, fr, s->children[nd->child_off + 1u + 2u * b], tdepth, idepth, sb);
                sb_puts(sb, " |-> ");
                pp_ref(s, fr, s->children[nd->child_off + 2u + 2u * b], tdepth, idepth, sb);
            }
            sb_putc(sb, ']');
            return;
        case OP_PATH:
            sb_puts(sb, "(Path (i");
            sb_put_u64(sb, idepth);
            sb_puts(sb, ". ");
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth + 1u, sb);
            sb_puts(sb, ") ");
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth, sb);
            sb_putc(sb, ' ');
            pp_ref(s, fr, s->children[nd->child_off + 2u], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_PLAM:
            sb_puts(sb, "(plam (i");
            sb_put_u64(sb, idepth);
            sb_puts(sb, ". ");
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth + 1u, sb);
            sb_puts(sb, ") (i");
            sb_put_u64(sb, idepth);
            sb_puts(sb, ". ");
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth + 1u, sb);
            sb_puts(sb, "))");
            return;
        case OP_PAPP:
            sb_putc(sb, '(');
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_puts(sb, " @ ");
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_TRANSP:
            sb_puts(sb, "(transp (i");
            sb_put_u64(sb, idepth);
            sb_puts(sb, ". ");
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth + 1u, sb);
            sb_puts(sb, ") ");
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth, sb);
            sb_putc(sb, ' ');
            pp_ref(s, fr, s->children[nd->child_off + 2u], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        case OP_HCOMP:
            sb_puts(sb, "(hcomp ");
            pp_ref(s, fr, s->children[nd->child_off], tdepth, idepth, sb);
            sb_putc(sb, ' ');
            pp_ref(s, fr, s->children[nd->child_off + 1u], tdepth, idepth, sb);
            sb_puts(sb, " (i");
            sb_put_u64(sb, idepth);
            sb_puts(sb, ". ");
            pp_ref(s, fr, s->children[nd->child_off + 2u], tdepth, idepth + 1u, sb);
            sb_puts(sb, ") ");
            pp_ref(s, fr, s->children[nd->child_off + 3u], tdepth, idepth, sb);
            sb_putc(sb, ')');
            return;
        default: {
            if (nd->op >= OP_AX_FIRST && nd->op <= OP_AX_LAST) {
                pp_call(s, fr, SILICON_AXIOM_NAMES[nd->op - 0x52u], nd, tdepth, idepth, sb);
                return;
            }
            const char *nm = named_op_str(nd->op);
            if (nm) {
                pp_call(s, fr, nm, nd, tdepth, idepth, sb);
                return;
            }
            char unk[16];
            snprintf(unk, sizeof(unk), "OP_0x%02x", (unsigned)nd->op);
            pp_call(s, fr, unk, nd, tdepth, idepth, sb);
            return;
        }
    }
}

/* JSON helpers */
static void print_json_str(const char *s) {
    putchar('"');
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        unsigned char c = *p;
        if (c == '"')
            fputs("\\\"", stdout);
        else if (c == '\\')
            fputs("\\\\", stdout);
        else if (c == '\n')
            fputs("\\n", stdout);
        else if (c == '\r')
            fputs("\\r", stdout);
        else if (c == '\t')
            fputs("\\t", stdout);
        else if (c < 0x20u)
            printf("\\u%04x", (unsigned)c);
        else
            putchar((int)c);
    }
    putchar('"');
}

static void print_classical_mask_json(uint64_t mask) {
    putchar('[');
    bool first = true;
    for (uint32_t b = 0u; b < 64u; b++) {
        if ((mask >> b) & 1ULL) {
            if (!first)
                fputs(", ", stdout);
            if (b == 0u)
                fputs("\"AX_LEM\"", stdout);
            else if (b == 1u)
                fputs("\"AX_CHOICE\"", stdout);
            else
                printf("\"AX_BIT_%u\"", b);
            first = false;
        }
    }
    putchar(']');
}

static void print_caps_json(uint64_t caps) {
    putchar('[');
    bool first = true;
    for (uint32_t b = 0u; b < 64u; b++) {
        if ((caps >> b) & 1ULL) {
            if (!first)
                fputs(", ", stdout);
            if (b == 0u)
                fputs("\"CAP_CUBICAL_I\"", stdout);
            else
                printf("\"CAP_BIT_%u\"", b);
            first = false;
        }
    }
    putchar(']');
}

static void print_audit_json(const AuditStats *type_st, const AuditStats *full_st,
                             const char *ind) {
    uint32_t distinct_ax = 0u, total_ax = 0u;
    for (uint32_t op = 0x52u; op <= 0x70u; op++) {
        if (full_st->op_counts[op] > 0u) {
            distinct_ax++;
            total_ax += full_st->op_counts[op];
        }
    }
    printf("%s\"primitive_silicon_axioms_used\": [", ind);
    if (distinct_ax > 0u)
        putchar('\n');
    uint32_t em = 0u;
    for (uint32_t op = 0x52u; op <= 0x70u; op++) {
        if (full_st->op_counts[op] == 0u)
            continue;
        printf("%s  {\"opcode\": \"0x%02x\", \"name\": \"%s\", \"count\": %u}%s\n", ind, op,
               SILICON_AXIOM_NAMES[op - 0x52u], full_st->op_counts[op],
               (em + 1u < distinct_ax) ? "," : "");
        em++;
    }
    printf("%s],\n", distinct_ax > 0u ? ind : "");
    printf("%s\"primitive_silicon_axiom_distinct_count\": %u,\n", ind, distinct_ax);
    printf("%s\"primitive_silicon_axiom_total_uses\": %u,\n", ind, total_ax);
    printf("%s\"silvm_step_uses\": %u,\n", ind, full_st->silvm_step_uses);
    printf("%s\"cubical_op_uses\": %u,\n", ind, full_st->cubical_op_uses);
    printf("%s\"effective_axiom_mask\": \"0x%016llx\",\n", ind,
           (unsigned long long)full_st->effective_axiom_mask);
    printf("%s\"classical_axioms_used\": ", ind);
    print_classical_mask_json(full_st->effective_axiom_mask);
    fputs(",\n", stdout);
    printf("%s\"has_wordslice_in_claim_type\": %s,\n", ind,
           type_st->has_wordslice ? "true" : "false");
    printf("%s\"has_w64_in_claim_type\": %s,\n", ind, type_st->has_w64 ? "true" : "false");
    printf("%s\"has_silvm_in_claim_type\": %s,\n", ind, type_st->has_silvm ? "true" : "false");
    printf("%s\"has_cubical_in_claim_type\": %s,\n", ind,
           type_st->has_cubical ? "true" : "false");
    printf("%s\"has_explicit_lem_param_in_claim_type\": %s,\n", ind,
           type_st->has_explicit_lem_param ? "true" : "false");
    printf("%s\"lem_strength\": \"%s\",\n", ind, lem_strength_str(type_st->lem_strength));

    const char *warns[5];
    uint32_t nw = 0u;
    if (type_st->has_w64)
        warns[nw++] = "WORD64_IN_CLAIM_TYPE";
    if (type_st->has_wordslice)
        warns[nw++] = "WORDSLICE_IN_CLAIM_TYPE";
    if (type_st->has_silvm)
        warns[nw++] = "SILVM_IN_CLAIM_TYPE";
    if (full_st->effective_axiom_mask != 0ULL)
        warns[nw++] = "NONZERO_CLASSICAL_AXIOM_MASK";
    if (type_st->lem_strength == LEM_TYPE_LEVEL && type_st->has_cubical)
        warns[nw++] = "STRONG_LEM_WITH_CUBICAL";
    printf("%s\"claim_type_warnings\": [", ind);
    for (uint32_t i = 0u; i < nw; i++) {
        if (i > 0u)
            fputs(", ", stdout);
        print_json_str(warns[i]);
    }
    fputs("]\n", stdout);
}

static void emit_json_report(const Slab *s, bool show_bodies, size_t max_chars) {
    char merkle_hex[65];
    hex_encode(s->merkle_root, 32u, merkle_hex);

    AuditStats *t_stats = (AuditStats *)calloc(s->item_count, sizeof(AuditStats));
    AuditStats *f_stats = (AuditStats *)calloc(s->item_count, sizeof(AuditStats));
    AuditStats slab_t, slab_f;
    memset(&slab_t, 0, sizeof(slab_t));
    memset(&slab_f, 0, sizeof(slab_f));
    for (uint32_t k = 0u; k < s->item_count; k++) {
        audit_item(s, k, &t_stats[k], &f_stats[k]);
        for (uint32_t op = 0u; op < 256u; op++) {
            slab_t.op_counts[op] += t_stats[k].op_counts[op];
            slab_f.op_counts[op] += f_stats[k].op_counts[op];
        }
        slab_f.effective_axiom_mask |= f_stats[k].effective_axiom_mask;
        slab_f.effective_caps |= f_stats[k].effective_caps;
        slab_f.silvm_step_uses += f_stats[k].silvm_step_uses;
        slab_f.cubical_op_uses += f_stats[k].cubical_op_uses;
        slab_t.has_wordslice = slab_t.has_wordslice || t_stats[k].has_wordslice;
        slab_t.has_w64 = slab_t.has_w64 || t_stats[k].has_w64;
        slab_t.has_silvm = slab_t.has_silvm || t_stats[k].has_silvm;
        slab_t.has_cubical = slab_t.has_cubical || t_stats[k].has_cubical;
        if (t_stats[k].lem_strength > slab_t.lem_strength)
            slab_t.lem_strength = t_stats[k].lem_strength;
        slab_t.has_explicit_lem_param = (slab_t.lem_strength != LEM_NONE);
    }

    fputs("{\n", stdout);
    fputs("  \"schema\": \"siv3_pp_audit_v1\",\n", stdout);
    printf("  \"proto\": \"0x%08x\",\n", s->proto);
    printf("  \"slab_caps\": \"0x%016llx\",\n", (unsigned long long)s->slab_caps);
    fputs("  \"slab_caps_decoded\": ", stdout);
    print_caps_json(s->slab_caps);
    fputs(",\n", stdout);
    printf("  \"zone_a_len\": %u,\n", s->zone_a_len);
    printf("  \"file_len\": %llu,\n", (unsigned long long)s->file_len);
    printf("  \"content_merkle_root\": \"%s\",\n", merkle_hex);
    printf("  \"word_slice_arena_words\": %u,\n", s->arena_word_count);
    printf("  \"import_count\": %u,\n", s->import_count);
    printf("  \"item_count\": %u,\n", s->item_count);
    printf("  \"has_zone_b\": %s,\n", s->has_zone_b ? "true" : "false");
    printf("  \"zone_b_merkle_ok\": %s,\n",
           (s->has_zone_b && s->zone_b_merkle_ok) ? "true" : "false");
    fputs("  \"zone_b_tlvs\": [", stdout);
    for (uint32_t i = 0u; i < s->zone_b_tlv_count; i++) {
        if (i > 0u)
            fputs(", ", stdout);
        printf("{\"tag\": \"0x%04x\", \"len\": %u}", (unsigned)s->zone_b_tlvs[i].tag,
               s->zone_b_tlvs[i].len);
    }
    fputs("],\n", stdout);

    fputs("  \"slab_two_bucket_audit\": {\n", stdout);
    print_audit_json(&slab_t, &slab_f, "    ");
    fputs("  },\n", stdout);

    fputs("  \"imports\": [\n", stdout);
    for (uint32_t i = 0u; i < s->import_count; i++) {
        const DagFrame *im = &s->imports[i];
        char cid_hex[65];
        hex_encode(im->cid, 32u, cid_hex);
        StrBuf tbuf, bbuf;
        sb_init(&tbuf, max_chars);
        pp_ref(s, im, (im->type_root << 2) | 0u, 0u, 0u, &tbuf);
        fputs("    {\n", stdout);
        printf("      \"imp_idx\": %u,\n", i);
        printf("      \"kind\": \"%s\",\n", im->kind == 1u ? "KIND_DEF" : "KIND_CLAIM");
        printf("      \"cid\": \"%s\",\n", cid_hex);
        printf("      \"caps\": \"0x%016llx\",\n", (unsigned long long)im->caps);
        printf("      \"axiom_mask\": \"0x%016llx\",\n", (unsigned long long)im->axiom_mask);
        printf("      \"univ_arity\": %u,\n", (unsigned)im->univ_arity);
        printf("      \"max_rank\": %u,\n", im->rank);
        printf("      \"node_count\": %u,\n", im->node_count);
        fputs("      \"type_pp\": ", stdout);
        print_json_str(tbuf.data ? tbuf.data : "");
        if (im->has_body) {
            sb_init(&bbuf, max_chars);
            pp_ref(s, im, (im->body_root << 2) | 0u, 0u, 0u, &bbuf);
            fputs(",\n      \"body_pp\": ", stdout);
            print_json_str(bbuf.data ? bbuf.data : "");
            sb_free(&bbuf);
        }
        fputs("\n    }", stdout);
        if (i + 1u < s->import_count)
            putchar(',');
        putchar('\n');
        sb_free(&tbuf);
    }
    fputs("  ],\n", stdout);

    fputs("  \"items\": [\n", stdout);
    for (uint32_t k = 0u; k < s->item_count; k++) {
        const DagFrame *m = &s->items[k];
        char cid_hex[65];
        hex_encode(m->cid, 32u, cid_hex);
        StrBuf tbuf, bbuf;
        sb_init(&tbuf, max_chars);
        pp_ref(s, m, (m->type_root << 2) | 0u, 0u, 0u, &tbuf);
        fputs("    {\n", stdout);
        printf("      \"item_idx\": %u,\n", k);
        printf("      \"kind\": \"%s\",\n", m->kind == 1u ? "KIND_DEF" : "KIND_CLAIM");
        printf("      \"cid\": \"%s\",\n", cid_hex);
        printf("      \"caps\": \"0x%016llx\",\n", (unsigned long long)m->caps);
        printf("      \"axiom_mask\": \"0x%016llx\",\n", (unsigned long long)m->axiom_mask);
        printf("      \"univ_arity\": %u,\n", (unsigned)m->univ_arity);
        printf("      \"node_count\": %u,\n", m->node_count);
        fputs("      \"type_pp\": ", stdout);
        print_json_str(tbuf.data ? tbuf.data : "");
        fputs(",\n", stdout);
        if (m->kind == 1u || show_bodies) {
            sb_init(&bbuf, max_chars);
            pp_ref(s, m, (m->body_root << 2) | 0u, 0u, 0u, &bbuf);
            fputs("      \"body_pp\": ", stdout);
            print_json_str(bbuf.data ? bbuf.data : "");
            fputs(",\n", stdout);
            sb_free(&bbuf);
        }
        fputs("      \"two_bucket_audit\": {\n", stdout);
        print_audit_json(&t_stats[k], &f_stats[k], "        ");
        fputs("      }\n", stdout);
        fputs("    }", stdout);
        if (k + 1u < s->item_count)
            putchar(',');
        putchar('\n');
        sb_free(&tbuf);
    }
    fputs("  ]\n", stdout);
    fputs("}\n", stdout);
    free(t_stats);
    free(f_stats);
}

static void print_audit_text(const AuditStats *type_st, const AuditStats *full_st) {
    uint32_t distinct_ax = 0u, total_ax = 0u;
    for (uint32_t op = 0x52u; op <= 0x70u; op++) {
        if (full_st->op_counts[op] > 0u) {
            distinct_ax++;
            total_ax += full_st->op_counts[op];
        }
    }
    printf("  [Bucket 1] primitive_silicon_axioms_used (%u distinct, %u total uses):", distinct_ax,
           total_ax);
    if (distinct_ax == 0u) {
        fputs(" NONE\n", stdout);
    } else {
        putchar('\n');
        for (uint32_t op = 0x52u; op <= 0x70u; op++) {
            if (full_st->op_counts[op] > 0u) {
                printf("    - 0x%02x %s (x%u)\n", op, SILICON_AXIOM_NAMES[op - 0x52u],
                       full_st->op_counts[op]);
            }
        }
    }
    printf("  [Bucket 2] effective_axiom_mask=0x%016llx classical_axioms_used=",
           (unsigned long long)full_st->effective_axiom_mask);
    if (full_st->effective_axiom_mask == 0ULL) {
        fputs("NONE", stdout);
    } else {
        bool first = true;
        for (uint32_t b = 0u; b < 64u; b++) {
            if ((full_st->effective_axiom_mask >> b) & 1ULL) {
                if (!first)
                    putchar(',');
                if (b == 0u)
                    fputs("AX_LEM", stdout);
                else if (b == 1u)
                    fputs("AX_CHOICE", stdout);
                else
                    printf("AX_BIT_%u", b);
                first = false;
            }
        }
    }
    putchar('\n');
    printf("  [Statement Flags] has_wordslice_in_claim_type=%s has_w64_in_claim_type=%s "
           "has_silvm_in_claim_type=%s has_cubical_in_claim_type=%s "
           "has_explicit_lem_param_in_claim_type=%s lem_strength=%s\n",
           type_st->has_wordslice ? "true" : "false", type_st->has_w64 ? "true" : "false",
           type_st->has_silvm ? "true" : "false", type_st->has_cubical ? "true" : "false",
           type_st->has_explicit_lem_param ? "true" : "false",
           lem_strength_str(type_st->lem_strength));
    if (type_st->has_w64)
        fputs("  [WARNING] WORD64_IN_CLAIM_TYPE: potential mod-2^64 wraparound\n", stdout);
    if (type_st->has_wordslice)
        fputs("  [WARNING] WORDSLICE_IN_CLAIM_TYPE: finite WordSlice in claim statement\n", stdout);
    if (type_st->has_silvm)
        fputs("  [WARNING] SILVM_IN_CLAIM_TYPE: SilVM-0 semantics inside claim statement\n", stdout);
    if (type_st->lem_strength == LEM_TYPE_LEVEL && type_st->has_cubical)
        fputs("  [WARNING] STRONG_LEM_WITH_CUBICAL: type-level LEM_Prop co-occurs with Cubical "
              "ops (inconsistent with Univalence; use LEM_hProp)\n",
              stdout);
}

static void emit_text_report(const Slab *s, bool show_bodies, size_t max_chars) {
    char merkle_hex[65];
    hex_encode(s->merkle_root, 32u, merkle_hex);
    printf("=== SIV3_PP BINARY .SLAB AUDIT ===\n");
    printf("proto=0x%08x slab_caps=0x%016llx (%s) zone_a_len=%u file_len=%llu\n", s->proto,
           (unsigned long long)s->slab_caps,
           (s->slab_caps & 1ULL) ? "Module-B Cubical" : "Module-A", s->zone_a_len,
           (unsigned long long)s->file_len);
    printf("content_merkle_root=%s\n", merkle_hex);
    printf("imports=%u items=%u word_slice_arena_words=%u has_zone_b=%s\n", s->import_count,
           s->item_count, s->arena_word_count, s->has_zone_b ? "true" : "false");
    if (s->has_zone_b) {
        printf("zone_b_len=%u zone_b_merkle_ok=%s zone_b_tlv_count=%u\n", s->zone_b_len,
               s->zone_b_merkle_ok ? "true" : "false", s->zone_b_tlv_count);
    }

    if (s->import_count > 0u) {
        printf("\n--- IMPORT SIGNATURES (%u) ---\n", s->import_count);
        for (uint32_t i = 0u; i < s->import_count; i++) {
            const DagFrame *im = &s->imports[i];
            char cid_hex[65];
            hex_encode(im->cid, 32u, cid_hex);
            StrBuf tbuf, bbuf;
            sb_init(&tbuf, max_chars);
            pp_ref(s, im, (im->type_root << 2) | 0u, 0u, 0u, &tbuf);
            printf("%s#%u [%s, u=%u, rank=%u, nodes=%u, cid=%.16s]\n",
                   im->kind == 1u ? "def" : "thm", i,
                   im->kind == 1u ? "KIND_DEF" : "KIND_CLAIM", (unsigned)im->univ_arity, im->rank,
                   im->node_count, cid_hex);
            printf("  : %s\n", tbuf.data ? tbuf.data : "");
            if (im->has_body) {
                sb_init(&bbuf, max_chars);
                pp_ref(s, im, (im->body_root << 2) | 0u, 0u, 0u, &bbuf);
                printf("  := %s\n", bbuf.data ? bbuf.data : "");
                sb_free(&bbuf);
            }
            sb_free(&tbuf);
        }
    }

    printf("\n--- ITEMS (%u) ---\n", s->item_count);
    for (uint32_t k = 0u; k < s->item_count; k++) {
        const DagFrame *m = &s->items[k];
        char cid_hex[65];
        hex_encode(m->cid, 32u, cid_hex);
        AuditStats ts, fs;
        audit_item(s, k, &ts, &fs);
        StrBuf tbuf, bbuf;
        sb_init(&tbuf, max_chars);
        pp_ref(s, m, (m->type_root << 2) | 0u, 0u, 0u, &tbuf);
        printf("item#%u [%s, caps=0x%016llx, ax=0x%016llx, u=%u, nodes=%u, cid=%.16s]\n", k,
               m->kind == 1u ? "KIND_DEF" : "KIND_CLAIM", (unsigned long long)m->caps,
               (unsigned long long)m->axiom_mask, (unsigned)m->univ_arity, m->node_count, cid_hex);
        printf("  type : %s\n", tbuf.data ? tbuf.data : "");
        if (m->kind == 1u || show_bodies) {
            sb_init(&bbuf, max_chars);
            pp_ref(s, m, (m->body_root << 2) | 0u, 0u, 0u, &bbuf);
            printf("  body := %s\n", bbuf.data ? bbuf.data : "");
            sb_free(&bbuf);
        }
        print_audit_text(&ts, &fs);
        sb_free(&tbuf);
    }
}

int main(int argc, char **argv) {
    const char *slab_path = NULL;
    bool json_mode = false;
    bool show_bodies = false;
    size_t max_chars = DEFAULT_MAX_EXPR_CHARS;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--json") == 0) {
            json_mode = true;
        } else if (strcmp(argv[i], "--show-bodies") == 0) {
            show_bodies = true;
        } else if (strcmp(argv[i], "--max-expr-chars") == 0 && i + 1 < argc) {
            max_chars = (size_t)strtoull(argv[++i], NULL, 10);
        } else if (argv[i][0] != '-') {
            slab_path = argv[i];
        } else {
            fprintf(stderr, "Usage: siv3_pp <slab_path> [--json] [--show-bodies] [--max-expr-chars N]\n");
            return 2;
        }
    }
    if (!slab_path) {
        fprintf(stderr, "Usage: siv3_pp <slab_path> [--json] [--show-bodies] [--max-expr-chars N]\n");
        return 2;
    }

    Slab s;
    char err[256] = {0};
    if (!load_slab(slab_path, &s, err, sizeof(err))) {
        fprintf(stderr, "siv3_pp error: %s\n", err);
        free_slab(&s);
        return 1;
    }

    if (json_mode)
        emit_json_report(&s, show_bodies, max_chars);
    else
        emit_text_report(&s, show_bodies, max_chars);

    free_slab(&s);
    return 0;
}
