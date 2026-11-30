/* bb2_unit_check.c : Item-Core-0 / SLIR v1.0 reference checker. C99, no floats, no external libs.
 * gcc -std=c99 -O3 -Wall -Wextra -Werror -static -o bb2_unit_check.exe bb2_unit_check.c
 * Mirrors units/unit_core0.py (independent Python verifier): same rules, same check order, same error codes.
 * Every node is checked in one forward pass; typing rules are local lookups; no recursion in the checker.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <setjmp.h>

typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef int64_t i64;
static jmp_buf jb; static int ecode;
#define REJ(c) do { ecode = (c); longjmp(jb, 1); } while (0)
#define NEED(x, c) do { if (!(x)) REJ(c); } while (0)
#define N16(x) NEED((x), 16)

/* ------------------------------------------------------------ SHA-256 */
typedef struct { u32 s[8]; u64 len; u8 buf[64]; u32 nb; } Sha;
static const u32 KK[64] = {
 0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,
 0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
 0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,
 0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
 0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,
 0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
#define ROR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))
static void sha_blk(Sha *c, const u8 *p) {
  u32 w[64], a, b, d, e, f, g, h, cc, t1, t2; int i;
  for (i = 0; i < 16; i++) w[i] = ((u32)p[4*i] << 24) | ((u32)p[4*i+1] << 16) | ((u32)p[4*i+2] << 8) | p[4*i+3];
  for (i = 16; i < 64; i++) {
    u32 s0 = ROR(w[i-15], 7) ^ ROR(w[i-15], 18) ^ (w[i-15] >> 3), s1 = ROR(w[i-2], 17) ^ ROR(w[i-2], 19) ^ (w[i-2] >> 10);
    w[i] = w[i-16] + s0 + w[i-7] + s1;
  }
  a = c->s[0]; b = c->s[1]; cc = c->s[2]; d = c->s[3]; e = c->s[4]; f = c->s[5]; g = c->s[6]; h = c->s[7];
  for (i = 0; i < 64; i++) {
    t1 = h + (ROR(e, 6) ^ ROR(e, 11) ^ ROR(e, 25)) + ((e & f) ^ (~e & g)) + KK[i] + w[i];
    t2 = (ROR(a, 2) ^ ROR(a, 13) ^ ROR(a, 22)) + ((a & b) ^ (a & cc) ^ (b & cc));
    h = g; g = f; f = e; e = d + t1; d = cc; cc = b; b = a; a = t1 + t2;
  }
  c->s[0] += a; c->s[1] += b; c->s[2] += cc; c->s[3] += d; c->s[4] += e; c->s[5] += f; c->s[6] += g; c->s[7] += h;
}
static void sha_init(Sha *c) {
  static const u32 iv[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
  memcpy(c->s, iv, 32); c->len = 0; c->nb = 0;
}
static void sha_upd(Sha *c, const u8 *p, size_t n) {
  c->len += n;
  while (n) {
    u32 k = 64 - c->nb; if (k > n) k = (u32)n;
    memcpy(c->buf + c->nb, p, k); c->nb += k; p += k; n -= k;
    if (c->nb == 64) { sha_blk(c, c->buf); c->nb = 0; }
  }
}
static void sha_fin(Sha *c, u8 *out) {
  u64 bits = c->len * 8; u8 z = 0x80; int i;
  sha_upd(c, &z, 1); z = 0;
  while (c->nb != 56) sha_upd(c, &z, 1);
  for (i = 7; i >= 0; i--) { u8 t = (u8)(bits >> (8 * i)); sha_upd(c, &t, 1); }
  for (i = 0; i < 8; i++) { out[4*i] = (u8)(c->s[i] >> 24); out[4*i+1] = (u8)(c->s[i] >> 16); out[4*i+2] = (u8)(c->s[i] >> 8); out[4*i+3] = (u8)c->s[i]; }
}
static void sha(const u8 *p, size_t n, u8 *out) { Sha c; sha_init(&c); sha_upd(&c, p, n); sha_fin(&c, out); }

/* ------------------------------------------------------------ tags */
enum { SORT = 1, BVAR, FVAR, CONST, PI, LAM, APP, EQ, REFL, EQ_SYM, EQ_TRANS, CONGR_APP, CONGR_ARG, CAST, AND, AND_INTRO,
  AND_ELIM_L, AND_ELIM_R, IFF, IFF_INTRO, IFF_MP, IFF_MPR, AXIOM, PIRR, SUBST = 30, BIN_SCAN = 40, BIN_EQV,
  U64_LIT = 50, U64_STMT, CAYLEY, J_SORT = 60, J_FVAR, J_CONST, J_PI, J_LAM, J_APP, J_EQ, J_REFL, J_SYM, J_TRANS, J_CGARG,
  J_CGAPP, J_CAST, J_AND, J_ANDI, J_ANDL, J_ANDR, J_IFF, J_IFFI, J_IFFMP, J_IFFMPR, J_AXIOM, J_PROOFP, J_PIRR, J_PSYNC,
  J_U64, J_CAYLEY, EW_MAX = 24 };
static const char *const FKS[128] = {
  [SORT]="ZZZ",[BVAR]="IZZ",[FVAR]="IRZ",[CONST]="IZZ",[PI]="RRZ",[LAM]="RRR",[APP]="RRR",[EQ]="RRR",[REFL]="RRR",
  [EQ_SYM]="RZR",[EQ_TRANS]="RRR",[CONGR_APP]="RRR",[CONGR_ARG]="RRR",[CAST]="RRR",[AND]="RRZ",[AND_INTRO]="RRR",
  [AND_ELIM_L]="RZR",[AND_ELIM_R]="RZR",[IFF]="RRZ",[IFF_INTRO]="RRR",[IFF_MP]="RRR",[IFF_MPR]="RRR",[AXIOM]="RZZ",
  [PIRR]="RRR",[SUBST]="RRR",[BIN_SCAN]="IIZ",[BIN_EQV]="RRZ",[U64_LIT]="IIZ",[U64_STMT]="RRR",[CAYLEY]="IZZ",
  [J_SORT]="RRZ",[J_FVAR]="RRZ",[J_CONST]="RZZ",[J_PI]="RRR",[J_LAM]="RRR",[J_APP]="RRR",[J_EQ]="RRR",[J_REFL]="RRZ",
  [J_SYM]="RRZ",[J_TRANS]="RRR",[J_CGARG]="RRR",[J_CGAPP]="RRR",[J_CAST]="RRR",[J_AND]="RRR",[J_ANDI]="RRR",
  [J_ANDL]="RRZ",[J_ANDR]="RRZ",[J_IFF]="RRR",[J_IFFI]="RRR",[J_IFFMP]="RRR",[J_IFFMPR]="RRR",[J_AXIOM]="RRZ",
  [J_PROOFP]="RRZ",[J_PIRR]="RRR",[J_PSYNC]="RZI",[J_U64]="RZZ",[J_CAYLEY]="RZZ" };
static int metaok(int t) { return t == SORT || t == AXIOM || t == SUBST || t == U64_STMT || t == CAYLEY || t == J_PSYNC; }

/* ------------------------------------------------------------ state */
static u32 N, MC;
static u8 *TG, *FL; static u16 *ME; static u32 *A, *B, *C, *LBR, *JT, *JTY, *AUX, *RT, *RP;
static u64 *FVM, *MASK, *LAWM; static u8 (*H)[32];
static u32 *fb, *fa, *fk, *fr; static u32 fcap; static u32 nfacts;
static u32 *sortnode; /* 65536 */

static u32 hkey(u32 b, u32 a, u32 k) { u64 x = ((u64)b * 0x9E3779B1u) ^ ((u64)a * 0x85EBCA6Bu) ^ ((u64)k * 0xC2B2AE35u); x ^= x >> 15; return (u32)x & (fcap - 1); }
static i64 fget(u32 b, u32 a, u32 k) {
  u32 i = hkey(b, a, k);
  while (fr[i]) { if (fb[i] == b && fa[i] == a && fk[i] == k) return (i64)fr[i] - 1; i = (i + 1) & (fcap - 1); }
  return -1;
}
static void fput(u32 b, u32 a, u32 k, u32 r) {
  u32 i = hkey(b, a, k);
  while (fr[i]) { if (fb[i] == b && fa[i] == a && fk[i] == k) { if (fr[i] != r + 1) REJ(15); return; } i = (i + 1) & (fcap - 1); }
  fb[i] = b; fa[i] = a; fk[i] = k; fr[i] = r + 1; nfacts++;
}
static i64 sget(u32 b, u32 a, u32 k) { if (LBR[b] <= k) return (i64)b; return fget(b, a, k); }
#define IST(x, t) (TG[x] == (t))
static u32 jv(u32 x) { if (TG[x] < 60 || TG[x] >= 84) REJ(16); return x; }

static u64 u64op(u32 op, u64 x, u64 y) {
  u64 r = 0; int i;
  switch (op) {
    case 0: return x + y; case 1: return x - y; case 2: return x * y; case 3: return x & y; case 4: return x | y;
    case 5: return x ^ y; case 6: return y < 64 ? x << y : 0; case 7: return y < 64 ? x >> y : 0;
    case 8: return x == y; case 9: return x < y;
    default: for (i = 0; i < 64; i++) if ((y >> i) & 1) r ^= x << i; return r;
  }
}
/* BIN_SCAN decode */
static int scan_ok(u32 a, u32 b) {
  u32 ini = (b >> 16) & 3, ns = ((b >> 18) & 3) + 1, s, i;
  if (b >> 20) return 0;
  if (ini >= ns) return 0;
  for (s = 0; s < 4; s++) for (i = 0; i < 4; i++) {
    u32 nx = (a >> (2 * (s * 4 + i))) & 3, ot = (b >> (s * 4 + i)) & 1;
    if (s >= ns) { if (nx || ot) return 0; } else if (nx >= ns) return 0;
  }
  return 1;
}

/* ------------------------------------------------------------ judgement rules */
static u32 rt_, rT_; /* outputs */
#define OUT(x, y) do { rt_ = (x); rT_ = (y); return; } while (0)
static void jrule(u32 n, u32 tg, u32 a, u32 b, u32 c, u32 me, u32 prop) {
  u32 jf, jx, jc, jb2, jp, jq, jh, j1, j2, p, e, t2, x, X, Y, P, dom, pi, ee, h, ef, ex, i, j, lv;
  u64 bit;
  switch (tg) {
  case J_SORT:
    N16(IST(a, SORT) && IST(b, SORT));
    if (ME[b] != ME[a] + 1u) REJ(17);
    N16(ME[a] < 60000);
    OUT(a, b);
  case J_FVAR:
    N16(IST(a, FVAR)); jb2 = jv(b);
    N16(JT[jb2] == B[a] && IST(JTY[jb2], SORT));
    AUX[n] = ME[JTY[jb2]];
    OUT(a, B[a]);
  case J_CONST:
    N16(IST(a, CONST)); p = RP[A[a]];
    N16(p < n && JTY[p] == RT[A[a]] && TG[p] >= 60 && FVM[RT[A[a]]] == 0 && FVM[JT[p]] == 0);
    MASK[n] = MASK[p];
    OUT(a, RT[A[a]]);
  case J_PI:
    N16(IST(a, PI) && IST(b, J_FVAR)); jx = jv(b); jc = jv(c);
    x = JT[jx]; dom = JTY[jx];
    N16(A[a] == dom && sget(B[a], x, 0) == (i64)JT[jc]);
    bit = 1ull << (A[x] & 63);
    N16(!(FVM[B[a]] & bit) && !(FVM[A[a]] & bit));
    N16(IST(JTY[jc], SORT));
    i = AUX[jx]; j = ME[JTY[jc]]; lv = j == 0 ? 0 : (i > j ? i : j);
    N16(lv < 65536 && sortnode[lv] != 0xFFFFFFFFu);
    OUT(a, sortnode[lv]);
  case J_LAM:
    N16(IST(a, LAM) && IST(b, J_FVAR)); jx = jv(b); jb2 = jv(c);
    x = JT[jx]; dom = JTY[jx]; pi = C[a];
    N16(IST(pi, PI) && A[a] == dom && A[pi] == dom);
    N16(sget(B[a], x, 0) == (i64)JT[jb2] && sget(B[pi], x, 0) == (i64)JTY[jb2]);
    bit = 1ull << (A[x] & 63);
    N16(!(FVM[B[a]] & bit) && !(FVM[B[pi]] & bit));
    OUT(a, pi);
  case J_APP:
    N16(IST(a, APP)); jf = jv(b); jx = jv(c);
    N16(A[a] == JT[jf] && B[a] == JT[jx]);
    p = JTY[jf];
    N16(IST(p, PI) && JTY[jx] == A[p] && sget(B[p], B[a], 0) == (i64)C[a]);
    OUT(a, C[a]);
  case J_EQ:
    N16(IST(a, EQ)); j1 = jv(b); j2 = jv(c);
    N16(JTY[j1] == A[a] && JT[j1] == B[a] && JTY[j2] == A[a] && JT[j2] == C[a]);
    OUT(a, prop);
  case J_REFL:
    N16(IST(a, REFL)); jx = jv(b); e = C[a];
    N16(A[a] == JTY[jx] && B[a] == JT[jx] && IST(e, EQ) && A[e] == A[a] && B[e] == B[a] && C[e] == B[a]);
    OUT(a, e);
  case J_SYM:
    N16(IST(a, EQ_SYM)); jp = jv(b); e = JTY[jp]; t2 = C[a];
    N16(A[a] == JT[jp] && IST(e, EQ) && IST(t2, EQ));
    N16(A[t2] == A[e] && B[t2] == C[e] && C[t2] == B[e]);
    OUT(a, t2);
  case J_TRANS:
    N16(IST(a, EQ_TRANS)); j1 = jv(b); j2 = jv(c); e = JTY[j1]; ee = JTY[j2]; t2 = C[a];
    N16(A[a] == JT[j1] && B[a] == JT[j2] && IST(e, EQ) && IST(ee, EQ) && IST(t2, EQ));
    N16(A[e] == A[ee] && C[e] == B[ee] && A[t2] == A[e] && B[t2] == B[e] && C[t2] == C[ee]);
    OUT(a, t2);
  case J_CGARG:
    N16(IST(a, CONGR_ARG)); jf = jv(b); jq = jv(c); p = JTY[jf]; e = JTY[jq]; t2 = C[a];
    N16(A[a] == JT[jf] && B[a] == JT[jq] && IST(p, PI) && LBR[B[p]] == 0 && IST(e, EQ) && A[e] == A[p]);
    N16(IST(t2, EQ) && A[t2] == B[p]);
    X = B[t2]; Y = C[t2];
    N16(IST(X, APP) && IST(Y, APP) && A[X] == A[a] && B[X] == B[e] && C[X] == B[p]);
    N16(A[Y] == A[a] && B[Y] == C[e] && C[Y] == B[p]);
    OUT(a, t2);
  case J_CGAPP:
    N16(IST(a, CONGR_APP)); jf = jv(b); jq = jv(c); ef = JTY[jf]; ex = JTY[jq]; t2 = C[a];
    N16(A[a] == JT[jf] && B[a] == JT[jq] && IST(ef, EQ) && IST(ex, EQ));
    P = A[ef];
    N16(IST(P, PI) && LBR[B[P]] == 0 && A[ex] == A[P] && IST(t2, EQ) && A[t2] == B[P]);
    X = B[t2]; Y = C[t2];
    N16(IST(X, APP) && IST(Y, APP) && A[X] == B[ef] && B[X] == B[ex] && C[X] == B[P]);
    N16(A[Y] == C[ef] && B[Y] == C[ex] && C[Y] == B[P]);
    OUT(a, t2);
  case J_CAST:
    N16(IST(a, CAST)); jh = jv(b); jq = jv(c); ee = JTY[jq];
    N16(A[a] == JT[jh] && B[a] == JT[jq] && IST(ee, EQ) && IST(A[ee], SORT));
    N16(JTY[jh] == B[ee] && C[a] == C[ee]);
    OUT(a, C[ee]);
  case J_AND: case J_IFF:
    N16(IST(a, tg == J_AND ? AND : IFF)); jp = jv(b); jq = jv(c);
    N16(JTY[jp] == prop && JTY[jq] == prop && A[a] == JT[jp] && B[a] == JT[jq]);
    OUT(a, prop);
  case J_ANDI:
    N16(IST(a, AND_INTRO)); jp = jv(b); jq = jv(c); t2 = C[a];
    N16(A[a] == JT[jp] && B[a] == JT[jq] && IST(t2, AND) && A[t2] == JTY[jp] && B[t2] == JTY[jq]);
    OUT(a, t2);
  case J_ANDL: case J_ANDR:
    N16(IST(a, tg == J_ANDL ? AND_ELIM_L : AND_ELIM_R)); jh = jv(b); h = JTY[jh];
    N16(A[a] == JT[jh] && IST(h, AND) && C[a] == (tg == J_ANDL ? A[h] : B[h]));
    OUT(a, C[a]);
  case J_IFFI:
    N16(IST(a, IFF_INTRO)); j1 = jv(b); j2 = jv(c); e = JTY[j1]; ee = JTY[j2]; t2 = C[a];
    N16(A[a] == JT[j1] && B[a] == JT[j2] && IST(e, PI) && IST(ee, PI) && LBR[B[e]] == 0 && LBR[B[ee]] == 0);
    N16(A[ee] == B[e] && B[ee] == A[e] && IST(t2, IFF) && A[t2] == A[e] && B[t2] == B[e]);
    OUT(a, t2);
  case J_IFFMP: case J_IFFMPR:
    N16(IST(a, tg == J_IFFMP ? IFF_MP : IFF_MPR)); jh = jv(b); jp = jv(c); h = JTY[jh];
    N16(A[a] == JT[jh] && B[a] == JT[jp] && IST(h, IFF));
    if (tg == J_IFFMP) { N16(JTY[jp] == A[h] && C[a] == B[h]); } else { N16(JTY[jp] == B[h] && C[a] == A[h]); }
    OUT(a, C[a]);
  case J_AXIOM:
    N16(IST(a, AXIOM)); jb2 = jv(b);
    N16(A[a] == JT[jb2] && IST(JTY[jb2], SORT));
    MASK[n] |= 1ull << ME[a];
    OUT(a, A[a]);
  case J_PROOFP:
    jp = jv(a); jq = jv(b);
    N16(JTY[jp] == JT[jq] && JTY[jq] == prop);
    AUX[n] = 1;
    OUT(JT[jp], JTY[jp]);
  case J_PIRR:
    N16(IST(a, PIRR) && IST(b, J_PROOFP)); jq = jv(c); t2 = C[a]; P = JTY[b];
    N16(A[a] == JT[b] && B[a] == JT[jq] && JTY[jq] == P && IST(t2, EQ));
    N16(A[t2] == P && B[t2] == A[a] && C[t2] == B[a]);
    OUT(a, t2);
  case J_PSYNC: {
    u32 M1, M2, a1, b1, a2, b2, i1, i2, s1, s2, w = c, pp, ss, law;
    NEED(IST(a, BIN_EQV), 22);
    if (w >> 16) REJ(22);
    M1 = A[a]; M2 = B[a]; a1 = A[M1]; b1 = B[M1]; a2 = A[M2]; b2 = B[M2];
    i1 = (b1 >> 16) & 3; s1 = ((b1 >> 18) & 3) + 1; i2 = (b2 >> 16) & 3; s2 = ((b2 >> 18) & 3) + 1;
    if (!((w >> (i1 * 4 + i2)) & 1)) REJ(22);
    for (pp = 0; pp < 16; pp++) if ((w >> pp) & 1) {
      u32 xs = pp / 4, ys = pp % 4;
      if (xs >= s1 || ys >= s2) REJ(22);
      for (ss = 0; ss < 4; ss++) {
        if (((b1 >> (xs * 4 + ss)) & 1) != ((b2 >> (ys * 4 + ss)) & 1)) REJ(22);
        if (!((w >> (((a1 >> (2 * (xs * 4 + ss))) & 3) * 4 + ((a2 >> (2 * (ys * 4 + ss))) & 3))) & 1)) REJ(22);
      }
    }
    law = me;
    if (law > 1) REJ(21);
    if (law == 1) {
      if (s1 != s2 || i1 != i2) REJ(21);
      for (ss = 0; ss < s1; ss++) for (pp = 0; pp < 4; pp++) {
        u32 sw = ((pp & 1) << 1) | (pp >> 1);
        if (((a2 >> (2 * (ss * 4 + pp))) & 3) != ((a1 >> (2 * (ss * 4 + sw))) & 3)) REJ(21);
        if (((b2 >> (ss * 4 + pp)) & 1) != ((b1 >> (ss * 4 + sw)) & 1)) REJ(21);
      }
    }
    LAWM[n] = law;
    OUT(a, a);
  }
  case J_U64:
    NEED(IST(a, U64_STMT), 23);
    if (u64op(ME[a], (u64)A[A[a]] | ((u64)B[A[a]] << 32), (u64)A[B[a]] | ((u64)B[B[a]] << 32)) !=
        ((u64)A[C[a]] | ((u64)B[C[a]] << 32))) REJ(23);
    OUT(a, a);
  case J_CAYLEY: {
    u32 nn, tb, ii, jj, kk, es = 0, ei = 0, ok;
    NEED(IST(a, CAYLEY), 24);
    nn = ME[a]; tb = A[a];
    if (nn * nn < 16 && (tb >> (2 * nn * nn))) REJ(24);
#define CT(i_, j_) ((tb >> (2 * ((i_) * nn + (j_)))) & 3)
    for (ii = 0; ii < nn; ii++) for (jj = 0; jj < nn; jj++) if (CT(ii, jj) >= nn) REJ(24);
    for (ii = 0; ii < nn; ii++) for (jj = 0; jj < nn; jj++) for (kk = 0; kk < nn; kk++)
      if (CT(CT(ii, jj), kk) != CT(ii, CT(jj, kk))) REJ(24);
    for (ii = 0; ii < nn && !es; ii++) {
      ok = 1;
      for (jj = 0; jj < nn; jj++) if (CT(ii, jj) != jj || CT(jj, ii) != jj) ok = 0;
      if (ok) { es = 1; ei = ii; }
    }
    if (!es) REJ(24);
    for (ii = 0; ii < nn; ii++) {
      ok = 0;
      for (jj = 0; jj < nn; jj++) if (CT(ii, jj) == ei && CT(jj, ii) == ei) ok = 1;
      if (!ok) REJ(24);
    }
    OUT(a, a);
  }
  default: REJ(10);
  }
}

/* ------------------------------------------------------------ container */
static u16 rd16(const u8 *p) { return (u16)(p[0] | (p[1] << 8)); }
static u32 rd32(const u8 *p) { return (u32)p[0] | ((u32)p[1] << 8) | ((u32)p[2] << 16) | ((u32)p[3] << 24); }
static u64 rd64(const u8 *p) { return (u64)rd32(p) | ((u64)rd32(p + 4) << 32); }
static u64 al8(u64 x) { return (x + 7) & ~(u64)7; }
static void wr32(u8 *p, u32 v) { p[0] = (u8)v; p[1] = (u8)(v >> 8); p[2] = (u8)(v >> 16); p[3] = (u8)(v >> 24); }
static int allzero(const u8 *p, u64 n) { while (n--) if (*p++) return 0; return 1; }

static void check(const u8 *d, u64 L, u64 *axm_out) {
  static const u32 SECN[6] = {1, 1, 2, 4, 4, 4};
  u64 caps, axm, dir_off, total, arena, off = 320, so[8], sn[8], allm = 0; u32 sc, mc, i, n, k; u8 h32[32], magic[8] = {'M','O','T','E',0,0,1,0};
  if (L < 128) REJ(1);
  if (memcmp(d, magic, 8)) REJ(2);
  if (rd16(d + 8) != 1 || rd16(d + 10) != 0 || rd16(d + 12) != 1 || rd16(d + 14) != 0) REJ(3);
  caps = rd64(d + 16); axm = rd64(d + 24); dir_off = rd64(d + 32); sc = rd32(d + 40); mc = rd32(d + 44);
  total = rd64(d + 48); arena = rd64(d + 56);
  if (caps) REJ(4);
  if (total != L || (L & 7)) REJ(5);
  { Sha c; u8 z[32] = {0}; sha_init(&c); sha_upd(&c, d, 96); sha_upd(&c, z, 32); sha_upd(&c, d + 128, (size_t)(L - 128)); sha_fin(&c, h32); }
  if (memcmp(h32, d + 96, 32)) REJ(6);
  if (dir_off != 128 || sc != 8 || L < 320) REJ(8);
  N = 0;
  for (i = 0; i < 8; i++) {
    const u8 *e = d + 128 + 24 * i; u32 kind = rd32(e), cnt = rd32(e + 4); u64 o = rd64(e + 8), nb = rd64(e + 16);
    if (kind != i + 1) REJ(8);
    if (i == 0) N = cnt;
    if (i < 6) { if (cnt != N || nb != (u64)N * SECN[i]) REJ(9); }
    else if (i == 6) { if (cnt != mc || nb != 96ull * mc) REJ(9); }
    else if (nb != cnt) REJ(9);
    if (o != off || o + nb > L) REJ(9);
    if (!allzero(d + o + nb, al8(o + nb) - (o + nb))) REJ(9);
    so[i] = o; sn[i] = nb; off = al8(o + nb);
  }
  if (off != total || N < 1 || arena != 16ull * N) REJ(9);
  sha(d + 320, (size_t)(total - 320), h32);
  if (memcmp(h32, d + 64, 32)) REJ(7);
  MC = mc;
  TG = malloc(N); FL = malloc(N); ME = malloc(2u * N); A = malloc(4u * (size_t)N); B = malloc(4u * (size_t)N); C = malloc(4u * (size_t)N);
  LBR = calloc(N, 4); JT = calloc(N, 4); JTY = calloc(N, 4); AUX = calloc(N, 4); FVM = calloc(N, 8); MASK = calloc(N, 8);
  LAWM = calloc(N, 8); RT = calloc(mc + 1, 4); RP = calloc(mc + 1, 4); H = malloc(32u * (size_t)N);
  sortnode = malloc(65536u * 4);
  fcap = 16; while (fcap < 4u * N) fcap <<= 1;
  fb = calloc(fcap, 4); fa = calloc(fcap, 4); fk = calloc(fcap, 4); fr = calloc(fcap, 4);
  if (!TG || !FL || !ME || !A || !B || !C || !LBR || !JT || !JTY || !AUX || !FVM || !MASK || !LAWM || !RT || !RP || !H || !sortnode || !fb || !fa || !fk || !fr) REJ(9);
  memset(sortnode, 0xFF, 65536u * 4);
  memcpy(TG, d + so[0], N); memcpy(FL, d + so[1], N);
  for (n = 0; n < N; n++) { ME[n] = rd16(d + so[2] + 2u * n); A[n] = rd32(d + so[3] + 4u * n); B[n] = rd32(d + so[4] + 4u * n); C[n] = rd32(d + so[5] + 4u * n); }
  for (k = 0; k < mc; k++) {
    const u8 *e = d + so[6] + 96u * k;
    if (!allzero(e + 88, 8)) REJ(18);
    RT[k] = rd32(e + 80); RP[k] = rd32(e + 84);
  }
  { u64 z = 0; for (u64 q = 0; q < sn[7]; q++) if (d[so[7] + q] == 0) z++; if (z != mc) REJ(25); }
  for (k = 0; k < mc; k++) if (RT[k] >= N || RP[k] >= N) REJ(18);

  for (n = 0; n < N; n++) {
    u32 tg = TG[n], a = A[n], b = B[n], c = C[n], v[3], j; const char *fk_ = (tg < 128) ? FKS[tg] : 0; u32 refs[3], nr = 0;
    if (!fk_) REJ(10);
    if (FL[n] != 0 || (ME[n] != 0 && !metaok((int)tg))) REJ(11);
    v[0] = a; v[1] = b; v[2] = c;
    for (j = 0; j < 3; j++) {
      if (fk_[j] == 'Z' && v[j] != 0) REJ(11);
      if (fk_[j] == 'R') { if (v[j] >= n) REJ(12); refs[nr++] = v[j]; }
    }
    if (tg < 60) {
      if (tg == BVAR) { if (a >= (1u << 20)) REJ(13); LBR[n] = a + 1; }
      else if (tg != SUBST) {
        u32 m = 0, t;
        if (tg == PI || tg == LAM) {
          m = LBR[a]; t = LBR[b] > 0 ? LBR[b] - 1 : 0; if (t > m) m = t;
          if (tg == LAM && LBR[c] > m) m = LBR[c];
        } else for (j = 0; j < nr; j++) if (LBR[refs[j]] > m) m = LBR[refs[j]];
        LBR[n] = m;
      }
      if (tg != SUBST) for (j = 0; j < nr; j++) FVM[n] |= FVM[refs[j]];
    } else for (j = 0; j < nr; j++) MASK[n] |= MASK[refs[j]];
    if (tg == FVAR) {
      u64 bit = 1ull << (a & 63);
      NEED(LBR[b] == 0, 26); NEED(!(FVM[b] & bit), 26);
      FVM[n] |= bit;
    } else if (tg == CONST) {
      if (a >= mc) REJ(13);
      if (RT[a] >= n) REJ(13);
    } else if (tg == SORT) {
      if (sortnode[ME[n]] != 0xFFFFFFFFu) REJ(14);
      sortnode[ME[n]] = n;
    } else if (tg == SUBST) {
      u32 body = a, arg = b, res = c, kk = ME[n], bt;
      if (!(TG[body] >= 1 && TG[body] <= EW_MAX) || LBR[arg] != 0 || LBR[body] > kk + 1) REJ(15);
      if (LBR[body] <= kk) { if (res != body) REJ(15); }
      else if (TG[body] == BVAR) { if (!(A[body] == kk && res == arg)) REJ(15); }
      else {
        if (TG[res] != TG[body] || ME[res] != ME[body]) REJ(15);
        bt = TG[body];
        for (j = 0; j < 3; j++) {
          u32 bf = j == 0 ? A[body] : j == 1 ? B[body] : C[body], rf = j == 0 ? A[res] : j == 1 ? B[res] : C[res];
          if (FKS[bt][j] == 'R') {
            u32 k2 = ((bt == PI || bt == LAM) && j == 1) ? kk + 1 : kk;
            i64 r = sget(bf, arg, k2);
            if (r < 0 || (u32)r != rf) REJ(15);
          } else if (bf != rf) REJ(15);
        }
      }
      fput(body, arg, kk, res);
    } else if (tg == BIN_SCAN) { if (!scan_ok(a, b)) REJ(22); }
    else if (tg == BIN_EQV) { if (TG[a] != BIN_SCAN || TG[b] != BIN_SCAN) REJ(22); }
    else if (tg == U64_STMT) { if (ME[n] > 10 || TG[a] != U64_LIT || TG[b] != U64_LIT || TG[c] != U64_LIT) REJ(23); }
    else if (tg == CAYLEY) { if (!(ME[n] >= 1 && ME[n] <= 4)) REJ(24); }
    else if (tg == AXIOM) { if (ME[n] >= 64) REJ(16); }
    else if (tg >= 60) {
      if (n == 0) REJ(14);
      if (sortnode[0] == 0xFFFFFFFFu) REJ(14);
      jrule(n, tg, a, b, c, ME[n], sortnode[0]);
      JT[n] = rt_; JTY[n] = rT_;
      if (LBR[JT[n]] != 0 || LBR[JTY[n]] != 0) REJ(16);
    }
    if (n == 0 && !(tg == SORT && ME[0] == 0)) REJ(14);
  }
  /* hashes */
  for (n = 0; n < N; n++) {
    u8 buf[3 + 1 + 2 + 96]; u32 pos = 0, j; u32 vv[3];
    buf[pos++] = 0x4E; buf[pos++] = TG[n]; buf[pos++] = FL[n]; buf[pos++] = (u8)ME[n]; buf[pos++] = (u8)(ME[n] >> 8);
    vv[0] = A[n]; vv[1] = B[n]; vv[2] = C[n];
    for (j = 0; j < 3; j++) {
      char kd = FKS[TG[n]][j];
      if (kd == 'R') { memcpy(buf + pos, H[vv[j]], 32); pos += 32; }
      else if (TG[n] == CONST && j == 0) {
        u8 t[35]; memcpy(t, "SIG", 3); memcpy(t + 3, H[RT[vv[j]]], 32); sha(t, 35, buf + pos); pos += 32;
      } else { wr32(buf + pos, vv[j]); pos += 4; }
    }
    sha(buf, pos, H[n]);
  }
  for (k = 0; k < mc; k++) {
    const u8 *e = d + so[6] + 96u * k; u32 t = RT[k], p = RP[k]; u8 sg[32], bd[32], t1[35], t2[99];
    if (TG[p] < 60) REJ(18);
    if (JTY[p] != t) REJ(18);
    if (LBR[t] != 0 || FVM[t] != 0 || FVM[JT[p]] != 0) REJ(27);
    if (rd64(e + 64) != MASK[p]) REJ(19);
    if (rd64(e + 72) != LAWM[p]) REJ(21);
    memcpy(t1, "SIG", 3); memcpy(t1 + 3, H[t], 32); sha(t1, 35, sg);
    memcpy(t2, "BODY", 4); memcpy(t2 + 4, sg, 32); memcpy(t2 + 36, H[p], 32); sha(t2, 68, bd);
    if (memcmp(e, sg, 32) || memcmp(e + 32, bd, 32)) REJ(20);
    allm |= rd64(e + 64);
  }
  if (axm != allm) REJ(19);
  *axm_out = axm;
}

static u64 axm_g; static u32 onodes, oitems;
static int run_one(const u8 *buf, u64 len) {
  int code;
  N = MC = 0; nfacts = 0;
  TG = 0; FL = 0; ME = 0; A = B = C = LBR = JT = JTY = AUX = RT = RP = sortnode = 0; FVM = MASK = LAWM = 0; H = 0; fb = fa = fk = fr = 0;
  code = setjmp(jb);
  if (code == 0) { check(buf, len, &axm_g); onodes = N; oitems = MC; }
  free(TG); free(FL); free(ME); free(A); free(B); free(C); free(LBR); free(JT); free(JTY); free(AUX); free(RT); free(RP);
  free(sortnode); free(FVM); free(MASK); free(LAWM); free(H); free(fb); free(fa); free(fk); free(fr);
  return code == 0 ? 0 : ecode;
}

int main(int argc, char **argv) {
  int a, rc = 0;
  if (argc < 2) { fprintf(stderr, "usage: bb2_unit_check FILE.mpak [FILE...]\n"); return 2; }
  for (a = 1; a < argc; a++) {
    FILE *f = fopen(argv[a], "rb"); u8 *buf = 0; long len = 0; int code;
    if (argc > 2) printf("%s\t", argv[a]);
    if (f) {
      fseek(f, 0, SEEK_END); len = ftell(f); fseek(f, 0, SEEK_SET);
      buf = malloc((size_t)len + 1);
      if (buf && fread(buf, 1, (size_t)len, f) != (size_t)len) { free(buf); buf = 0; }
      fclose(f);
    }
    if (!buf) { printf("REJECT code=1\n"); rc = 1; continue; }
    axm_g = 0;
    code = run_one(buf, (u64)len);
    if (code == 0) {
      /* N and MC were freed with state; re-read from the verified header */
      printf("OK nodes=%u items=%u axiom_mask=0x%016llx\n", onodes, oitems, (unsigned long long)axm_g);
    } else { printf("REJECT code=%d\n", code); rc = 1; }
    free(buf);
  }
  return rc;
}
