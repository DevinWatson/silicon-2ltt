"""Item-Core-0 / SLIR v1.0: pack format, independent Python reference verifier, and proof builder.
Zero floats. No Lean. Mirror of check/bb2_unit_check.c (same rules, same error codes).

Design (see spec/BB2_UNIT_CORE0_BRIDGE.md):
  * 16-byte SoA DAG nodes (tag u8, flags u8, meta u16, a/b/c u32), children strictly < self id.
  * Terms are plain locally-nameless syntax (BVAR/FVAR); typing is established by judgement
    nodes (tags >= 60) that reference premises; every rule is local, non-recursive, O(1).
  * Substitution is certified by SUBST fact nodes (memoised per node), never recomputed in the TCB.
"""
import hashlib, struct, sys

MAGIC = b"ITEM\x00\x00\x01\x00"
SPEC = [
    ('SORT', 1, 'ZZZ', 1), ('BVAR', 2, 'IZZ', 0), ('FVAR', 3, 'IRZ', 0), ('CONST', 4, 'IZZ', 0),
    ('PI', 5, 'RRZ', 0), ('LAM', 6, 'RRR', 0), ('APP', 7, 'RRR', 0), ('EQ', 8, 'RRR', 0),
    ('REFL', 9, 'RRR', 0), ('EQ_SYM', 10, 'RZR', 0), ('EQ_TRANS', 11, 'RRR', 0),
    ('CONGR_APP', 12, 'RRR', 0), ('CONGR_ARG', 13, 'RRR', 0), ('CAST', 14, 'RRR', 0),
    ('AND', 15, 'RRZ', 0), ('AND_INTRO', 16, 'RRR', 0), ('AND_ELIM_L', 17, 'RZR', 0),
    ('AND_ELIM_R', 18, 'RZR', 0), ('IFF', 19, 'RRZ', 0), ('IFF_INTRO', 20, 'RRR', 0),
    ('IFF_MP', 21, 'RRR', 0), ('IFF_MPR', 22, 'RRR', 0), ('AXIOM', 23, 'RZZ', 1), ('PIRR', 24, 'RRR', 0),
    ('SUBST', 30, 'RRR', 1),
    ('BIN_SCAN', 40, 'IIZ', 0), ('BIN_EQV', 41, 'RRZ', 0),
    ('U64_LIT', 50, 'IIZ', 0), ('U64_STMT', 51, 'RRR', 1), ('CAYLEY', 52, 'IZZ', 1),
    ('J_SORT', 60, 'RRZ', 0), ('J_FVAR', 61, 'RRZ', 0), ('J_CONST', 62, 'RZZ', 0), ('J_PI', 63, 'RRR', 0),
    ('J_LAM', 64, 'RRR', 0), ('J_APP', 65, 'RRR', 0), ('J_EQ', 66, 'RRR', 0), ('J_REFL', 67, 'RRZ', 0),
    ('J_SYM', 68, 'RRZ', 0), ('J_TRANS', 69, 'RRR', 0), ('J_CGARG', 70, 'RRR', 0), ('J_CGAPP', 71, 'RRR', 0),
    ('J_CAST', 72, 'RRR', 0), ('J_AND', 73, 'RRR', 0), ('J_ANDI', 74, 'RRR', 0), ('J_ANDL', 75, 'RRZ', 0),
    ('J_ANDR', 76, 'RRZ', 0), ('J_IFF', 77, 'RRR', 0), ('J_IFFI', 78, 'RRR', 0), ('J_IFFMP', 79, 'RRR', 0),
    ('J_IFFMPR', 80, 'RRR', 0), ('J_AXIOM', 81, 'RRZ', 0), ('J_PROOFP', 82, 'RRZ', 0),
    ('J_PIRR', 83, 'RRR', 0), ('J_PSYNC', 84, 'RZI', 1), ('J_U64', 85, 'RZZ', 0), ('J_CAYLEY', 86, 'RZZ', 0),
]
G = {n: t for n, t, _, _ in SPEC}
globals().update(G)
FK = {t: f for _, t, f, _ in SPEC}
METAOK = {t for _, t, _, m in SPEC if m}
EW_MAX = 24  # tags 1..24 are explicit-witness dependent core terms
OPS = ['ADD', 'SUB', 'MUL', 'AND', 'OR', 'XOR', 'SHL', 'SHR', 'EQ', 'LT', 'CLMUL']
M64 = (1 << 64) - 1
SEC_N = [1, 1, 2, 4, 4, 4]


class Rej(Exception):
    def __init__(self, code, msg=''):
        Exception.__init__(self, msg)
        self.code = code


def rej(code, msg=''):
    raise Rej(code, msg)


def sha(b):
    return hashlib.sha256(b).digest()


def al8(x):
    return (x + 7) & ~7


def u64op(op, x, y):
    if op == 0: return (x + y) & M64
    if op == 1: return (x - y) & M64
    if op == 2: return (x * y) & M64
    if op == 3: return x & y
    if op == 4: return x | y
    if op == 5: return x ^ y
    if op == 6: return (x << y) & M64 if y < 64 else 0
    if op == 7: return x >> y if y < 64 else 0
    if op == 8: return 1 if x == y else 0
    if op == 9: return 1 if x < y else 0
    if op == 10:
        r = 0
        for i in range(64):
            if (y >> i) & 1: r ^= (x << i) & M64
        return r
    return None


def scan_dec(m, bq=None):
    """decode BIN_SCAN node fields (a,b) -> (nxt(s,i), out(s,i), init, nstates)."""
    a, b = m
    return (lambda s, i: (a >> (2 * (s * 4 + i))) & 3, lambda s, i: (b >> (s * 4 + i)) & 1,
            (b >> 16) & 3, ((b >> 18) & 3) + 1)


def scan_ok(a, b):
    if b >> 20: return False
    nx, ot, ini, ns = scan_dec((a, b))
    if ini >= ns: return False
    for s in range(4):
        for i in range(4):
            if s >= ns:
                if nx(s, i) or ot(s, i): return False
            elif nx(s, i) >= ns: return False
    return True


def node_hashes(N, TG, FL, ME, A, B, C, rt):
    h = []
    for n in range(N):
        tg = TG[n]
        buf = bytes([0x4E, tg, FL[n]]) + struct.pack('<H', ME[n])
        for j, v in enumerate((A[n], B[n], C[n])):
            k = FK[tg][j]
            if k == 'R': buf += h[v]
            elif tg == CONST and j == 0: buf += sha(b'SIG' + h[rt[v]])
            else: buf += struct.pack('<I', v)
        h.append(sha(buf))
    return h


def cids(h, rt, rp):
    sig = [sha(b'SIG' + h[t]) for t in rt]
    body = [sha(b'BODY' + sig[k] + h[rp[k]]) for k in range(len(rt))]
    return sig, body


# ---------------------------------------------------------------- verifier
def verify(data):
    """returns (ok, code, info)"""
    try:
        return True, 0, _verify(data)
    except Rej as e:
        return False, e.code, str(e)


def fmt(ok, code, info):
    if ok:
        return "OK nodes=%d items=%d axiom_mask=0x%016x" % (info['nodes'], info['units'], info['axiom_mask'])
    return "REJECT code=%d" % code


def _verify(d):
    L = len(d)
    if L < 128: rej(1)
    if d[0:8] != MAGIC: rej(2)
    if struct.unpack_from('<HHHH', d, 8) != (1, 0, 1, 0): rej(3)
    caps, axm, dir_off, sc, mc, total, arena = struct.unpack_from('<QQQIIQQ', d, 16)
    if caps != 0: rej(4)
    if total != L or L % 8: rej(5)
    if sha(d[:96] + b'\0' * 32 + d[128:]) != d[96:128]: rej(6)
    if dir_off != 128 or sc != 8 or L < 320: rej(8)
    off = 320
    secs = []
    N = 0
    for i in range(8):
        kind, cnt, o, nb = struct.unpack_from('<IIQQ', d, 128 + 24 * i)
        if kind != i + 1: rej(8)
        if i == 0: N = cnt
        if i < 6:
            if cnt != N or nb != N * SEC_N[i]: rej(9)
        elif i == 6:
            if cnt != mc or nb != 96 * mc: rej(9)
        elif nb != cnt: rej(9)
        if o != off or o + nb > L: rej(9)
        if any(d[o + nb:al8(o + nb)]): rej(9)
        secs.append((o, nb))
        off = al8(o + nb)
    if off != total or N < 1 or arena != 16 * N: rej(9)
    if sha(d[320:total]) != d[64:96]: rej(7)
    o = secs[0][0]; TG = list(d[o:o + N])
    o = secs[1][0]; FL = list(d[o:o + N])
    o = secs[2][0]; ME = list(struct.unpack_from('<%dH' % N, d, o))
    o = secs[3][0]; A = list(struct.unpack_from('<%dI' % N, d, o))
    o = secs[4][0]; B = list(struct.unpack_from('<%dI' % N, d, o))
    o = secs[5][0]; C = list(struct.unpack_from('<%dI' % N, d, o))
    o = secs[6][0]
    ent = []
    for k in range(mc):
        e = d[o + 96 * k:o + 96 * k + 96]
        if any(e[88:]): rej(18)
        ent.append((e[:32], e[32:64]) + struct.unpack_from('<QQII', e, 64))
    o, nb = secs[7]
    if d[o:o + nb].count(0) != mc: rej(25)
    rt = [e[4] for e in ent]; rp = [e[5] for e in ent]
    for k in range(mc):
        if rt[k] >= N or rp[k] >= N: rej(18)
    lbr = [0] * N; fvm = [0] * N; mask = [0] * N; jt = [0] * N; jT = [0] * N; aux = [0] * N; lawm = [0] * N
    facts = {}
    sortnode = {}

    def sget(body, arg, k):
        if lbr[body] <= k: return body
        return facts.get((body, arg, k))

    def jv(x):
        if TG[x] < 60 or TG[x] >= 84: rej(16)
        return x

    def need(c, code=16):
        if not c: rej(code)

    def isT(x, tg): return TG[x] == tg

    for n in range(N):
        tg = TG[n]
        fk = FK.get(tg)
        if fk is None: rej(10)
        if FL[n] != 0 or (ME[n] != 0 and tg not in METAOK): rej(11)
        a, b, c = A[n], B[n], C[n]
        for j, v in enumerate((a, b, c)):
            if fk[j] == 'Z' and v != 0: rej(11)
            if fk[j] == 'R' and v >= n: rej(12)
        # lbr / fvm / mask
        refs = [v for j, v in enumerate((a, b, c)) if fk[j] == 'R']
        if tg < 60:
            if tg == BVAR:
                if a >= (1 << 20): rej(13)
                lbr[n] = a + 1
            elif tg in (PI, LAM):
                lbr[n] = max(lbr[a], max(lbr[b] - 1, 0), lbr[c] if tg == LAM else 0)
            elif tg not in (SUBST,):
                lbr[n] = max([lbr[v] for v in refs] + [0])
            if tg not in (SUBST,):
                for v in refs: fvm[n] |= fvm[v]
        else:
            for v in refs: mask[n] |= mask[v]
        if tg == FVAR:
            bit = 1 << (a & 63)
            need(lbr[b] == 0, 26); need(not (fvm[b] & bit), 26)
            fvm[n] |= bit
        elif tg == CONST:
            if a >= mc: rej(13)
            if rt[a] >= n: rej(13)
        elif tg == SORT:
            if ME[n] in sortnode: rej(14)
            sortnode[ME[n]] = n
        elif tg == SUBST:
            body, arg, res, k = a, b, c, ME[n]
            if not (1 <= TG[body] <= EW_MAX) or lbr[arg] != 0 or lbr[body] > k + 1: rej(15)
            if lbr[body] <= k:
                if res != body: rej(15)
            elif TG[body] == BVAR:
                if not (A[body] == k and res == arg): rej(15)
            else:
                if TG[res] != TG[body] or ME[res] != ME[body]: rej(15)
                bt = TG[body]
                for j in range(3):
                    bf = (A[body], B[body], C[body])[j]; rf = (A[res], B[res], C[res])[j]
                    if FK[bt][j] == 'R':
                        kk = k + 1 if (bt in (PI, LAM) and j == 1) else k
                        r = sget(bf, arg, kk)
                        if r is None or r != rf: rej(15)
                    elif bf != rf: rej(15)
            key = (body, arg, k)
            if key in facts and facts[key] != res: rej(15)
            facts[key] = res
        elif tg == BIN_SCAN:
            if not scan_ok(a, b): rej(22)
        elif tg == BIN_EQV:
            if TG[a] != BIN_SCAN or TG[b] != BIN_SCAN: rej(22)
        elif tg == U64_STMT:
            if ME[n] > 10 or TG[a] != U64_LIT or TG[b] != U64_LIT or TG[c] != U64_LIT: rej(23)
        elif tg == CAYLEY:
            if not (1 <= ME[n] <= 4): rej(24)
        elif tg == AXIOM:
            if ME[n] >= 64: rej(16)
        elif tg >= 60:
            if n == 0: rej(14)
            if 0 not in sortnode: rej(14)
            prop = sortnode[0]
            r = _jrule(n, tg, a, b, c, ME[n], TG, A, B, C, ME, lbr, fvm, jt, jT, aux, mask, lawm,
                       sget, jv, need, prop, sortnode, rt, rp, mc, ent)
            jt[n], jT[n] = r
            if lbr[jt[n]] != 0 or lbr[jT[n]] != 0: rej(16)
        if n == 0 and not (tg == SORT and ME[0] == 0): rej(14)
    # entries
    allm = 0
    h = node_hashes(N, TG, FL, ME, A, B, C, rt)
    sig, body = cids(h, rt, rp)
    for k in range(mc):
        e = ent[k]
        t, p = rt[k], rp[k]
        if TG[p] < 60: rej(18)
        if jT[p] != t: rej(18)
        if lbr[t] != 0 or fvm[t] != 0 or fvm[jt[p]] != 0: rej(27)
        if e[2] != mask[p]: rej(19)
        if e[3] != lawm[p]: rej(21)
        if e[0] != sig[k] or e[1] != body[k]: rej(20)
        allm |= e[2]
    if axm != allm: rej(19)
    return {'nodes': N, 'units': mc, 'axiom_mask': axm, 'facts': len(facts)}


def _jrule(n, tg, a, b, c, me, TG, A, B, C, ME, lbr, fvm, jt, jT, aux, mask, lawm,
           sget, jv, need, prop, sortnode, rt, rp, mc, ent):
    def isT(x, t): return TG[x] == t
    if tg == J_SORT:
        need(isT(a, SORT) and isT(b, SORT), 16)
        if ME[b] != ME[a] + 1: rej(17)
        need(ME[a] < 60000)
        return a, b
    if tg == J_FVAR:
        need(isT(a, FVAR)); jb = jv(b)
        need(jt[jb] == B[a] and isT(jT[jb], SORT))
        aux[n] = ME[jT[jb]]
        return a, B[a]
    if tg == J_CONST:
        need(isT(a, CONST)); k = A[a]; p = rp[k]
        need(p < n and jT[p] == rt[k] and TG[p] >= 60 and fvm[rt[k]] == 0 and fvm[jt[p]] == 0)
        mask[n] = mask[p]
        return a, rt[k]
    if tg == J_PI:
        need(isT(a, PI) and isT(b, J_FVAR)); jx = jv(b); jc = jv(c)
        x, dom = jt[jx], jT[jx]
        need(A[a] == dom and sget(B[a], x, 0) == jt[jc])
        bit = 1 << (A[x] & 63)
        need(not (fvm[B[a]] & bit) and not (fvm[A[a]] & bit))
        need(isT(jT[jc], SORT))
        i, j = aux[jx], ME[jT[jc]]
        lv = 0 if j == 0 else max(i, j)
        need(lv in sortnode)
        return a, sortnode[lv]
    if tg == J_LAM:
        need(isT(a, LAM) and isT(b, J_FVAR)); jx = jv(b); jb = jv(c)
        x, dom = jt[jx], jT[jx]
        pi = C[a]
        need(isT(pi, PI) and A[a] == dom and A[pi] == dom)
        need(sget(B[a], x, 0) == jt[jb] and sget(B[pi], x, 0) == jT[jb])
        bit = 1 << (A[x] & 63)
        need(not (fvm[B[a]] & bit) and not (fvm[B[pi]] & bit))
        return a, pi
    if tg == J_APP:
        need(isT(a, APP)); jf = jv(b); jx = jv(c)
        need(A[a] == jt[jf] and B[a] == jt[jx])
        p = jT[jf]
        need(isT(p, PI) and jT[jx] == A[p] and sget(B[p], B[a], 0) == C[a])
        return a, C[a]
    if tg == J_EQ:
        need(isT(a, EQ)); jl = jv(b); jr = jv(c)
        need(jT[jl] == A[a] and jt[jl] == B[a] and jT[jr] == A[a] and jt[jr] == C[a])
        return a, prop
    if tg == J_REFL:
        need(isT(a, REFL)); jx = jv(b); e = C[a]
        need(A[a] == jT[jx] and B[a] == jt[jx] and isT(e, EQ) and A[e] == A[a] and B[e] == B[a] and C[e] == B[a])
        return a, e
    if tg == J_SYM:
        need(isT(a, EQ_SYM)); jp = jv(b); e = jT[jp]; t2 = C[a]
        need(A[a] == jt[jp] and isT(e, EQ) and isT(t2, EQ))
        need(A[t2] == A[e] and B[t2] == C[e] and C[t2] == B[e])
        return a, t2
    if tg == J_TRANS:
        need(isT(a, EQ_TRANS)); j1 = jv(b); j2 = jv(c); e1 = jT[j1]; e2 = jT[j2]; t2 = C[a]
        need(A[a] == jt[j1] and B[a] == jt[j2] and isT(e1, EQ) and isT(e2, EQ) and isT(t2, EQ))
        need(A[e1] == A[e2] and C[e1] == B[e2] and A[t2] == A[e1] and B[t2] == B[e1] and C[t2] == C[e2])
        return a, t2
    if tg == J_CGARG:
        need(isT(a, CONGR_ARG)); jf = jv(b); jq = jv(c); p = jT[jf]; e = jT[jq]; t2 = C[a]
        need(A[a] == jt[jf] and B[a] == jt[jq] and isT(p, PI) and lbr[B[p]] == 0 and isT(e, EQ) and A[e] == A[p])
        need(isT(t2, EQ) and A[t2] == B[p])
        X, Y = B[t2], C[t2]
        need(isT(X, APP) and isT(Y, APP) and A[X] == A[a] and B[X] == B[e] and C[X] == B[p])
        need(A[Y] == A[a] and B[Y] == C[e] and C[Y] == B[p])
        return a, t2
    if tg == J_CGAPP:
        need(isT(a, CONGR_APP)); jf = jv(b); jq = jv(c); ef = jT[jf]; ex = jT[jq]; t2 = C[a]
        need(A[a] == jt[jf] and B[a] == jt[jq] and isT(ef, EQ) and isT(ex, EQ))
        P = A[ef]
        need(isT(P, PI) and lbr[B[P]] == 0 and A[ex] == A[P] and isT(t2, EQ) and A[t2] == B[P])
        X, Y = B[t2], C[t2]
        need(isT(X, APP) and isT(Y, APP) and A[X] == B[ef] and B[X] == B[ex] and C[X] == B[P])
        need(A[Y] == C[ef] and B[Y] == C[ex] and C[Y] == B[P])
        return a, t2
    if tg == J_CAST:
        need(isT(a, CAST)); jh = jv(b); je = jv(c); ee = jT[je]
        need(A[a] == jt[jh] and B[a] == jt[je] and isT(ee, EQ) and isT(A[ee], SORT))
        need(jT[jh] == B[ee] and C[a] == C[ee])
        return a, C[ee]
    if tg in (J_AND, J_IFF):
        need(isT(a, AND if tg == J_AND else IFF)); jp = jv(b); jq = jv(c)
        need(jT[jp] == prop and jT[jq] == prop and A[a] == jt[jp] and B[a] == jt[jq])
        return a, prop
    if tg == J_ANDI:
        need(isT(a, AND_INTRO)); jp = jv(b); jq = jv(c); t2 = C[a]
        need(A[a] == jt[jp] and B[a] == jt[jq] and isT(t2, AND) and A[t2] == jT[jp] and B[t2] == jT[jq])
        return a, t2
    if tg in (J_ANDL, J_ANDR):
        need(isT(a, AND_ELIM_L if tg == J_ANDL else AND_ELIM_R)); jh = jv(b); h = jT[jh]
        need(A[a] == jt[jh] and isT(h, AND) and C[a] == (A[h] if tg == J_ANDL else B[h]))
        return a, C[a]
    if tg == J_IFFI:
        need(isT(a, IFF_INTRO)); j1 = jv(b); j2 = jv(c); p1 = jT[j1]; p2 = jT[j2]; t2 = C[a]
        need(A[a] == jt[j1] and B[a] == jt[j2] and isT(p1, PI) and isT(p2, PI) and lbr[B[p1]] == 0 and lbr[B[p2]] == 0)
        need(A[p2] == B[p1] and B[p2] == A[p1] and isT(t2, IFF) and A[t2] == A[p1] and B[t2] == B[p1])
        return a, t2
    if tg in (J_IFFMP, J_IFFMPR):
        need(isT(a, IFF_MP if tg == J_IFFMP else IFF_MPR)); jh = jv(b); jp = jv(c); h = jT[jh]
        need(A[a] == jt[jh] and B[a] == jt[jp] and isT(h, IFF))
        if tg == J_IFFMP: need(jT[jp] == A[h] and C[a] == B[h])
        else: need(jT[jp] == B[h] and C[a] == A[h])
        return a, C[a]
    if tg == J_AXIOM:
        need(isT(a, AXIOM)); jb = jv(b)
        need(A[a] == jt[jb] and isT(jT[jb], SORT))
        mask[n] |= 1 << ME[a]
        return a, A[a]
    if tg == J_PROOFP:
        jp = jv(a); jq = jv(b)
        need(jT[jp] == jt[jq] and jT[jq] == prop)
        aux[n] = 1
        return jt[jp], jT[jp]
    if tg == J_PIRR:
        need(isT(a, PIRR) and isT(b, J_PROOFP)); jq = jv(c); t2 = C[a]
        P = jT[b]
        need(A[a] == jt[b] and B[a] == jt[jq] and jT[jq] == P and isT(t2, EQ))
        need(A[t2] == P and B[t2] == A[a] and C[t2] == B[a])
        return a, t2
    if tg == J_PSYNC:
        need(isT(a, BIN_EQV), 22)
        w = c
        if w >> 16: rej(22)
        M1, M2 = A[a], B[a]
        n1, o1, i1, s1 = scan_dec((A[M1], B[M1])); n2, o2, i2, s2 = scan_dec((A[M2], B[M2]))
        if not (w >> (i1 * 4 + i2)) & 1: rej(22)
        for p in range(16):
            if (w >> p) & 1:
                x, y = p // 4, p % 4
                if x >= s1 or y >= s2: rej(22)
                for i in range(4):
                    if o1(x, i) != o2(y, i): rej(22)
                    if not (w >> (n1(x, i) * 4 + n2(y, i))) & 1: rej(22)
        law = ME[n]
        if law not in (0, 1): rej(21)
        if law == 1:
            sw = lambda i: ((i & 1) << 1) | (i >> 1)
            if s1 != s2 or i1 != i2: rej(21)
            for s in range(s1):
                for i in range(4):
                    if n2(s, i) != n1(s, sw(i)) or o2(s, i) != o1(s, sw(i)): rej(21)
        lawm[n] = law
        return a, a
    if tg == J_U64:
        need(isT(a, U64_STMT), 23)
        lit = lambda x: A[x] | (B[x] << 32)
        if u64op(ME[a], lit(A[a]), lit(B[a])) != lit(C[a]): rej(23)
        return a, a
    if tg == J_CAYLEY:
        need(isT(a, CAYLEY), 24)
        nn = ME[a]; tb = A[a]
        if tb >> (2 * nn * nn): rej(24)
        T = lambda i, j: (tb >> (2 * (i * nn + j))) & 3
        R = range(nn)
        if any(T(i, j) >= nn for i in R for j in R): rej(24)
        if any(T(T(i, j), k) != T(i, T(j, k)) for i in R for j in R for k in R): rej(24)
        es = [e for e in R if all(T(e, x) == x and T(x, e) == x for x in R)]
        if not es: rej(24)
        e = es[0]
        if any(not any(T(x, y) == e and T(y, x) == e for y in R) for x in R): rej(24)
        return a, a
    rej(10)


# ---------------------------------------------------------------- pack writer
def pack_bytes(TG, FL, ME, A, B, C, ents, names, axm=None, reseal=True, hdr=None):
    """ents: list of (sig, body, axiom_mask, law_mask, rt, rp)"""
    N = len(TG)
    secs = [bytes(TG), bytes(FL), struct.pack('<%dH' % N, *ME), struct.pack('<%dI' % N, *A),
            struct.pack('<%dI' % N, *B), struct.pack('<%dI' % N, *C),
            b''.join(e[0] + e[1] + struct.pack('<QQII', e[2], e[3], e[4], e[5]) + b'\0' * 8 for e in ents),
            b''.join(nm.encode() + b'\0' for nm in names)]
    cnts = [N] * 6 + [len(ents), len(secs[7])]
    d = bytearray(320)
    off = 320
    pay = b''
    for i, s in enumerate(secs):
        struct.pack_into('<IIQQ', d, 128 + 24 * i, i + 1, cnts[i], off, len(s))
        padded = s + b'\0' * (al8(len(s)) - len(s))
        pay += padded
        off += len(padded)
    d = bytes(d) + pay
    if axm is None:
        axm = 0
        for e in ents: axm |= e[2]
    h = bytearray(128)
    h[0:8] = MAGIC
    struct.pack_into('<HHHH', h, 8, 1, 0, 1, 0)
    struct.pack_into('<QQQIIQQ', h, 16, 0, axm, 128, 8, len(ents), len(d), 16 * N)
    h[64:96] = sha(d[320:])
    out = bytearray(bytes(h) + d[128:])
    out[96:128] = sha(bytes(out[:96]) + b'\0' * 32 + bytes(out[128:]))
    return bytes(out)


def reseal(buf):
    b = bytearray(buf)
    if len(b) >= 320:
        b[64:96] = sha(bytes(b[320:]))
    b[96:128] = b'\0' * 32
    b[96:128] = sha(bytes(b))
    return bytes(b)


# ---------------------------------------------------------------- builder
class Tm:
    __slots__ = ('t', 'T', 'j')

    def __init__(s, t, T, j): s.t, s.T, s.j = t, T, j


class Builder:
    def __init__(s):
        s.TG = []; s.FL = []; s.ME = []; s.A = []; s.B = []; s.C = []
        s.lbr = []; s.fvm = []
        s.cons = {}; s.facts = {}; s.depth = 0
        s.rt = []; s.rp = []; s.axm = []; s.law = []; s.names = []
        s.mask = []
        s.mk(SORT, meta=0)

    def mk(s, tg, a=0, b=0, c=0, meta=0):
        key = (tg, meta, a, b, c)
        r = s.cons.get(key)
        if r is not None: return r
        n = len(s.TG)
        fk = FK[tg]
        refs = [v for j, v in enumerate((a, b, c)) if fk[j] == 'R']
        lbr = fvm = 0
        if tg < 60:
            if tg == BVAR: lbr = a + 1
            elif tg in (PI, LAM): lbr = max(s.lbr[a], max(s.lbr[b] - 1, 0), s.lbr[c] if tg == LAM else 0)
            elif tg != SUBST: lbr = max([s.lbr[v] for v in refs] + [0])
            if tg != SUBST:
                for v in refs: fvm |= s.fvm[v]
            if tg == FVAR: fvm |= 1 << (a & 63)
        m = 0
        if tg >= 60:
            for v in refs: m |= s.mask[v]
            if tg == J_CONST: m |= s.mask[s.rp[s.A[a]]]
            if tg == J_AXIOM: m |= 1 << s.ME[a]
        s.TG.append(tg); s.FL.append(0); s.ME.append(meta); s.A.append(a); s.B.append(b); s.C.append(c)
        s.lbr.append(lbr); s.fvm.append(fvm); s.mask.append(m)
        s.cons[key] = n
        return n

    def rp_mask_idx(s, A): return 0

    # --- substitution / abstraction (untrusted; checker validates the emitted facts)
    def subst(s, body, arg, k=0, memo=None):
        if s.lbr[body] <= k: return body
        key = (body, arg, k)
        r = s.facts.get(key)
        if r is not None: return r
        tg = s.TG[body]
        if tg == BVAR:
            assert s.A[body] == k
            res = arg
        else:
            f = [s.A[body], s.B[body], s.C[body]]
            for j in range(3):
                if FK[tg][j] == 'R':
                    f[j] = s.subst(f[j], arg, k + 1 if (tg in (PI, LAM) and j == 1) else k)
            res = s.mk(tg, f[0], f[1], f[2], s.ME[body])
        s.mk(SUBST, body, arg, res, k)
        s.facts[key] = res
        return res

    def abstract(s, t, x, k=0, memo=None):
        if memo is None: memo = {}
        if (t, k) in memo: return memo[(t, k)]
        tg = s.TG[t]
        if t == x: r = s.mk(BVAR, k)
        elif tg > EW_MAX: r = t
        elif tg == FVAR or not (s.fvm[t] & (1 << (s.A[x] & 63))): r = t
        else:
            f = [s.A[t], s.B[t], s.C[t]]
            for j in range(3):
                if FK[tg][j] == 'R':
                    f[j] = s.abstract(f[j], x, k + 1 if (tg in (PI, LAM) and j == 1) else k, memo)
            r = s.mk(tg, f[0], f[1], f[2], s.ME[t])
        memo[(t, k)] = r
        return r

    # --- typed constructors
    def sort(s, l):
        t = s.mk(SORT, meta=l); T = s.mk(SORT, meta=l + 1)
        return Tm(t, T, s.mk(J_SORT, t, T))

    def lvl(s, tm): return s.ME[tm.T]  # tm is a type: T is SORT(l)

    def var(s, dom):
        x = s.mk(FVAR, s.depth, dom.t)
        s.depth += 1
        return Tm(x, dom.t, s.mk(J_FVAR, x, dom.j))

    def pi(s, dom, f):
        x = s.var(dom); body = f(x); s.depth -= 1
        ab = s.abstract(body.t, x.t)
        assert s.subst(ab, x.t, 0) == body.t
        i, j = s.ME[dom.T], s.ME[body.T]
        lv = 0 if j == 0 else max(i, j)
        sn = s.mk(SORT, meta=lv)
        t = s.mk(PI, dom.t, ab)
        return Tm(t, sn, s.mk(J_PI, t, x.j, body.j))

    def lam(s, dom, f):
        x = s.var(dom); body = f(x); s.depth -= 1
        ab = s.abstract(body.t, x.t); aT = s.abstract(body.T, x.t)
        assert s.subst(ab, x.t, 0) == body.t and s.subst(aT, x.t, 0) == body.T
        pi = s.mk(PI, dom.t, aT)
        t = s.mk(LAM, dom.t, ab, pi)
        return Tm(t, pi, s.mk(J_LAM, t, x.j, body.j))

    def app(s, f, x):
        p = f.T
        assert s.TG[p] == PI, "app of non-function"
        assert s.A[p] == x.T, "app domain mismatch"
        res = s.subst(s.B[p], x.t, 0)
        t = s.mk(APP, f.t, x.t, res)
        return Tm(t, res, s.mk(J_APP, t, f.j, x.j))

    def apps(s, f, *xs):
        for x in xs: f = s.app(f, x)
        return f

    def prop(s): return 0

    def eq(s, l, r):
        assert l.T == r.T
        t = s.mk(EQ, l.T, l.t, r.t)
        return Tm(t, 0, s.mk(J_EQ, t, l.j, r.j))

    def refl(s, a):
        T = s.mk(EQ, a.T, a.t, a.t)
        t = s.mk(REFL, a.T, a.t, T)
        return Tm(t, T, s.mk(J_REFL, t, a.j))

    def sym(s, h):
        e = h.T; T = s.mk(EQ, s.A[e], s.C[e], s.B[e])
        t = s.mk(EQ_SYM, h.t, 0, T)
        return Tm(t, T, s.mk(J_SYM, t, h.j))

    def trans(s, h1, h2):
        e1, e2 = h1.T, h2.T
        assert s.C[e1] == s.B[e2], "trans mismatch"
        T = s.mk(EQ, s.A[e1], s.B[e1], s.C[e2])
        t = s.mk(EQ_TRANS, h1.t, h2.t, T)
        return Tm(t, T, s.mk(J_TRANS, t, h1.j, h2.j))

    def chain(s, *hs):
        r = hs[0]
        for h in hs[1:]: r = s.trans(r, h)
        return r

    def congr_arg(s, f, h):
        p = f.T; e = h.T
        B0 = s.B[p]
        X = s.mk(APP, f.t, s.B[e], B0); Y = s.mk(APP, f.t, s.C[e], B0)
        T = s.mk(EQ, B0, X, Y)
        t = s.mk(CONGR_ARG, f.t, h.t, T)
        return Tm(t, T, s.mk(J_CGARG, t, f.j, h.j))

    def congr_app(s, hf, hx):
        ef, ex = hf.T, hx.T
        B0 = s.B[s.A[ef]]
        X = s.mk(APP, s.B[ef], s.B[ex], B0); Y = s.mk(APP, s.C[ef], s.C[ex], B0)
        T = s.mk(EQ, B0, X, Y)
        t = s.mk(CONGR_APP, hf.t, hx.t, T)
        return Tm(t, T, s.mk(J_CGAPP, t, hf.j, hx.j))

    def ap2(s, f, h1, h2):
        """f a b = f a' b' from h1:a=a', h2:b=b'  (f nondependent binary)"""
        return s.congr_app(s.congr_arg(f, h1), h2)

    def cast(s, h, e):
        Y = s.C[e.T]
        t = s.mk(CAST, h.t, e.t, Y)
        return Tm(t, Y, s.mk(J_CAST, t, h.j, e.j))

    def and_(s, P, Q):
        t = s.mk(AND, P.t, Q.t)
        return Tm(t, 0, s.mk(J_AND, t, P.j, Q.j))

    def iff(s, P, Q):
        t = s.mk(IFF, P.t, Q.t)
        return Tm(t, 0, s.mk(J_IFF, t, P.j, Q.j))

    def and_i(s, p, q):
        T = s.mk(AND, p.T, q.T)
        t = s.mk(AND_INTRO, p.t, q.t, T)
        return Tm(t, T, s.mk(J_ANDI, t, p.j, q.j))

    def and_l(s, h):
        P = s.A[h.T]; t = s.mk(AND_ELIM_L, h.t, 0, P)
        return Tm(t, P, s.mk(J_ANDL, t, h.j))

    def and_r(s, h):
        Q = s.B[h.T]; t = s.mk(AND_ELIM_R, h.t, 0, Q)
        return Tm(t, Q, s.mk(J_ANDR, t, h.j))

    def iff_i(s, f, g):
        T = s.mk(IFF, s.A[f.T], s.B[f.T])
        t = s.mk(IFF_INTRO, f.t, g.t, T)
        return Tm(t, T, s.mk(J_IFFI, t, f.j, g.j))

    def iff_mp(s, h, p):
        Q = s.B[h.T]; t = s.mk(IFF_MP, h.t, p.t, Q)
        return Tm(t, Q, s.mk(J_IFFMP, t, h.j, p.j))

    def iff_mpr(s, h, q):
        P = s.A[h.T]; t = s.mk(IFF_MPR, h.t, q.t, P)
        return Tm(t, P, s.mk(J_IFFMPR, t, h.j, q.j))

    def axiom(s, ty, bit):
        t = s.mk(AXIOM, ty.t, 0, 0, bit)
        return Tm(t, ty.t, s.mk(J_AXIOM, t, ty.j))

    def pirr(s, p, q, propj):
        """propj: Tm with t == type of p, T == Prop (a typing derivation of the proposition)"""
        pj = s.mk(J_PROOFP, p.j, propj.j)
        P = p.T
        T = s.mk(EQ, P, p.t, q.t)
        t = s.mk(PIRR, p.t, q.t, T)
        return Tm(t, T, s.mk(J_PIRR, t, pj, q.j))

    def const(s, k):
        t = s.mk(CONST, k)
        return Tm(t, s.rt[k], s.mk(J_CONST, t))

    def arrow(s, A, B): return s.pi(A, lambda _x: B)

    def telescope_pi(s, doms, f, vs=None):
        vs = vs or []
        if len(vs) == len(doms): return f(vs)
        return s.pi(doms[len(vs)](vs), lambda x: s.telescope_pi(doms, f, vs + [x]))

    def telescope_lam(s, doms, f, vs=None):
        vs = vs or []
        if len(vs) == len(doms): return f(vs)
        return s.lam(doms[len(vs)](vs), lambda x: s.telescope_lam(doms, f, vs + [x]))

    def theorem(s, name, doms, stmt, proof):
        st = s.telescope_pi(doms, stmt)
        pf = s.telescope_lam(doms, proof)
        assert pf.T == st.t, "theorem %s: proof type != statement" % name
        return s.add_item(name, pf)

    def add_item(s, name, pf, law=None):
        k = len(s.rt)
        s.rt.append(pf.T); s.rp.append(pf.j)
        s.names.append(name)
        # the mask of the root judgement (J_CONST later reads s.rp / s.mask)
        s.axm.append(s.mask[pf.j])
        s.law.append(law if law is not None else 0)
        return k

    # --- Tier 0B / 0C
    def scan(s, ns, init, nxt, out):
        a = b = 0
        for st in range(ns):
            for i in range(4):
                bx, by = i & 1, i >> 1
                a |= nxt(st, bx, by) << (2 * (st * 4 + i))
                b |= out(st, bx, by) << (st * 4 + i)
        b |= init << 16 | (ns - 1) << 18
        return s.mk(BIN_SCAN, a, b)

    def psync(s, M1, M2, law=0):
        n1, o1, i1, s1 = scan_dec((s.A[M1], s.B[M1])); n2, o2, i2, s2 = scan_dec((s.A[M2], s.B[M2]))
        seen = {(i1, i2)}; todo = [(i1, i2)]
        while todo:
            x, y = todo.pop()
            for i in range(4):
                assert o1(x, i) == o2(y, i), "not equivalent"
                q = (n1(x, i), n2(y, i))
                if q not in seen: seen.add(q); todo.append(q)
        w = 0
        for x, y in seen: w |= 1 << (x * 4 + y)
        t = s.mk(BIN_EQV, M1, M2)
        j = s.mk(J_PSYNC, t, 0, w, law)
        return Tm(t, t, j)

    def u64lit(s, v): return s.mk(U64_LIT, v & 0xFFFFFFFF, v >> 32)

    def u64(s, op, x, y):
        r = u64op(op, x, y)
        t = s.mk(U64_STMT, s.u64lit(x), s.u64lit(y), s.u64lit(r), op)
        return Tm(t, t, s.mk(J_U64, t))

    def cayley(s, n, tab):
        tb = 0
        for i in range(n):
            for j in range(n): tb |= tab[i][j] << (2 * (i * n + j))
        t = s.mk(CAYLEY, tb, 0, 0, n)
        return Tm(t, t, s.mk(J_CAYLEY, t))

    def lawmask_of(s, j): return s.ME[j] if s.TG[j] == J_PSYNC else 0

    def entries(s):
        h = node_hashes(len(s.TG), s.TG, s.FL, s.ME, s.A, s.B, s.C, s.rt)
        sig, body = cids(h, s.rt, s.rp)
        return [(sig[k], body[k], s.axm[k], s.lawmask_of(s.rp[k]), s.rt[k], s.rp[k]) for k in range(len(s.rt))]

    def to_bytes(s):
        return pack_bytes(s.TG, s.FL, s.ME, s.A, s.B, s.C, s.entries(), s.names)


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == 'verify':
        ok, code, info = verify(open(sys.argv[2], 'rb').read())
        print(fmt(ok, code, info))
        sys.exit(0 if ok else 1)
    print('usage: unit_core0.py verify FILE.mpak')
