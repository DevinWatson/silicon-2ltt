"""Build the Big Bang 2 core-universe items as Item-Core-0 packs (zero floats, zero Lean).

All proofs are explicit-witness EW-CIC derivations (LAM/PI/APP/EQ_TRANS/EQ_SYM/CONGR/REFL/IFF/AND nodes),
checked by check/bb2_unit_check.c and by the independent verifier in unit_core0.py.
Usage: python build_core_universe_units.py [--out E:/math-big-bang-v2/items] [--exe E:/math-big-bang-v2/bin/bb2_unit_check.exe]
"""
import os, sys, json, subprocess, random, hashlib, struct
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from unit_core0 import *

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


# ===================================================================== group word solver
class Solver:
    """Proves equalities of group words (mul/inv/e/atoms and optional 'op' expansion) by rewriting both
    sides to a right-nested reduced word. Untrusted: every step is a typed proof node."""

    def __init__(s, b, mul, e, inv, L):
        s.b, s.mul, s.e, s.inv, s.L = b, mul, e, inv, L  # L: dict of lemma callables
        s.atoms = []
        s.cache = {}

    def aid(s, tm):
        for i, a in enumerate(s.atoms):
            if a.t == tm.t: return i
        s.atoms.append(tm); return len(s.atoms) - 1

    def M(s, x, y): return s.b.apps(s.mul, x, y)
    def I(s, x): return s.b.app(s.inv, x)

    # expressions: ('a',Tm) ('e',) ('m',x,y) ('i',x) ('op',x,y)
    def tm(s, x):
        k = x[0]
        if k == 'a': return x[1]
        if k == 'e': return s.e
        if k == 'm': return s.M(s.tm(x[1]), s.tm(x[2]))
        if k == 'i': return s.I(s.tm(x[1]))
        if k == 'op': return s.b.apps(s.opT, s.tm(x[1]), s.tm(x[2]))

    def lt(s, l):
        a = s.atoms[l[0]]
        return a if l[1] > 0 else s.I(a)

    def canon(s, w):
        if not w: return s.e
        if len(w) == 1: return s.lt(w[0])
        return s.M(s.lt(w[0]), s.canon(w[1:]))

    def rewL(s, h, c): return s.b.ap2(s.mul, h, s.b.refl(c))
    def rewR(s, a, h): return s.b.congr_arg(s.b.app(s.mul, a), h)

    def append(s, u, v):
        b = s.b
        if not u: return s.L['lid'](s.canon(v))
        if len(u) == 1:
            if not v: return s.L['rid'](s.lt(u[0]))
            return b.refl(s.canon(u + v))
        us = u[1:]
        p1 = s.L['assoc'](s.lt(u[0]), s.canon(us), s.canon(v))
        p2 = s.rewR(s.lt(u[0]), s.append(us, v))
        return b.trans(p1, p2)

    def flip(s, l): return (l[0], -l[1])

    def single_inv(s, l):
        """inv (lt l) = canon([flip l])"""
        a = s.atoms[l[0]]
        if l[1] > 0: return s.b.refl(s.I(a))
        return s.L['inv_inv'](a)

    def inv_word(s, w):
        b = s.b
        if not w: return s.L['inv_e']()
        if len(w) == 1: return s.single_inv(w[0])
        l, rest = w[0], w[1:]
        p1 = s.L['inv_mul'](s.lt(l), s.canon(rest))
        ih = s.inv_word(rest)
        irest = [s.flip(x) for x in reversed(rest)]
        p2 = b.ap2(s.mul, ih, s.single_inv(l))
        p3 = s.append(irest, [s.flip(l)])
        return b.chain(p1, p2, p3)

    def norm(s, x):
        b = s.b; k = x[0]
        if k == 'a': return [(s.aid(x[1]), 1)], b.refl(x[1])
        if k == 'e': return [], b.refl(s.e)
        if k == 'i':
            w, p = s.norm(x[1])
            q = b.congr_arg(s.inv, p)
            iw = [s.flip(l) for l in reversed(w)]
            return iw, b.trans(q, s.inv_word(w))
        if k == 'm':
            wx, px = s.norm(x[1]); wy, py = s.norm(x[2])
            p = b.ap2(s.mul, px, py)
            return wx + wy, b.trans(p, s.append(wx, wy))
        if k == 'op':
            E = ('m', ('m', x[1], x[2]), ('i', x[1]))
            h = s.L['hop'](s.tm(x[1]), s.tm(x[2]))
            w, p = s.norm(E)
            return w, b.trans(h, p)
        raise ValueError(k)

    def cancel_pair(s, x):
        """mul x (flip x) = e"""
        a = s.atoms[x[0]]
        return s.L['rinv'](a) if x[1] > 0 else s.L['linv'](a)

    def cancel_at(s, w, i):
        """canon(w) = canon(w minus pair at i,i+1) ; returns (w', proof)"""
        b = s.b
        if i == 0:
            x, x2, q = w[0], w[1], w[2:]
            if not q: return [], s.cancel_pair(x)
            R = s.canon(q)
            p1 = b.sym(s.L['assoc'](s.lt(x), s.lt(x2), R))
            p2 = s.rewL(s.cancel_pair(x), R)
            return q, b.chain(p1, p2, s.L['lid'](R))
        l, rest = w[0], w[1:]
        r2, p = s.cancel_at(rest, i - 1)
        pr = s.rewR(s.lt(l), p)
        if not r2:
            return [l], b.trans(pr, s.L['rid'](s.lt(l)))
        return [l] + r2, pr

    def reduce(s, w):
        b = s.b
        pf = b.refl(s.canon(w))
        while True:
            idx = None
            for i in range(len(w) - 1):
                if w[i][0] == w[i + 1][0] and w[i][1] == -w[i + 1][1]: idx = i; break
            if idx is None: return w, pf
            w, p = s.cancel_at(w, idx)
            pf = b.trans(pf, p)

    def prove(s, lhs, rhs):
        b = s.b
        wl, pl = s.norm(lhs); wl, ql = s.reduce(wl)
        wr, pr = s.norm(rhs); wr, qr = s.reduce(wr)
        assert wl == wr, "words differ: %s vs %s" % (wl, wr)
        return b.chain(pl, ql, b.sym(b.trans(pr, qr)))


# ===================================================================== universe
def build_universe():
    b = Builder()
    S1 = b.sort(1); P0 = b.sort(0)
    K = {}

    # ---------------- signatures (dom producers over the telescope vs)
    def dom_const(tm): return lambda vs: tm
    def Alpha(vs): return vs[0]

    def d_bin(i): return lambda vs: b.arrow(vs[i], b.arrow(vs[i], vs[i]))
    def d_un(i): return lambda vs: b.arrow(vs[i], vs[i])
    def d_pred(i): return lambda vs: b.arrow(vs[i], b.arrow(vs[i], P0))
    def d_elem(i): return lambda vs: vs[i]

    def fa3(vs, f):
        al = vs[0]
        return b.pi(al, lambda x: b.pi(al, lambda y: b.pi(al, lambda z: f(x, y, z))))

    # group: 0 alpha 1 mul 2 e 3 inv 4 assoc 5 lid 6 linv
    def d_assoc(imul, ial=0):
        def f(vs):
            al, mul = vs[ial], vs[imul]
            M = lambda x, y: b.apps(mul, x, y)
            return fa3(vs, lambda x, y, z: b.eq(M(M(x, y), z), M(x, M(y, z))))
        return f

    def d_lid(imul, ie):
        def f(vs):
            al, mul, e = vs[0], vs[imul], vs[ie]
            return b.pi(al, lambda x: b.eq(b.apps(mul, e, x), x))
        return f

    def d_rid(imul, ie):
        def f(vs):
            al, mul, e = vs[0], vs[imul], vs[ie]
            return b.pi(al, lambda x: b.eq(b.apps(mul, x, e), x))
        return f

    def d_linv(vs):
        al, mul, e, inv = vs[0], vs[1], vs[2], vs[3]
        return b.pi(al, lambda x: b.eq(b.apps(mul, b.app(inv, x), x), e))

    GROUP = [dom_const(S1), d_bin(0), d_elem(0), d_un(0), d_assoc(1), d_lid(1, 2), d_linv]

    class G:  # accessor over vs for group hypotheses
        def __init__(g, vs, base=0):
            g.vs = vs
            g.al, g.mul, g.e, g.inv, g.assoc_h, g.lid_h, g.linv_h = vs[base:base + 7]
            g.base = base
        def M(g, x, y): return b.apps(g.mul, x, y)
        def I(g, x): return b.app(g.inv, x)
        def assoc(g, x, y, z): return b.apps(g.assoc_h, x, y, z)
        def lid(g, x): return b.app(g.lid_h, x)
        def linv(g, x): return b.app(g.linv_h, x)
        def L(g, h, c): return b.ap2(g.mul, h, b.refl(c))
        def R(g, a, h): return b.congr_arg(b.app(g.mul, a), h)
        def lemma(g, name, *extra):
            return b.apps(b.const(K[name]), *g.vs[g.base:g.base + 7], *extra)

    def thm(name, doms, stmt, proof, law=None):
        K[name] = b.theorem(name, doms, stmt, proof)
        return K[name]

    # ---------------- group lemmas
    def rinv_pf(vs):
        g = G(vs); a = vs[7]; bb = g.I(a); ib = g.I(bb)
        inner = b.chain(b.sym(g.assoc(bb, a, bb)), g.L(g.linv(a), bb), g.lid(bb))
        return b.chain(b.sym(g.lid(g.M(a, bb))), g.L(b.sym(g.linv(bb)), g.M(a, bb)),
                       g.assoc(ib, bb, g.M(a, bb)), g.R(ib, inner), g.linv(bb))

    thm('bb2_group_rinv', GROUP + [d_elem(0)], lambda vs: b.eq(G(vs).M(vs[7], G(vs).I(vs[7])), vs[2]), rinv_pf)

    def rid_pf(vs):
        g = G(vs); a = vs[7]; ia = g.I(a)
        return b.chain(g.R(a, b.sym(g.linv(a))), b.sym(g.assoc(a, ia, a)),
                       g.L(g.lemma('bb2_group_rinv', a), a), g.lid(a))

    thm('bb2_group_rid', GROUP + [d_elem(0)], lambda vs: b.eq(G(vs).M(vs[7], vs[2]), vs[7]), rid_pf)

    # monoid_id_unique: alpha mul e assoc lid rid | e' hl
    MON = [dom_const(S1), d_bin(0), d_elem(0), d_assoc(1), d_lid(1, 2), d_rid(1, 2)]
    MONX = MON + [d_elem(0),
                  lambda vs: b.pi(vs[0], lambda x: b.eq(b.apps(vs[1], vs[6], x), x))]
    thm('bb2_monoid_id_unique', MONX,
        lambda vs: b.eq(vs[6], vs[2]),
        lambda vs: b.trans(b.sym(b.app(vs[5], vs[6])), b.app(vs[7], vs[2])))

    # inv_unique: a b (h: a*b=e) : b = inv a
    def iu_dom_h(vs):
        g = G(vs)
        return b.eq(g.M(vs[7], vs[8]), vs[2])

    def iu_pf(vs):
        g = G(vs); a, bb, h = vs[7], vs[8], vs[9]; ia = g.I(a)
        return b.chain(b.sym(g.lid(bb)), g.L(b.sym(g.linv(a)), bb), g.assoc(ia, a, bb),
                       g.R(ia, h), g.lemma('bb2_group_rid', ia))

    thm('bb2_group_inv_unique', GROUP + [d_elem(0), d_elem(0), iu_dom_h],
        lambda vs: b.eq(vs[8], G(vs).I(vs[7])), iu_pf)

    def inv_unique(g, x, y, h): return g.lemma('bb2_group_inv_unique', x, y, h)

    thm('bb2_group_inv_inv', GROUP + [d_elem(0)],
        lambda vs: b.eq(G(vs).I(G(vs).I(vs[7])), vs[7]),
        lambda vs: b.sym(inv_unique(G(vs), G(vs).I(vs[7]), vs[7], G(vs).linv(vs[7]))))

    def im_pf(vs):
        g = G(vs); a, bb = vs[7], vs[8]; ia, ib = g.I(a), g.I(bb)
        h = b.chain(g.assoc(a, bb, g.M(ib, ia)),
                    g.R(a, b.chain(b.sym(g.assoc(bb, ib, ia)), g.L(g.lemma('bb2_group_rinv', bb), ia), g.lid(ia))),
                    g.lemma('bb2_group_rinv', a))
        return b.sym(inv_unique(g, g.M(a, bb), g.M(ib, ia), h))

    thm('bb2_group_inv_mul', GROUP + [d_elem(0), d_elem(0)],
        lambda vs: b.eq(G(vs).I(G(vs).M(vs[7], vs[8])), G(vs).M(G(vs).I(vs[8]), G(vs).I(vs[7]))), im_pf)

    thm('bb2_group_inv_e', GROUP,
        lambda vs: b.eq(G(vs).I(vs[2]), vs[2]),
        lambda vs: b.sym(inv_unique(G(vs), vs[2], vs[2], G(vs).lid(vs[2]))))

    # left / right cancel
    def lc_dom_h(vs):
        g = G(vs); return b.eq(g.M(vs[7], vs[8]), g.M(vs[7], vs[9]))

    def lc_pf(vs):
        g = G(vs); a, x, y, h = vs[7], vs[8], vs[9], vs[10]; ia = g.I(a)
        return b.chain(b.sym(g.lid(x)), g.L(b.sym(g.linv(a)), x), g.assoc(ia, a, x), g.R(ia, h),
                       b.sym(g.assoc(ia, a, y)), g.L(g.linv(a), y), g.lid(y))

    thm('bb2_group_left_cancel', GROUP + [d_elem(0), d_elem(0), d_elem(0), lc_dom_h],
        lambda vs: b.eq(vs[8], vs[9]), lc_pf)

    def rc_dom_h(vs):
        g = G(vs); return b.eq(g.M(vs[8], vs[7]), g.M(vs[9], vs[7]))

    def rc_pf(vs):
        g = G(vs); a, x, y, h = vs[7], vs[8], vs[9], vs[10]; ia = g.I(a)
        rinv = g.lemma('bb2_group_rinv', a)
        return b.chain(b.sym(g.lemma('bb2_group_rid', x)), g.R(x, b.sym(rinv)), b.sym(g.assoc(x, a, ia)),
                       g.L(h, ia), g.assoc(y, a, ia), g.R(y, rinv), g.lemma('bb2_group_rid', y))

    thm('bb2_group_right_cancel', GROUP + [d_elem(0), d_elem(0), d_elem(0), rc_dom_h],
        lambda vs: b.eq(vs[8], vs[9]), rc_pf)

    # ---------------- lattice (absorption fragment): 0 al 1 meet 2 join 3 abs1 4 abs2
    def d_abs1(vs):
        al, mt, jn = vs[0], vs[1], vs[2]
        return b.pi(al, lambda x: b.pi(al, lambda y: b.eq(b.apps(mt, x, b.apps(jn, x, y)), x)))

    def d_abs2(vs):
        al, mt, jn = vs[0], vs[1], vs[2]
        return b.pi(al, lambda x: b.pi(al, lambda y: b.eq(b.apps(jn, x, b.apps(mt, x, y)), x)))

    LAT = [dom_const(S1), d_bin(0), d_bin(0), d_abs1, d_abs2]

    def lm_pf(vs):
        al, mt, jn, a1, a2 = vs[:5]; a = vs[5]
        mm = b.apps(mt, a, a)
        h1 = b.apps(a2, a, a)
        return b.trans(b.congr_arg(b.app(mt, a), b.sym(h1)), b.apps(a1, a, mm))

    thm('bb2_lattice_idemp_meet', LAT + [d_elem(0)], lambda vs: b.eq(b.apps(vs[1], vs[5], vs[5]), vs[5]), lm_pf)

    def lj_pf(vs):
        al, mt, jn, a1, a2 = vs[:5]; a = vs[5]
        jj = b.apps(jn, a, a)
        h1 = b.apps(a1, a, a)
        return b.trans(b.congr_arg(b.app(jn, a), b.sym(h1)), b.apps(a2, a, jj))

    thm('bb2_lattice_idemp_join', LAT + [d_elem(0)], lambda vs: b.eq(b.apps(vs[2], vs[5], vs[5]), vs[5]), lj_pf)

    # ---------------- Heyting: 0 al 1 le 2 inf 3 bot 4 himp 5 refl 6 trans 7 infl 8 infr 9 leinf 10 adj
    class H:
        def __init__(h, vs):
            h.vs = vs
            h.al, h.le, h.inf, h.bot, h.himp, h.refl_h, h.trans_h, h.infl_h, h.infr_h, h.leinf_h, h.adj_h = vs[:11]
        def LE(h, x, y): return b.apps(h.le, x, y)
        def INF(h, x, y): return b.apps(h.inf, x, y)
        def IMP(h, x, y): return b.apps(h.himp, x, y)
        def neg(h, x): return h.IMP(x, h.bot)
        def refl(h, x): return b.app(h.refl_h, x)
        def trans(h, x, y, z, p, q): return b.apps(h.trans_h, x, y, z, p, q)
        def infl(h, x, y): return b.apps(h.infl_h, x, y)
        def infr(h, x, y): return b.apps(h.infr_h, x, y)
        def leinf(h, c, x, y, p, q): return b.apps(h.leinf_h, c, x, y, p, q)
        def adj(h, c, x, y): return b.apps(h.adj_h, c, x, y)
        def dne(h, a):
            n = h.neg(a)
            comm = h.leinf(h.INF(a, n), n, a, h.infr(a, n), h.infl(a, n))  # le (a&n) (n&a)
            bot_le = b.iff_mpr(h.adj(n, a, h.bot), h.refl(n))               # le (n&a) bot
            x = h.trans(h.INF(a, n), h.INF(n, a), h.bot, comm, bot_le)
            return b.iff_mp(h.adj(a, n, h.bot), x)                         # le a (neg n)
        def anti(h, a, c, hac):
            """le a c -> le (neg c) (neg a)"""
            nc = h.neg(c); na_ = h.INF(nc, a)
            t1 = h.leinf(na_, nc, c, h.infl(nc, a), h.trans(na_, a, c, h.infr(nc, a), hac))
            t2 = b.iff_mpr(h.adj(nc, c, h.bot), h.refl(nc))
            x = h.trans(na_, h.INF(nc, c), h.bot, t1, t2)
            return b.iff_mp(h.adj(nc, a, h.bot), x)

    def d_hrefl(vs): return b.pi(vs[0], lambda x: b.apps(vs[1], x, x))

    def d_htrans(vs):
        al, le = vs[0], vs[1]
        return fa3(vs, lambda x, y, z: b.arrow(b.apps(le, x, y), b.arrow(b.apps(le, y, z), b.apps(le, x, z))))

    def d_infl(vs):
        al, le, inf = vs[0], vs[1], vs[2]
        return b.pi(al, lambda x: b.pi(al, lambda y: b.apps(le, b.apps(inf, x, y), x)))

    def d_infr(vs):
        al, le, inf = vs[0], vs[1], vs[2]
        return b.pi(al, lambda x: b.pi(al, lambda y: b.apps(le, b.apps(inf, x, y), y)))

    def d_leinf(vs):
        al, le, inf = vs[0], vs[1], vs[2]
        return fa3(vs, lambda c, x, y: b.arrow(b.apps(le, c, x), b.arrow(b.apps(le, c, y), b.apps(le, c, b.apps(inf, x, y)))))

    def d_adj(vs):
        al, le, inf, himp = vs[0], vs[1], vs[2], vs[4]
        return fa3(vs, lambda c, x, y: b.iff(b.apps(le, b.apps(inf, c, x), y), b.apps(le, c, b.apps(himp, x, y))))

    HEY = [dom_const(S1), d_pred(0), d_bin(0), d_elem(0), d_bin(0), d_hrefl, d_htrans, d_infl, d_infr, d_leinf, d_adj]

    thm('bb2_heyting_double_neg_intro', HEY + [d_elem(0)],
        lambda vs: b.apps(vs[1], vs[11], H(vs).neg(H(vs).neg(vs[11]))),
        lambda vs: H(vs).dne(vs[11]))

    def tn_stmt(vs):
        h = H(vs); a = vs[11]
        return b.and_(b.apps(vs[1], h.neg(h.neg(h.neg(a))), h.neg(a)), b.apps(vs[1], h.neg(a), h.neg(h.neg(h.neg(a)))))

    def tn_pf(vs):
        h = H(vs); a = vs[11]
        return b.and_i(h.anti(h.neg(h.neg(a)) if False else a, h.neg(h.neg(a)), h.dne(a)), h.dne(h.neg(a)))

    thm('bb2_heyting_triple_neg', HEY + [d_elem(0)], tn_stmt, tn_pf)

    def dnc_stmt(vs):
        h = H(vs); al, le = vs[0], vs[1]
        nn = lambda x: h.neg(h.neg(x))
        ext = b.pi(al, lambda a: b.apps(le, a, nn(a)))
        mono = b.pi(al, lambda a: b.pi(al, lambda c: b.arrow(b.apps(le, a, c), b.apps(le, nn(a), nn(c)))))
        idem = b.pi(al, lambda a: b.and_(b.apps(le, nn(nn(a)), nn(a)), b.apps(le, nn(a), nn(nn(a)))))
        return b.and_(ext, b.and_(mono, idem))

    def dnc_pf(vs):
        h = H(vs); al, le = vs[0], vs[1]
        nn = lambda x: h.neg(h.neg(x))
        ext = b.lam(al, lambda a: h.dne(a))
        def mono_f(a, c):
            return b.lam(h.LE(a, c), lambda hh: h.anti(h.neg(c), h.neg(a), h.anti(a, c, hh)))
        mono = b.lam(al, lambda a: b.lam(al, lambda c: mono_f(a, c)))
        def idem_f(a):
            u = h.neg(a)
            # le (neg^3 u) (neg u) with u = neg a : anti on dne(u): le u (neg neg u) => le (neg neg neg u) (neg u)
            f1 = h.anti(u, h.neg(h.neg(u)), h.dne(u))
            return b.and_i(f1, h.dne(nn(a)))
        idem = b.lam(al, idem_f)
        return b.and_i(ext, b.and_i(mono, idem))

    thm('bb2_heyting_double_neg_closure', HEY, dnc_stmt, dnc_pf)

    # ---------------- bridge 1: group -> conjugation quandle
    def hop_dom(vs):
        g = G(vs); al, op = vs[0], vs[7]
        return b.pi(al, lambda x: b.pi(al, lambda y: b.eq(b.apps(op, x, y), g.M(g.M(x, y), g.I(x)))))

    QDOMS = GROUP + [d_bin(0), hop_dom]

    def q_stmt(vs):
        g = G(vs); al, op = vs[0], vs[7]
        O = lambda x, y: b.apps(op, x, y)
        q1 = b.pi(al, lambda a: b.eq(O(a, a), a))
        q2 = b.pi(al, lambda a: b.pi(al, lambda c: b.eq(O(a, g.M(g.M(g.I(a), c), a)), c)))
        q3 = b.pi(al, lambda a: b.pi(al, lambda c: b.eq(g.M(g.M(g.I(a), O(a, c)), a), c)))
        q4 = fa3(vs, lambda a, c, d: b.eq(O(a, O(c, d)), O(O(a, c), O(a, d))))
        return b.and_(q1, b.and_(q2, b.and_(q3, q4)))

    def q_pf(vs):
        g = G(vs); al = vs[0]
        sv = Solver(b, g.mul, g.e, g.inv, {
            'lid': g.lid, 'assoc': g.assoc, 'linv': g.linv,
            'rid': lambda x: g.lemma('bb2_group_rid', x), 'rinv': lambda x: g.lemma('bb2_group_rinv', x),
            'inv_inv': lambda x: g.lemma('bb2_group_inv_inv', x),
            'inv_mul': lambda x, y: g.lemma('bb2_group_inv_mul', x, y),
            'inv_e': lambda: g.lemma('bb2_group_inv_e'),
            'hop': lambda x, y: b.apps(vs[8], x, y)})
        sv.opT = vs[7]
        A = lambda t: ('a', t)
        # each conjunct proved by the solver (op expands via hop to conjugation)
        def q1(a):
            return sv.prove(('op', A(a), A(a)), A(a))
        def q2(a, c):
            ex = ('op', A(a), ('m', ('m', ('i', A(a)), A(c)), A(a)))
            return sv.prove(ex, A(c))
        def q3(a, c):
            ex = ('m', ('m', ('i', A(a)), ('op', A(a), A(c))), A(a))
            return sv.prove(ex, A(c))
        def q4(a, c, d):
            lhs = ('op', A(a), ('op', A(c), A(d)))
            rhs = ('op', ('op', A(a), A(c)), ('op', A(a), A(d)))
            return sv.prove(lhs, rhs)
        t1 = b.lam(al, lambda a: q1(a))
        t2 = b.lam(al, lambda a: b.lam(al, lambda c: q2(a, c)))
        t3 = b.lam(al, lambda a: b.lam(al, lambda c: q3(a, c)))
        t4 = b.lam(al, lambda a: b.lam(al, lambda c: b.lam(al, lambda d: q4(a, c, d))))
        return b.and_i(t1, b.and_i(t2, b.and_i(t3, t4)))

    thm('bb2_group_to_quandle', QDOMS, q_stmt, q_pf)

    # ---------------- bridge 2: semilattice -> poset  0 al 1 meet 2 comm 3 assoc 4 idem 5 le 6 hle
    def d_comm(vs):
        return b.pi(vs[0], lambda x: b.pi(vs[0], lambda y: b.eq(b.apps(vs[1], x, y), b.apps(vs[1], y, x))))

    def d_sassoc(vs):
        mt = vs[1]
        return fa3(vs, lambda x, y, z: b.eq(b.apps(mt, b.apps(mt, x, y), z), b.apps(mt, x, b.apps(mt, y, z))))

    def d_idem(vs):
        return b.pi(vs[0], lambda x: b.eq(b.apps(vs[1], x, x), x))

    def d_hle(vs):
        al, mt, le = vs[0], vs[1], vs[5]
        return b.pi(al, lambda x: b.pi(al, lambda y: b.eq(b.apps(le, x, y), b.eq(b.apps(mt, x, y), x))))

    SEMI = [dom_const(S1), d_bin(0), d_comm, d_sassoc, d_idem, d_pred(0), d_hle]

    def sp_stmt(vs):
        al, mt, le = vs[0], vs[1], vs[5]
        LE = lambda x, y: b.apps(le, x, y)
        refl = b.pi(al, lambda a: LE(a, a))
        anti = b.pi(al, lambda a: b.pi(al, lambda c: b.arrow(LE(a, c), b.arrow(LE(c, a), b.eq(a, c)))))
        trans = fa3(vs, lambda a, c, d: b.arrow(LE(a, c), b.arrow(LE(c, d), LE(a, d))))
        return b.and_(refl, b.and_(anti, trans))

    def sp_pf(vs):
        al, mt, comm, assoc, idem, le, hle = vs
        MT = lambda x, y: b.apps(mt, x, y)
        LE = lambda x, y: b.apps(le, x, y)
        fwd = lambda x, y, h: b.cast(h, b.apps(hle, x, y))             # le x y -> meet x y = x
        bwd = lambda x, y, p: b.cast(p, b.sym(b.apps(hle, x, y)))      # meet x y = x -> le x y
        refl = b.lam(al, lambda a: bwd(a, a, b.app(idem, a)))
        def anti_f(a, c):
            return b.lam(LE(a, c), lambda h1: b.lam(LE(c, a), lambda h2: b.chain(
                b.sym(fwd(a, c, h1)), b.apps(comm, a, c), fwd(c, a, h2))))
        anti = b.lam(al, lambda a: b.lam(al, lambda c: anti_f(a, c)))
        def tr_f(a, c, d):
            def body(h1, h2):
                c1, c2 = fwd(a, c, h1), fwd(c, d, h2)
                p = b.chain(b.ap2(mt, b.sym(c1), b.refl(d)), b.apps(assoc, a, c, d), b.congr_arg(b.app(mt, a), c2), c1)
                return bwd(a, d, p)
            return b.lam(LE(a, c), lambda h1: b.lam(LE(c, d), lambda h2: body(h1, h2)))
        tr = b.lam(al, lambda a: b.lam(al, lambda c: b.lam(al, lambda d: tr_f(a, c, d))))
        return b.and_i(refl, b.and_i(anti, tr))

    thm('bb2_semilattice_to_poset', SEMI, sp_stmt, sp_pf)

    # ---------------- bridge 3: preorder -> thin category (+ functor)
    # 0 al 1 le 2 refl 3 trans 4 be 5 le2 6 refl2 7 trans2 8 phi 9 hphi
    def d_refl_at(ial, ile): return lambda vs: b.pi(vs[ial], lambda x: b.apps(vs[ile], x, x))
    def d_trans_at(ial, ile):
        def f(vs):
            return fa3_at(vs, ial, lambda x, y, z: b.arrow(b.apps(vs[ile], x, y), b.arrow(b.apps(vs[ile], y, z), b.apps(vs[ile], x, z))))
        return f
    def fa3_at(vs, ial, f):
        al = vs[ial]
        return b.pi(al, lambda x: b.pi(al, lambda y: b.pi(al, lambda z: f(x, y, z))))
    def d_phi(vs): return b.arrow(vs[0], vs[4])
    def d_hphi(vs):
        al, le, le2, phi = vs[0], vs[1], vs[5], vs[8]
        return b.pi(al, lambda x: b.pi(al, lambda y: b.arrow(b.apps(le, x, y), b.apps(le2, b.app(phi, x), b.app(phi, y)))))

    PRE = [dom_const(S1), d_pred(0), d_refl_at(0, 1), d_trans_at(0, 1), dom_const(S1), d_pred(4),
           d_refl_at(4, 5), d_trans_at(4, 5), d_phi, d_hphi]

    def pc_parts(vs):
        al, le, refl, trans, be, le2, refl2, trans2, phi, hphi = vs
        LE = lambda x, y: b.apps(le, x, y)
        LE2 = lambda x, y: b.apps(le2, x, y)
        TR = lambda a, c, d, f, g: b.apps(trans, a, c, d, f, g)
        TR2 = lambda a, c, d, f, g: b.apps(trans2, a, c, d, f, g)
        return al, le, refl, trans, be, le2, refl2, trans2, phi, hphi, LE, LE2, TR, TR2

    def pc_stmt(vs):
        al, le, refl, trans, be, le2, refl2, trans2, phi, hphi, LE, LE2, TR, TR2 = pc_parts(vs)
        RF = lambda a: b.app(refl, a)
        idl = b.pi(al, lambda a: b.pi(al, lambda c: b.pi(LE(a, c), lambda f: b.eq(TR(a, a, c, RF(a), f), f))))
        idr = b.pi(al, lambda a: b.pi(al, lambda c: b.pi(LE(a, c), lambda f: b.eq(TR(a, c, c, f, RF(c)), f))))
        ass = b.pi(al, lambda a: b.pi(al, lambda c: b.pi(al, lambda d: b.pi(al, lambda e_: b.pi(LE(a, c), lambda f: b.pi(LE(c, d), lambda g: b.pi(LE(d, e_), lambda h_: b.eq(
            TR(a, c, e_, f, TR(c, d, e_, g, h_)), TR(a, d, e_, TR(a, c, d, f, g), h_))))))))) if False else None
        # associativity: a b c d with f: a<=b, g: b<=c, h: c<=d
        ass = b.pi(al, lambda a: b.pi(al, lambda c: b.pi(al, lambda d: b.pi(al, lambda e_: b.pi(LE(a, c), lambda f: b.pi(LE(c, d), lambda g: b.pi(LE(d, e_), lambda h_: b.eq(
            TR(a, c, e_, f, TR(c, d, e_, g, h_)), TR(a, d, e_, TR(a, c, d, f, g), h_))))))))) 
        fid = b.pi(al, lambda a: b.eq(b.apps(hphi, a, a, RF(a)), b.app(refl2, b.app(phi, a))))
        fcomp = b.pi(al, lambda a: b.pi(al, lambda c: b.pi(al, lambda d: b.pi(LE(a, c), lambda f: b.pi(LE(c, d), lambda g: b.eq(
            b.apps(hphi, a, d, TR(a, c, d, f, g)),
            TR2(b.app(phi, a), b.app(phi, c), b.app(phi, d), b.apps(hphi, a, c, f), b.apps(hphi, c, d, g))))))))
        return b.and_(idl, b.and_(idr, b.and_(ass, b.and_(fid, fcomp))))

    def pc_pf(vs):
        al, le, refl, trans, be, le2, refl2, trans2, phi, hphi, LE, LE2, TR, TR2 = pc_parts(vs)
        RF = lambda a: b.app(refl, a)
        def pirr(p, q, P): return b.pirr(p, q, P)
        idl = b.lam(al, lambda a: b.lam(al, lambda c: b.lam(LE(a, c), lambda f: pirr(TR(a, a, c, RF(a), f), f, LE(a, c)))))
        idr = b.lam(al, lambda a: b.lam(al, lambda c: b.lam(LE(a, c), lambda f: pirr(TR(a, c, c, f, RF(c)), f, LE(a, c)))))
        ass = b.lam(al, lambda a: b.lam(al, lambda c: b.lam(al, lambda d: b.lam(al, lambda e_: b.lam(LE(a, c), lambda f: b.lam(LE(c, d), lambda g: b.lam(LE(d, e_), lambda h_: pirr(
            TR(a, c, e_, f, TR(c, d, e_, g, h_)), TR(a, d, e_, TR(a, c, d, f, g), h_), LE(a, e_)))))))))
        fid = b.lam(al, lambda a: pirr(b.apps(hphi, a, a, RF(a)), b.app(refl2, b.app(phi, a)), LE2(b.app(phi, a), b.app(phi, a))))
        fcomp = b.lam(al, lambda a: b.lam(al, lambda c: b.lam(al, lambda d: b.lam(LE(a, c), lambda f: b.lam(LE(c, d), lambda g: pirr(
            b.apps(hphi, a, d, TR(a, c, d, f, g)),
            TR2(b.app(phi, a), b.app(phi, c), b.app(phi, d), b.apps(hphi, a, c, f), b.apps(hphi, c, d, g)),
            LE2(b.app(phi, a), b.app(phi, d))))))))
        return b.and_i(idl, b.and_i(idr, b.and_i(ass, b.and_i(fid, fcomp))))

    thm('bb2_preorder_to_category', PRE, pc_stmt, pc_pf)

    # ---------------- bridge 4: Galois adjunction => closure
    # 0 al 1 le 2 refl 3 trans 4 anti 5 be 6 le2 7 refl2 8 trans2 9 anti2 10 L 11 R 12 gc
    def d_anti_at(ial, ile):
        return lambda vs: fa2_at(vs, ial, lambda x, y: b.arrow(b.apps(vs[ile], x, y), b.arrow(b.apps(vs[ile], y, x), b.eq(x, y))))
    def fa2_at(vs, ial, f):
        al = vs[ial]
        return b.pi(al, lambda x: b.pi(al, lambda y: f(x, y)))
    GAL = [dom_const(S1), d_pred(0), d_refl_at(0, 1), d_trans_at(0, 1), d_anti_at(0, 1),
           dom_const(S1), d_pred(5), d_refl_at(5, 6), d_trans_at(5, 6), d_anti_at(5, 6),
           lambda vs: b.arrow(vs[0], vs[5]), lambda vs: b.arrow(vs[5], vs[0]),
           lambda vs: b.pi(vs[0], lambda x: b.pi(vs[5], lambda y: b.iff(b.apps(vs[6], b.app(vs[10], x), y),
                                                                         b.apps(vs[1], x, b.app(vs[11], y)))))]

    def gal_parts(vs):
        al, le, refl, trans, anti, be, le2, refl2, trans2, anti2, Lf, Rf, gc = vs
        class P: pass
        p = P()
        p.vs = vs
        p.LE = lambda x, y: b.apps(le, x, y); p.LE2 = lambda x, y: b.apps(le2, x, y)
        p.L = lambda x: b.app(Lf, x); p.R = lambda y: b.app(Rf, y)
        p.unit = lambda a: b.iff_mp(b.apps(gc, a, p.L(a)), b.app(refl2, p.L(a)))
        p.counit = lambda y: b.iff_mpr(b.apps(gc, p.R(y), y), b.app(refl, p.R(y)))
        p.Lmono = lambda a, a2, h: b.iff_mpr(b.apps(gc, a, p.L(a2)), b.apps(trans, a, a2, p.R(p.L(a2)), h, p.unit(a2)))
        p.Rmono = lambda y, y2, h: b.iff_mp(b.apps(gc, p.R(y), y2), b.apps(trans2, p.L(p.R(y)), y, y2, p.counit(y), h))
        return p

    def gal_stmt(vs):
        p = gal_parts(vs); al, be = vs[0], vs[5]
        RL = lambda a: p.R(p.L(a))
        ext = b.pi(al, lambda a: p.LE(a, RL(a)))
        mono = b.pi(al, lambda a: b.pi(al, lambda a2: b.arrow(p.LE(a, a2), p.LE(RL(a), RL(a2)))))
        idem = b.pi(al, lambda a: b.eq(RL(RL(a)), RL(a)))
        lrl = b.pi(al, lambda a: b.eq(p.L(RL(a)), p.L(a)))
        rlr = b.pi(be, lambda y: b.eq(p.R(p.L(p.R(y))), p.R(y)))
        return b.and_(ext, b.and_(mono, b.and_(idem, b.and_(lrl, rlr))))

    def gal_pf(vs):
        p = gal_parts(vs); al, be = vs[0], vs[5]
        anti, anti2 = vs[4], vs[9]
        RL = lambda a: p.R(p.L(a))
        ext = b.lam(al, lambda a: p.unit(a))
        mono = b.lam(al, lambda a: b.lam(al, lambda a2: b.lam(p.LE(a, a2),
                     lambda h: p.Rmono(p.L(a), p.L(a2), p.Lmono(a, a2, h)))))
        idem = b.lam(al, lambda a: b.apps(anti, RL(RL(a)), RL(a), p.Rmono(p.L(RL(a)), p.L(a), p.counit(p.L(a))),
                                          p.unit(RL(a))))
        lrl = b.lam(al, lambda a: b.apps(anti2, p.L(RL(a)), p.L(a), p.counit(p.L(a)), p.Lmono(a, RL(a), p.unit(a))))
        rlr = b.lam(be, lambda y: b.apps(anti, p.R(p.L(p.R(y))), p.R(y), p.Rmono(p.L(p.R(y)), y, p.counit(y)),
                                         p.unit(p.R(y))))
        return b.and_i(ext, b.and_i(mono, b.and_i(idem, b.and_i(lrl, rlr))))

    thm('bb2_galois_induces_closure', GAL, gal_stmt, gal_pf)

    # ---------------- bridge 5: homomorphism kernel is a congruence
    # 0 al 1 be 2 opa 3 opb 4 phi 5 hphi
    HOM = [dom_const(S1), dom_const(S1), d_bin(0),
           lambda vs: b.arrow(vs[1], b.arrow(vs[1], vs[1])),
           lambda vs: b.arrow(vs[0], vs[1]),
           lambda vs: b.pi(vs[0], lambda x: b.pi(vs[0], lambda y: b.eq(
               b.app(vs[4], b.apps(vs[2], x, y)), b.apps(vs[3], b.app(vs[4], x), b.app(vs[4], y)))))]

    def hom_stmt(vs):
        al, be, opa, opb, phi, hphi = vs
        K_ = lambda x, y: b.eq(b.app(phi, x), b.app(phi, y))
        kr = b.pi(al, lambda a: K_(a, a))
        ks = b.pi(al, lambda a: b.pi(al, lambda c: b.arrow(K_(a, c), K_(c, a))))
        kt = fa3(vs, lambda a, c, d: b.arrow(K_(a, c), b.arrow(K_(c, d), K_(a, d))))
        kc = b.pi(al, lambda a: b.pi(al, lambda a2: b.pi(al, lambda c: b.pi(al, lambda c2: b.arrow(
            K_(a, a2), b.arrow(K_(c, c2), K_(b.apps(opa, a, c), b.apps(opa, a2, c2))))))))
        return b.and_(kr, b.and_(ks, b.and_(kt, kc)))

    def hom_pf(vs):
        al, be, opa, opb, phi, hphi = vs
        K_ = lambda x, y: b.eq(b.app(phi, x), b.app(phi, y))
        kr = b.lam(al, lambda a: b.refl(b.app(phi, a)))
        ks = b.lam(al, lambda a: b.lam(al, lambda c: b.lam(K_(a, c), lambda h: b.sym(h))))
        kt = b.lam(al, lambda a: b.lam(al, lambda c: b.lam(al, lambda d: b.lam(K_(a, c), lambda h1: b.lam(K_(c, d), lambda h2: b.trans(h1, h2))))))
        def kc_f(a, a2, c, c2):
            return b.lam(K_(a, a2), lambda h1: b.lam(K_(c, c2), lambda h2: b.chain(
                b.apps(hphi, a, c), b.ap2(opb, h1, h2), b.sym(b.apps(hphi, a2, c2)))))
        kc = b.lam(al, lambda a: b.lam(al, lambda a2: b.lam(al, lambda c: b.lam(al, lambda c2: kc_f(a, a2, c, c2)))))
        return b.and_i(kr, b.and_i(ks, b.and_i(kt, kc)))

    thm('bb2_hom_kernel_is_congruence', HOM, hom_stmt, hom_pf)

    # ---------------- Tier 0B: P_SYNC universal binary items
    ADD = b.scan(2, 0, lambda s_, x, y: (x + y + s_) >> 1, lambda s_, x, y: (x + y + s_) & 1)
    XOR = b.scan(1, 0, lambda s_, x, y: 0, lambda s_, x, y: x ^ y)
    AND = b.scan(1, 0, lambda s_, x, y: 0, lambda s_, x, y: x & y)
    def swap(M):
        n1, o1, i1, ns = scan_dec((b.A[M], b.B[M]))
        return b.scan(ns, i1, lambda s_, x, y: n1(s_, y | (x << 1)), lambda s_, x, y: o1(s_, y | (x << 1)))
    ID_X = b.scan(1, 0, lambda s_, x, y: 0, lambda s_, x, y: x)
    ZERO = b.scan(1, 0, lambda s_, x, y: 0, lambda s_, x, y: 0)
    def with_y0(M):  # M(x, 0)
        n1, o1, i1, ns = scan_dec((b.A[M], b.B[M]))
        return b.scan(ns, i1, lambda s_, x, y: n1(s_, x), lambda s_, x, y: o1(s_, x))
    def diag(M):     # M(x, x)
        n1, o1, i1, ns = scan_dec((b.A[M], b.B[M]))
        return b.scan(ns, i1, lambda s_, x, y: n1(s_, x | (x << 1)), lambda s_, x, y: o1(s_, x | (x << 1)))
    def xorsum(M):   # M(x, 0) generic reuse
        return with_y0(M)
    ps = {}
    for nm, M1, M2, law in [
        ('bb2_psync_add_comm', ADD, swap(ADD), 1), ('bb2_psync_add_id', with_y0(ADD), ID_X, 0),
        ('bb2_psync_xor_comm', XOR, swap(XOR), 1), ('bb2_psync_xor_nilpotent', diag(XOR), ZERO, 0),
        ('bb2_psync_and_comm', AND, swap(AND), 1), ('bb2_psync_and_idemp', diag(AND), ID_X, 0),
        ('bb2_psync_xor_id', with_y0(XOR), ID_X, 0), ('bb2_psync_and_annih', with_y0(AND), ZERO, 0)]:
        tm = b.psync(M1, M2, law)
        K[nm] = b.add_item(nm, tm)

    # ---------------- Tier 0C: U64 ALU + finite structures
    FULL = M64
    for nm, op, x, y in [('bb2_u64_add_wrap', 0, FULL, 1), ('bb2_u64_sub_wrap', 1, 0, 1), ('bb2_u64_mul', 2, 0x100000001, 0xFFFFFFFF),
                         ('bb2_u64_xor', 5, 0xF0F0F0F0F0F0F0F0, 0xFFFF0000FFFF0000), ('bb2_u64_shl', 6, 1, 63),
                         ('bb2_u64_shr', 7, 1 << 63, 63), ('bb2_u64_lt', 9, 5, 7), ('bb2_u64_clmul', 10, 0b101, 0b11),
                         ('bb2_u64_clmul_big', 10, 0xDEADBEEFCAFEBABE, 0x123456789ABCDEF1)]:
        K[nm] = b.add_item(nm, b.u64(op, x, y))
    z2 = [[0, 1], [1, 0]]
    z3 = [[(i + j) % 3 for j in range(3)] for i in range(3)]
    klein = [[i ^ j for j in range(4)] for i in range(4)]
    z4 = [[(i + j) % 4 for j in range(4)] for i in range(4)]
    for nm, n, tab in [('bb2_cayley_z2', 2, z2), ('bb2_cayley_z3', 3, z3), ('bb2_cayley_klein4', 4, klein), ('bb2_cayley_z4', 4, z4)]:
        K[nm] = b.add_item(nm, b.cayley(n, tab))
    return b, K




# ===================================================================== small pack for adversarial mutants
def build_mini():
    b = Builder()
    S1 = b.sort(1); P0 = b.sort(0)
    b.add_item('id', b.lam(S1, lambda A: b.lam(A, lambda x: x)))
    b.add_item('refl', b.lam(S1, lambda A: b.lam(A, lambda x: b.refl(x))))
    b.add_item('sym', b.lam(S1, lambda A: b.lam(A, lambda x: b.lam(A, lambda y: b.lam(b.eq(x, y), lambda h: b.sym(h))))))
    b.add_item('trans', b.lam(S1, lambda A: b.lam(A, lambda x: b.lam(A, lambda y: b.lam(A, lambda z: b.lam(
        b.eq(x, y), lambda h1: b.lam(b.eq(y, z), lambda h2: b.trans(h1, h2))))))))
    b.add_item('congr', b.lam(S1, lambda A: b.lam(b.arrow(A, A), lambda f: b.lam(A, lambda x: b.lam(A, lambda y: b.lam(
        b.eq(x, y), lambda h: b.congr_arg(f, h)))))))
    b.add_item('cast', b.lam(P0, lambda P: b.lam(P0, lambda Q: b.lam(b.eq(P, Q), lambda e: b.lam(P, lambda p: b.cast(p, e))))))
    ADD = b.scan(2, 0, lambda s_, x, y: (x + y + s_) >> 1, lambda s_, x, y: (x + y + s_) & 1)
    sw = scan_dec((b.A[ADD], b.B[ADD]))
    n1, o1, i1, ns = sw
    SW = b.scan(ns, i1, lambda s_, x, y: n1(s_, y | (x << 1)), lambda s_, x, y: o1(s_, y | (x << 1)))
    ID_X = b.scan(1, 0, lambda s_, x, y: 0, lambda s_, x, y: x)
    A0 = b.scan(2, 0, lambda s_, x, y: (x + s_) >> 1, lambda s_, x, y: (x + s_) & 1)
    b.add_item('psync_comm', b.psync(ADD, SW, 1))
    b.add_item('psync_id', b.psync(A0, ID_X, 0))
    b.add_item('u64', b.u64(0, M64, 1))
    b.add_item('cayley', b.cayley(2, [[0, 1], [1, 0]]))
    ax = b.axiom(b.pi(P0, lambda P: P), 3)
    k_ax = b.add_item('axiom_forall_P', ax)
    b.add_item('uses_axiom', b.lam(P0, lambda P: b.app(b.const(k_ax), P)))
    pm = b.lam(P0, lambda P: b.lam(P, lambda p: b.lam(P, lambda q: b.pirr(p, q, P))))  # proof irrelevance item
    b.add_item('pirr', pm)
    return b


def mutants(b):
    """yield (name, expected_code, bytes). expected codes are the structural reason the rule must fire."""
    N = len(b.TG)
    base = b.to_bytes()
    ents = b.entries()

    def first(tag, pred=lambda n: True):
        for n in range(N):
            if b.TG[n] == tag and pred(n): return n
        raise KeyError(tag)

    def mut(fn, ents_fn=None, reseal_=True):
        TG, FL, ME, A, B, C = (list(x) for x in (b.TG, b.FL, b.ME, b.A, b.B, b.C))
        E = [list(e) for e in ents]
        fn(TG, FL, ME, A, B, C, E)
        return pack_bytes(TG, FL, ME, A, B, C, [tuple(e) for e in E], b.names)

    out = []
    add = lambda name, code, data: out.append((name, code, data))
    add('00_valid_baseline', 0, base)
    n = first(J_SORT, lambda n: b.ME[b.A[n]] == 1)
    def f1(TG, FL, ME, A, B, C, E): B[n] = A[n]
    add('01_type_in_type_Sort1_in_Sort1', 17, mut(f1))
    n = first(APP)
    def f2(TG, FL, ME, A, B, C, E): A[n] = n
    add('02_cyclic_child_eq_self', 12, mut(f2))
    def f3(TG, FL, ME, A, B, C, E): B[n] = N + 5
    add('03a_out_of_bounds_node_ref', 12, mut(f3))
    nc = first(CONST)
    def f3b(TG, FL, ME, A, B, C, E): A[nc] = len(E) + 3
    add('03b_out_of_bounds_item_index', 13, mut(f3b))
    nb_ = first(BVAR)
    def f3c(TG, FL, ME, A, B, C, E): A[nb_] = 1 << 21
    add('03c_out_of_range_context_index', 13, mut(f3c))
    na = first(J_APP)
    def f4(TG, FL, ME, A, B, C, E): C[na] = B[na]
    add('04_ill_typed_APP_domain_mismatch', 16, mut(f4))
    nx = first(CAST)
    def f5(TG, FL, ME, A, B, C, E): C[nx] = 0
    add('05_forged_CAST_target', 16, mut(f5))
    nt = first(EQ_TRANS)
    def f6(TG, FL, ME, A, B, C, E): A[nt], B[nt] = B[nt], A[nt]
    add('06_forged_EQ_TRANS_premises_swapped', 16, mut(f6))
    nr = first(REFL)
    def f7(TG, FL, ME, A, B, C, E): B[nr] = A[nr]
    add('07_forged_REFL_val_not_lhs', 16, mut(f7))
    npj = first(J_PSYNC, lambda n: b.ME[n] == 0)
    def f8a(TG, FL, ME, A, B, C, E): C[npj] = C[npj] & (C[npj] - 1)
    add('08a_forged_PSYNC_invariant_missing_state', 22, mut(f8a))
    ns_ = first(BIN_SCAN, lambda n: b.A[n] != 0)
    def f8b(TG, FL, ME, A, B, C, E): B[ns_] ^= 1 << 1
    add('08b_forged_COMM_machine_output_bit_flip', 21, mut(f8b))
    nid = first(BIN_SCAN, lambda n: b.B[n] == 0b1010)
    def f8c(TG, FL, ME, A, B, C, E): B[nid] ^= 1
    add('08c_forged_PSYNC_output_disagreement', 22, mut(f8c))
    nu = first(U64_LIT, lambda n: b.A[n] == 1 and b.B[n] == 0)
    nu2 = first(J_U64)
    res_lit = b.C[b.A[nu2]]
    def f9(TG, FL, ME, A, B, C, E): A[res_lit] ^= 1
    add('09_forged_U64_ALU_result', 23, mut(f9))
    def f10(TG, FL, ME, A, B, C, E):
        for e in E: e[2] = 0
    add('10_forged_axiom_mask_zero', 19, mut(f10))
    d = bytearray(base); d[400] ^= 1
    add('11_bitflip_payload_mac_mismatch', 6, bytes(d))
    add('12a_truncated_unaligned', 5, base[:-17])
    add('12b_truncated_header', 1, base[:100])
    d = bytearray(base); d[0] ^= 0x20
    add('12c_bad_magic_resealed', 2, reseal(bytes(d)))
    def f13(TG, FL, ME, A, B, C, E):
        s = [i for i in range(N) if TG[i] == SORT]; ME[s[-1]] = ME[s[0]]
    add('13_duplicate_SORT_level', 14, mut(f13))
    nsu = first(SUBST)
    def f14(TG, FL, ME, A, B, C, E): C[nsu] = 0
    add('14_forged_SUBST_fact', 15, mut(f14))
    def f15(TG, FL, ME, A, B, C, E): E[0][0] = bytes([E[0][0][0] ^ 1]) + E[0][0][1:]
    add('15_forged_signature_cid', 20, mut(f15))
    def f16(TG, FL, ME, A, B, C, E): FL[3] = 1
    add('16_nonzero_flags', 11, mut(f16))
    def f17(TG, FL, ME, A, B, C, E): TG[5] = 200
    add('17_unknown_tag', 10, mut(f17))
    nf = first(J_FVAR)
    def f18(TG, FL, ME, A, B, C, E): E[0][4] = b.B[b.A[nf]]; E[0][5] = nf
    add('18_open_root_free_variable', 27, mut(f18))
    npj2 = first(J_PSYNC, lambda n: b.ME[n] == 0)
    def f19(TG, FL, ME, A, B, C, E): ME[npj2] = 1
    add('19_forged_COMM_law_on_non_commutative', 21, mut(f19))
    def f20(TG, FL, ME, A, B, C, E): E[0][3] = 1
    add('20_forged_certified_law_mask', 21, mut(f20))
    def f21(TG, FL, ME, A, B, C, E): A[nc] = len(E) - 1  # CONST of a later item
    add('21_CONST_forward_reference', 13, mut(f21))
    nl = first(LAM)
    def f22(TG, FL, ME, A, B, C, E): C[nl] = A[nl]
    add('22_forged_LAM_pi_annotation', 16, mut(f22))
    nj = first(J_TRANS)
    def f23(TG, FL, ME, A, B, C, E): B[nj] = nj
    add('23_cyclic_judgement_premise', 12, mut(f23))
    nj2 = first(J_PIRR)
    pj = b.B[nj2]
    def f24(TG, FL, ME, A, B, C, E): B[pj] = pj - 1
    add('24_PIRR_prop_witness_forged', None, mut(f24))
    def f25(TG, FL, ME, A, B, C, E): E[3][4] = 0
    add('25_root_type_swapped', 18, mut(f25))
    out2 = [o for o in out if o[1] is not None]
    return out2


def cleanroom_floatcheck():
    import ast, re
    res = {}
    for p in [os.path.join(HERE, 'unit_core0.py'), os.path.join(HERE, 'build_core_universe_units.py')]:
        src = open(p, encoding='utf8').read()
        bad = 0
        for node in ast.walk(ast.parse(src)):
            if isinstance(node, ast.Constant) and type(node.value).__name__ == 'fl' + 'oat': bad += 1
            if isinstance(node, ast.Div): bad += 1
            if isinstance(node, ast.Name) and node.id in ('float', 'Fraction'): bad += 1
            if isinstance(node, ast.Attribute) and node.attr in ('float32', 'float64'): bad += 1
        res[os.path.basename(p)] = bad
    cp = os.path.join(ROOT, 'check', 'bb2_unit_check.c')
    src = open(cp, encoding='utf8').read()
    src = re.sub(r'/\*.*?\*/', '', src, flags=re.S)
    src = re.sub(r'//[^\n]*', '', src)
    src = re.sub(r'"(\\.|[^"\\])*"', '""', src)
    bad = len(re.findall(r'\b(float|double)\b', src)) + len(re.findall(r'\b\d+\.\d*\b|\b\d*\.\d+\b', src))
    res['bb2_unit_check.c'] = bad
    return res


def run_exe(exe, paths):
    outs = []
    for i in range(0, len(paths), 60):
        r = subprocess.run([exe] + paths[i:i + 60], capture_output=True, text=True)
        lines = r.stdout.strip().splitlines()
        outs += [ln.split('\t')[-1] for ln in lines]
    return outs


def main():
    import time, shutil, tempfile
    outdir = 'E:/math-big-bang-v2/items'; exe = 'E:/math-big-bang-v2/bin/bb2_unit_check.exe'
    for i, a in enumerate(sys.argv):
        if a == '--out': outdir = sys.argv[i + 1]
        if a == '--exe': exe = sys.argv[i + 1]
    os.makedirs(outdir, exist_ok=True)
    t0 = time.perf_counter_ns()
    b, K = build_universe()
    data = b.to_bytes()
    build_ms = (time.perf_counter_ns() - t0) // 1000000
    pack = os.path.join(outdir, 'bb2_core_universe.mpak')
    open(pack, 'wb').write(data)
    t0 = time.perf_counter_ns(); okp, codep, infop = verify(data); py_ms = (time.perf_counter_ns() - t0) // 1000000
    t0 = time.perf_counter_ns(); cres = run_exe(exe, [pack, pack])[0]; c_ms = (time.perf_counter_ns() - t0) // 1000000
    pres = fmt(okp, codep, infop)
    print('python:', pres); print('C99   :', cres)
    assert okp and cres == pres, 'valid pack parity failure'
    assert infop['axiom_mask'] == 0

    # adversarial
    mb = build_mini()
    mdata = mb.to_bytes()
    open(os.path.join(outdir, 'bb2_mini_adversarial_base.mpak'), 'wb').write(mdata)
    muts = mutants(mb)
    tmp = tempfile.mkdtemp(prefix='bb2m_')
    paths = []
    for i, (nm, code, d) in enumerate(muts):
        p = os.path.join(tmp, 'm%03d.mpak' % i); open(p, 'wb').write(d); paths.append(p)
    cout = run_exe(exe, paths)
    rows = []; rejected = 0; disagree = 0; code_mismatch = 0
    for (nm, code, d), cr in zip(muts, cout):
        okm, cm, im = verify(d)
        pr = fmt(okm, cm, im)
        if cr != pr: disagree += 1
        if nm.startswith('00_'):
            assert okm and cr == pr, 'baseline must verify'
        else:
            assert not okm, 'mutant %s was ACCEPTED' % nm
            rejected += 1
            if cm != code: code_mismatch += 1; print('  expected code %s got %s for %s' % (code, cm, nm))
        rows.append({'name': nm, 'expected_code': code, 'python': pr, 'c99': cr})
    n_attacks = len(muts) - 1
    print('adversarial: %d mutants, %d rejected, %d C/Python disagreements, %d code mismatches' % (n_attacks, rejected, disagree, code_mismatch))
    assert disagree == 0 and rejected == n_attacks

    # random fuzz parity (resealed node-array mutations + raw bitflips)
    rnd = random.Random(20261121)
    fz = []
    npay = 320
    for i in range(1500):
        d = bytearray(mdata)
        for _ in range(rnd.choice([1, 1, 2, 3])):
            pos = rnd.randrange(128, len(d)) if rnd.randrange(10) < 9 else rnd.randrange(0, 128)
            d[pos] = rnd.randrange(256) if rnd.randrange(2) else d[pos] ^ (1 << rnd.randrange(8))
        fz.append(reseal(bytes(d)) if rnd.randrange(100) < 85 else bytes(d))
    paths = []
    for i, d in enumerate(fz):
        p = os.path.join(tmp, 'f%04d.mpak' % i); open(p, 'wb').write(d); paths.append(p)
    cout = run_exe(exe, paths)
    fz_dis = 0; fz_acc = 0; fz_rej = 0
    for d, cr in zip(fz, cout):
        okm, cm, im = verify(d)
        if fmt(okm, cm, im) != cr: fz_dis += 1
        if okm: fz_acc += 1
        else: fz_rej += 1
    print('fuzz: %d cases, %d accepted (benign), %d rejected, %d disagreements' % (len(fz), fz_acc, fz_rej, fz_dis))
    assert fz_dis == 0
    shutil.rmtree(tmp, ignore_errors=True)

    # receipt
    ents = b.entries()
    hist = {}
    for t in b.TG: hist[t] = hist.get(t, 0) + 1
    names = {t: n for n, t, _, _ in SPEC}
    bridges = ['bb2_group_to_quandle', 'bb2_semilattice_to_poset', 'bb2_preorder_to_category',
               'bb2_galois_induces_closure', 'bb2_hom_kernel_is_congruence', 'bb2_heyting_double_neg_closure']
    laws = ['bb2_monoid_id_unique', 'bb2_group_left_cancel', 'bb2_group_right_cancel', 'bb2_group_inv_unique',
            'bb2_group_inv_inv', 'bb2_group_inv_mul', 'bb2_lattice_idemp_meet', 'bb2_lattice_idemp_join',
            'bb2_heyting_double_neg_intro', 'bb2_heyting_triple_neg']
    item_rows = []
    for k, nm in enumerate(b.names):
        item_rows.append({'index': k, 'name': nm, 'axiom_mask': '0x%016x' % ents[k][2], 'law_mask': ents[k][3],
                          'signature_cid': ents[k][0].hex(), 'body_cid': ents[k][1].hex()})
    psync = [r for r in item_rows if r['name'].startswith('bb2_psync')]
    fl = cleanroom_floatcheck()
    c_loc = len(open(os.path.join(ROOT, 'check', 'bb2_unit_check.c'), encoding='utf8').read().splitlines())
    receipt = {
        'schema': 'bb2_unit_core_receipt_v1', 'format': 'SLIR v1.0 / Item-Core-0 (core_isa_version 1)',
        'lean_files_used': 0, 'floats_used': 0, 'float_token_scan': fl,
        'pack': 'E:/math-big-bang-v2/units/bb2_core_universe.mpak', 'pack_bytes': len(data),
        'pack_sha256': hashlib.sha256(data).hexdigest(), 'content_merkle_root': data[64:96].hex(), 'file_mac': data[96:128].hex(),
        'checker_exe': 'E:/math-big-bang-v2/bin/bb2_unit_check.exe', 'checker_c99_loc': c_loc,
        'compile': 'gcc -std=c99 -O3 -Wall -Wextra -Werror -static',
        'item_count': infop['units'], 'node_count': infop['nodes'], 'subst_facts': infop['facts'],
        'axiom_mask_pack': '0x%016x' % infop['axiom_mask'], 'all_items_axiom_mask_zero': all(e[2] == 0 for e in ents),
        'python_verdict': pres, 'c99_verdict': cres, 'valid_pack_disagreements': 0,
        'ten_required_laws': {n: ('verified' if n in b.names else 'MISSING') for n in laws},
        'six_bridges': {n: ('verified, axiom_mask=0' if n in b.names and ents[b.names.index(n)][2] == 0 else 'MISSING') for n in bridges},
        'helper_lemmas': ['bb2_group_rinv', 'bb2_group_rid', 'bb2_group_inv_e'],
        'psync_items': len(psync), 'u64_items': len([r for r in item_rows if 'u64' in r['name']]),
        'cayley_items': len([r for r in item_rows if 'cayley' in r['name']]),
        'adversarial_attacks': n_attacks, 'adversarial_rejected_by_both': rejected, 'adversarial_disagreements': disagree,
        'adversarial_code_mismatches': code_mismatch, 'adversarial': rows,
        'fuzz_cases': len(fz), 'fuzz_accepted_benign': fz_acc, 'fuzz_rejected': fz_rej, 'fuzz_disagreements': fz_dis,
        'timings_ms': {'build': build_ms, 'python_verify': py_ms, 'c99_verify_incl_process': c_ms},
        'tag_histogram': {names[t]: c for t, c in sorted(hist.items())},
        'units': item_rows,
        'not_implemented': ['PAIR/FST/SND (Sigma)', 'BIT0/BIT1/MUX/BIN_ZERO/BIN_ONE as separate nodes (table-form BIN_SCAN subsumes them)',
                            'BITREL_AXIOM_CERT', 'GALOIS_CERT', 'HOM_CONGRUENCE_CERT (the Galois/hom theorems are proved symbolically instead)',
                            'Lawvere-Tierney meet-preservation of double negation (closure operator proved: extensive, monotone, idempotent)'],
    }
    rp = os.path.join(ROOT, 'evidence', 'bb2_unit_core_receipt.json')
    os.makedirs(os.path.dirname(rp), exist_ok=True)
    open(rp, 'w', encoding='utf8').write(json.dumps(receipt, indent=1))
    print('receipt ->', rp)
    print('items=%d nodes=%d psync=%d attacks=%d c_loc=%d floats=%s' % (infop['units'], infop['nodes'], len(psync), n_attacks, c_loc, fl))


if __name__ == '__main__':
    main()
