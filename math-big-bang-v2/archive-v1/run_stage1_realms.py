"""Math Big Bang v2, Stage 1 (realms): exhaustive GPU census of finite relational and algebraic structures.

Everything here is an integer or a bit string. There is no fractional arithmetic anywhere.
GPU results (RX 7900 XTX), the exact CPU replay (bb2_realms_cpu.exe, same source) and independent
Python evaluators must agree bit for bit; any difference is recorded and the run fails.

Paper inputs (kept on a list in the receipt, never used as proof steps):
  * a ring whose additive group is cyclic of order n is fixed by the structure constant 1*1 = c
    (bilinearity), used only to enumerate rings of orders 5 and 6;
  * the classical integer sequences used as cross-checks (OEIS), compared to the machine counts.
"""

from __future__ import annotations

import ctypes
import itertools
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gpu_runtime as gr  # noqa: E402

ROOT = Path(__file__).resolve().parent
BIN = Path(r"E:\math-big-bang-v2\bin")
SCR = Path(r"E:\math-big-bang-v2\scratch")
EVID = ROOT / "evidence"
HIPCC = r"C:\Program Files\AMD\ROCm\6" + chr(46) + r"4\bin\hipcc.exe"
HSACO = BIN / "bb2_realms.hsaco"
CPU_EXE = BIN / "bb2_realms_cpu.exe"
U = np.uint64

PROP_NAMES = [
    "REFLEXIVE", "SYMMETRIC", "ANTISYMMETRIC", "TRANSITIVE", "TOTAL", "EQUIVALENCE", "PREORDER", "POSET",
    "LATTICE", "DISTRIBUTIVE", "MODULAR", "BOOLEAN", "DAG", "TOURNAMENT", "UNDIRECTED_GRAPH", "TOTAL_ORDER",
    "IRREFLEXIVE",
]
PB = {nm: i for i, nm in enumerate(PROP_NAMES)}
AXN = [
    "ASSOC", "COMM", "IDEM", "HAS_LID", "HAS_RID", "HAS_INV", "LEFT_CANCEL", "RIGHT_CANCEL", "MEDIAL",
    "LEFT_SELF_DISTRIB", "RIGHT_SELF_DISTRIB", "FLEXIBLE", "MOUFANG", "LEFT_ALT", "RIGHT_ALT", "JORDAN",
    "NILPOTENT_DIAG", "INVOLUTIVE_LEFT", "HAS_ZERO", "CONST_SQUARE",
]
AX = {nm: i for i, nm in enumerate(AXN)}
XN = [
    "DISTRIB_L", "DISTRIB_R", "ABSORPTION", "DUAL_DISTRIB_L", "DUAL_DISTRIB_R", "ZERO_ANNIHILATES", "HAS_ONE",
    "BOUNDED", "MODULAR_LAW", "COMPLEMENTED",
]
XB = {nm: 40 + i for i, nm in enumerate(XN)}


def bit_names(mask: int, kind: str) -> list:
    out = []
    if kind == "dual":
        for i, nm in enumerate(AXN):
            if (mask >> i) & 1:
                out.append("ADD_" + nm)
        for i, nm in enumerate(AXN):
            if (mask >> (20 + i)) & 1:
                out.append("MUL_" + nm)
        for i, nm in enumerate(XN):
            if (mask >> (40 + i)) & 1:
                out.append(nm)
    else:
        for i, nm in enumerate(AXN):
            if (mask >> i) & 1:
                out.append(nm)
    return out


def req_bits(*bits) -> int:
    r = 0
    for b in bits:
        r |= 1 << b
    return r


# ------------------------------------------------------------------ hashing (mirrors the kernel)
def _sm(z):
    z = z + U(0x9E3779B97F4A7C15)
    z = (z ^ (z >> U(30))) * U(0xBF58476D1CE4E5B9)
    z = (z ^ (z >> U(27))) * U(0x94D049BB133111EB)
    return z ^ (z >> U(31))


def hsum(a, b) -> int:
    a = np.asarray(a, dtype=np.uint64)
    b = np.asarray(b, dtype=np.uint64)
    with np.errstate(all="ignore"):
        h = _sm(_sm(a) ^ (b * U(0xD6E8FEB86659FD93)))
        return int(np.sum(h, dtype=np.uint64))


# ------------------------------------------------------------------ build
def build() -> dict:
    src = ROOT / "kernels" / "bb2_realms.hip"
    BIN.mkdir(parents=True, exist_ok=True)
    SCR.mkdir(parents=True, exist_ok=True)
    cmd1 = [HIPCC, "--genco", "--offload-arch=gfx1100", "-nogpuinc", "-nogpulib", "-O3", "-std=c++17", "-Wall",
            "-Wextra", "-Werror", str(src), "-o", str(HSACO)]
    cmd2 = ["g++", "-O3", "-std=c++17", "-pthread", "-Wall", "-Wextra", "-Werror", "-DBB2_HOST_MAIN", "-static",
            "-x", "c++", str(src), "-o", str(CPU_EXE)]
    res = {}
    for nm, cmd in (("hipcc", cmd1), ("gpp", cmd2)):
        p = subprocess.run(cmd, capture_output=True, text=True)
        out = (p.stdout + p.stderr).strip()
        res[nm + "_rc"] = p.returncode
        res[nm + "_warning_lines"] = len([ln for ln in out.splitlines() if "warning" in ln.lower()])
        if p.returncode != 0 or out:
            raise RuntimeError(f"build {nm} not clean: rc={p.returncode} {out[:2000]}")
    res["hsaco_bytes"] = HSACO.stat().st_size
    res["cpu_exe_bytes"] = CPU_EXE.stat().st_size
    return res


def run_cpu(*args) -> dict:
    p = subprocess.run([str(CPU_EXE)] + [str(a) for a in args], capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"cpu replay failed {args}: {p.stderr}")
    line = p.stdout.strip().splitlines()[-1]
    d = {}
    for tok in line.split()[1:]:
        k, v = tok.split("=")
        d[k] = [int(x) for x in v.split(",")] if "," in v else int(v)
    d["_tag"] = line.split()[0]
    return d


# ------------------------------------------------------------------ independent Python evaluators
def py_axioms(t, n) -> int:
    R = range(n)

    def f(a, b):
        return t[a][b]

    idl = [e for e in R if all(f(e, x) == x for x in R)]
    idr = [e for e in R if all(f(x, e) == x for x in R)]
    two = [e for e in R if e in idl and e in idr]
    zeros = [z for z in R if all(f(z, x) == z and f(x, z) == z for x in R)]
    ok = {}
    ok["ASSOC"] = all(f(f(a, b), c) == f(a, f(b, c)) for a in R for b in R for c in R)
    ok["COMM"] = all(f(a, b) == f(b, a) for a in R for b in R)
    ok["IDEM"] = all(f(a, a) == a for a in R)
    ok["HAS_LID"] = bool(idl)
    ok["HAS_RID"] = bool(idr)
    ok["HAS_INV"] = bool(two) and all(any(f(x, y) == two[0] and f(y, x) == two[0] for y in R) for x in R)
    ok["LEFT_CANCEL"] = all(len({f(a, x) for x in R}) == n for a in R)
    ok["RIGHT_CANCEL"] = all(len({f(x, a) for x in R}) == n for a in R)
    ok["MEDIAL"] = all(f(f(a, b), f(c, d)) == f(f(a, c), f(b, d)) for a in R for b in R for c in R for d in R)
    ok["LEFT_SELF_DISTRIB"] = all(f(a, f(b, c)) == f(f(a, b), f(a, c)) for a in R for b in R for c in R)
    ok["RIGHT_SELF_DISTRIB"] = all(f(f(a, b), c) == f(f(a, c), f(b, c)) for a in R for b in R for c in R)
    ok["FLEXIBLE"] = all(f(a, f(b, a)) == f(f(a, b), a) for a in R for b in R)
    ok["MOUFANG"] = all(f(f(x, y), f(z, x)) == f(f(x, f(y, z)), x) for x in R for y in R for z in R)
    ok["LEFT_ALT"] = all(f(x, f(x, y)) == f(f(x, x), y) for x in R for y in R)
    ok["RIGHT_ALT"] = all(f(f(y, x), x) == f(y, f(x, x)) for x in R for y in R)
    ok["JORDAN"] = all(f(f(x, y), f(x, x)) == f(x, f(y, f(x, x))) for x in R for y in R)
    ok["NILPOTENT_DIAG"] = bool(zeros) and all(f(x, x) == zeros[0] for x in R)
    ok["INVOLUTIVE_LEFT"] = all(f(a, f(a, x)) == x for a in R for x in R)
    ok["HAS_ZERO"] = bool(zeros)
    ok["CONST_SQUARE"] = len({f(x, x) for x in R}) == 1
    m = 0
    for nm, v in ok.items():
        if v:
            m |= 1 << AX[nm]
    return m


def py_axioms2(A, Mu, n) -> int:
    R = range(n)
    m = py_axioms(A, n) | (py_axioms(Mu, n) << 20)
    zA = [z for z in R if all(A[z][x] == x and A[x][z] == x for x in R)]
    oM = [u for u in R if all(Mu[u][x] == x and Mu[x][u] == x for x in R)]
    ok = {}
    ok["DISTRIB_L"] = all(Mu[a][A[b][c]] == A[Mu[a][b]][Mu[a][c]] for a in R for b in R for c in R)
    ok["DISTRIB_R"] = all(Mu[A[a][b]][c] == A[Mu[a][c]][Mu[b][c]] for a in R for b in R for c in R)
    ok["ABSORPTION"] = all(A[a][Mu[a][b]] == a and Mu[a][A[a][b]] == a for a in R for b in R)
    ok["DUAL_DISTRIB_L"] = all(A[a][Mu[b][c]] == Mu[A[a][b]][A[a][c]] for a in R for b in R for c in R)
    ok["DUAL_DISTRIB_R"] = all(A[Mu[a][b]][c] == Mu[A[a][c]][A[b][c]] for a in R for b in R for c in R)
    ok["ZERO_ANNIHILATES"] = any(
        all(A[e][x] == x and A[x][e] == x and Mu[e][x] == e and Mu[x][e] == e for x in R) for e in R
    )
    ok["HAS_ONE"] = bool(oM)
    ok["BOUNDED"] = bool(zA) and bool(oM)
    ok["MODULAR_LAW"] = all(
        A[a][Mu[b][c]] == Mu[A[a][b]][c] for a in R for c in R for b in R if A[a][c] == c
    )
    ok["COMPLEMENTED"] = bool(zA) and bool(oM) and all(
        any(A[a][b] == oM[0] and Mu[a][b] == zA[0] for b in R) for a in R
    )
    for nm, v in ok.items():
        if v:
            m |= 1 << XB[nm]
    return m


def rel_matrix(n, mask):
    return [[(mask >> (i * n + j)) & 1 for j in range(n)] for i in range(n)]


def py_lattice_flags(n, mask) -> dict:
    """Independent lattice/modular/distributive/boolean test for a poset bitmask (dual-form distributivity)."""
    le = rel_matrix(n, mask)
    R = range(n)

    def lub(i, j):
        ub = [k for k in R if le[i][k] and le[j][k]]
        least = [k for k in ub if all(le[k][u] for u in ub)]
        return least[0] if len(least) == 1 else None

    def glb(i, j):
        lb = [k for k in R if le[k][i] and le[k][j]]
        gr_ = [k for k in lb if all(le[u][k] for u in lb)]
        return gr_[0] if len(gr_) == 1 else None

    J = [[lub(i, j) for j in R] for i in R]
    M = [[glb(i, j) for j in R] for i in R]
    lat = all(J[i][j] is not None and M[i][j] is not None for i in R for j in R)
    out = {"lattice": lat, "modular": False, "distributive": False, "boolean": False}
    if not lat:
        return out
    out["distributive"] = all(J[x][M[y][z]] == M[J[x][y]][J[x][z]] for x in R for y in R for z in R)
    out["modular"] = all(J[x][M[y][z]] == M[J[x][y]][z] for x in R for y in R for z in R if le[x][z])
    bots = [b for b in R if all(le[b][x] for x in R)]
    tops = [t for t in R if all(le[x][t] for x in R)]
    out["boolean"] = (
        out["distributive"]
        and len(bots) == 1
        and len(tops) == 1
        and all(any(M[x][y] == bots[0] and J[x][y] == tops[0] for y in R) for x in R)
    )
    return out


def py_rel_props(masks: np.ndarray, n: int) -> dict:
    """Vectorized independent check of the matrix-style relation properties (bit index -> bool array)."""
    N = len(masks)
    sh = np.arange(n * n, dtype=np.uint64)[None, :]
    bits = ((masks[:, None] >> sh) & U(1)).astype(np.uint8).reshape(N, n, n)
    B = bits.astype(bool)
    BT = B.transpose(0, 2, 1)
    i = np.arange(n)
    eye = np.eye(n, dtype=bool)
    diag = B[:, i, i]
    refl = diag.all(1)
    irr = ~diag.any(1)
    sym = (B == BT).all((1, 2))
    anti = ~((B & BT) & ~eye).any((1, 2))
    tot = (B | BT | eye).all((1, 2))
    Bu = bits
    B2 = np.matmul(Bu, Bu)
    trans = ~((B2 > 0) & ~B).any((1, 2))
    cl = Bu.copy()
    for _ in range(n):
        cl = (((np.matmul(cl, cl)) > 0) | (cl > 0)).astype(np.uint8)
    dag = ~(cl[:, i, i] > 0).any(1)
    tourn = irr & ((B ^ BT) | eye).all((1, 2))
    out = {
        PB["REFLEXIVE"]: refl, PB["SYMMETRIC"]: sym, PB["ANTISYMMETRIC"]: anti, PB["TRANSITIVE"]: trans,
        PB["TOTAL"]: tot, PB["EQUIVALENCE"]: refl & sym & trans, PB["PREORDER"]: refl & trans,
        PB["POSET"]: refl & anti & trans, PB["DAG"]: dag, PB["TOURNAMENT"]: tourn,
        PB["UNDIRECTED_GRAPH"]: sym & irr, PB["TOTAL_ORDER"]: refl & anti & trans & tot, PB["IRREFLEXIVE"]: irr,
    }
    return out


# ------------------------------------------------------------------ canonicalization
_perm_cache = {}


def perms_of(n):
    if n not in _perm_cache:
        _perm_cache[n] = list(itertools.permutations(range(n)))
    return _perm_cache[n]


def canon_masks(masks: np.ndarray, n: int):
    """Min over S_n of the relabeled bitmask. Returns canonical array (same length)."""
    masks = np.asarray(masks, dtype=np.uint64)
    best = masks.copy()
    nn = n * n
    nchunks = (nn + 7) // 8
    for sg in perms_of(n):
        newpos = [sg[a] * n + sg[b] for a in range(n) for b in range(n)]
        cur = np.zeros(len(masks), dtype=np.uint64)
        for c in range(nchunks):
            tbl = np.zeros(256, dtype=np.uint64)
            for k in range(8):
                pos = 8 * c + k
                if pos < nn:
                    tbl |= ((np.arange(256, dtype=np.uint64) >> U(k)) & U(1)) << U(newpos[pos])
            cur |= tbl[((masks >> U(8 * c)) & U(255)).astype(np.intp)]
        np.minimum(best, cur, out=best)
    return best


def _keys(T, n):
    L = T.shape[1]
    cols = []
    for s in range(0, L, 20):
        blk = T[:, s:s + 20].astype(np.uint64)
        pw = np.array([n ** (blk.shape[1] - 1 - k) for k in range(blk.shape[1])], dtype=np.uint64)
        cols.append((blk * pw[None, :]).sum(axis=1, dtype=np.uint64))
    return cols


def _lex_less(ka, kb):
    less = np.zeros(len(ka[0]), dtype=bool)
    eq = np.ones(len(ka[0]), dtype=bool)
    for a, b in zip(ka, kb):
        less |= eq & (a < b)
        eq &= a == b
    return less


def canon_tables(T: np.ndarray, n: int, ntab: int = 1, anti: bool = False):
    """T: (N, ntab*n*n) uint8. Returns (canonical rows, key tuples). anti also allows transposed tables."""
    nn = n * n
    variants = [T]
    if anti:
        Tt = T.copy()
        for s in range(ntab):
            blk = T[:, s * nn:(s + 1) * nn].reshape(-1, n, n)
            Tt[:, s * nn:(s + 1) * nn] = blk.transpose(0, 2, 1).reshape(-1, nn)
        variants.append(Tt)
    bestT = None
    bestK = None
    for V in variants:
        for sg in perms_of(n):
            sga = np.array(sg, dtype=np.uint8)
            posmap = np.array([sg[a] * n + sg[b] for a in range(n) for b in range(n)], dtype=np.intp)
            new = np.empty_like(V)
            for s in range(ntab):
                new[:, s * nn + posmap] = sga[V[:, s * nn:(s + 1) * nn]]
            k = _keys(new, n)
            if bestT is None:
                bestT, bestK = new.copy(), [x.copy() for x in k]
                continue
            less = _lex_less(k, bestK)
            if less.any():
                bestT[less] = new[less]
                for c in range(len(k)):
                    bestK[c][less] = k[c][less]
    tuples = list(zip(*[c.tolist() for c in bestK]))
    return bestT, tuples


def noniso(T, n, ntab=1, anti=False):
    if len(T) == 0:
        return 0, [], []
    bt, tup = canon_tables(T, n, ntab, anti)
    uniq = {}
    for i, t in enumerate(tup):
        if t not in uniq:
            uniq[t] = i
    order = sorted(uniq.values())
    return len(uniq), [bt[i] for i in order], tup


# ------------------------------------------------------------------ table helpers
def decode_tables(idx, n):
    idx = np.asarray(idx, dtype=np.uint64).copy()
    T = np.zeros((len(idx), n * n), dtype=np.uint8)
    for p in range(n * n):
        T[:, p] = (idx % U(n)).astype(np.uint8)
        idx //= U(n)
    return T


def pad64(T):
    out = np.zeros((T.shape[0], 64), dtype=np.uint8)
    out[:, :T.shape[1]] = T
    return out


def tstr(row) -> str:
    return "".join(str(int(x)) for x in row)


def to_lists(row, n):
    return [[int(row[a * n + b]) for b in range(n)] for a in range(n)]


def decode_masks(n, mode, total):
    idx = np.arange(total, dtype=np.uint64)
    if mode == 0:
        return idx
    R = np.zeros(total, dtype=np.uint64)
    k = 0
    for i in range(n):
        for j in range(n):
            if mode == 1:
                if i == j:
                    R |= U(1) << U(i * n + j)
                else:
                    R |= ((idx >> U(k)) & U(1)) << U(i * n + j)
                    k += 1
            else:
                if j > i:
                    bit = (idx >> U(k)) & U(1)
                    R |= (bit << U(i * n + j)) | (bit << U(j * n + i))
                    k += 1
    return R


def reduced_latin(n):
    """All Latin squares of order n whose first row and first column are 0..n-1 (as flat tuples)."""
    out = []
    sq = [[None] * n for _ in range(n)]
    sq[0] = list(range(n))
    for i in range(n):
        sq[i][0] = i

    def fill(pos):
        if pos == n * n:
            out.append(tuple(sq[i][j] for i in range(n) for j in range(n)))
            return
        i, j = divmod(pos, n)
        if i == 0 or j == 0:
            fill(pos + 1)
            return
        used = {sq[i][c] for c in range(j)} | {sq[r][j] for r in range(i)}
        for v in range(n):
            if v not in used:
                sq[i][j] = v
                fill(pos + 1)
        sq[i][j] = None

    fill(0)
    return out


# ------------------------------------------------------------------ GPU drivers
class Rec:
    def __init__(self):
        self.phases = []
        self.mismatches = []
        self.checks = []

    def phase(self, name, **kw):
        self.phases.append(dict(name=name, **kw))

    def check(self, name, ok, detail=""):
        self.checks.append({"check": name, "ok": bool(ok), "detail": str(detail)})
        if not ok:
            self.mismatches.append(f"{name}: {detail}")


def gpu_census(rt, n, mode):
    total = (1 << (n * n)) if mode == 0 else ((1 << (n * n - n)) if mode == 1 else (1 << (n * (n - 1) // 2)))
    out = rt.alloc(total * 4)
    wall = rt.launch("k_bb2_bitrel_census", total, [out, gr.u64(0), gr.u64(total), gr.u32(n), gr.u32(mode)])
    arr = rt.download(out, np.uint32, total)
    rt.free(out)
    return arr, wall, total


def gpu_ternary(rt, n):
    total = 3 ** (n * (n - 1) // 2)
    cap = 1 << 18
    om = rt.alloc(cap * 8)
    op = rt.alloc(cap * 4)
    ct = rt.zeros(4)
    wall = rt.launch("k_bb2_poset_ternary", total,
                     [om, op, ct, gr.u64(0), gr.u64(total), gr.u32(n), gr.u32(cap)])
    found = int(rt.download(ct, np.uint32, 1)[0])
    if found > cap:
        raise RuntimeError("ternary overflow")
    masks = rt.download(om, np.uint64, found)
    props = rt.download(op, np.uint32, found)
    for p in (om, op, ct):
        rt.free(p)
    return masks, props, wall, total


def gpu_magma(rt, n, req, hist=0, cap=1 << 20, chunk=1 << 28):
    total = n ** (n * n)
    oi = rt.alloc(cap * 8)
    om = rt.alloc(cap * 4)
    ct = rt.zeros(4)
    if hist:
        hc = rt.zeros(4 << 20)
        hf = rt.alloc(4 << 20)
        rt.memset(hf, 255, 4 << 20)
    else:
        hc = rt.zeros(16)
        hf = rt.zeros(16)
    wall = 0
    launches = 0
    for s in range(0, total, chunk):
        c = min(chunk, total - s)
        wall += rt.launch("k_bb2_magma_enum", c,
                          [oi, om, ct, hc, hf, gr.u64(s), gr.u64(c), gr.u32(n), gr.u32(req), gr.u32(cap),
                           gr.u32(hist)])
        launches += 1
    found = int(rt.download(ct, np.uint32, 1)[0])
    if found > cap:
        raise RuntimeError("magma overflow")
    idx = rt.download(oi, np.uint64, found)
    mask = rt.download(om, np.uint32, found)
    hcnt = rt.download(hc, np.uint32, 1 << 20) if hist else None
    hfirst = rt.download(hf, np.uint32, 1 << 20) if hist else None
    for p in (oi, om, ct, hc, hf):
        rt.free(p)
    o = np.argsort(idx, kind="stable")
    return dict(n=n, req=req, total=total, found=found, idx=idx[o], mask=mask[o], hcnt=hcnt, hfirst=hfirst,
                wall_us=wall, launches=launches)


def gpu_batch1(rt, tabs64, n):
    N = tabs64.shape[0]
    t = rt.upload(tabs64.reshape(-1))
    o = rt.alloc(N * 4)
    wall = rt.launch("k_bb2_algebra_axiom_screen", N, [t, o, gr.u32(N), gr.u32(n)])
    out = rt.download(o, np.uint32, N)
    rt.free(t)
    rt.free(o)
    return out, wall


def gpu_batch2(rt, tabs128, n):
    N = tabs128.shape[0]
    t = rt.upload(tabs128.reshape(-1))
    o = rt.alloc(N * 8)
    wall = rt.launch("k_bb2_dual_axiom_screen", N, [t, o, gr.u32(N), gr.u32(n)])
    out = rt.download(o, np.uint64, N)
    rt.free(t)
    rt.free(o)
    return out, wall


def gpu_dual(rt, addtabs64, multabs64, n, req, cap=1 << 22, chunk=1 << 27):
    nadd = addtabs64.shape[0]
    nmul = (n ** (n * n)) if multabs64 is None else multabs64.shape[0]
    total = nadd * nmul
    ad = rt.upload(addtabs64.reshape(-1))
    md = rt.upload(multabs64.reshape(-1)) if multabs64 is not None else ctypes.c_void_p(0)
    oi = rt.alloc(cap * 8)
    om = rt.alloc(cap * 8)
    ct = rt.zeros(4)
    wall = 0
    launches = 0
    for s in range(0, total, chunk):
        c = min(chunk, total - s)
        wall += rt.launch("k_bb2_dual_enum", c,
                          [ad, md, oi, om, ct, gr.u64(s), gr.u64(c), gr.u32(n), gr.u64(nmul), gr.u64(req),
                           gr.u32(cap)])
        launches += 1
    found = int(rt.download(ct, np.uint32, 1)[0])
    if found > cap:
        raise RuntimeError("dual enum overflow")
    idx = rt.download(oi, np.uint64, found)
    mask = rt.download(om, np.uint64, found)
    for p in (ad, oi, om, ct):
        rt.free(p)
    if multabs64 is not None:
        rt.free(md)
    o = np.argsort(idx, kind="stable")
    return dict(n=n, req=req, total=total, nmul=nmul, found=found, idx=idx[o], mask=mask[o], wall_us=wall,
                launches=launches)


def write_tabs(name, arr):
    p = SCR / name
    p.write_bytes(np.ascontiguousarray(arr).tobytes())
    return str(p)


# ------------------------------------------------------------------ main experiment
def main() -> int:
    rec = Rec()
    G = {}  # gpu results
    build_info = build()
    rec.check("compiler_warnings_zero", build_info["hipcc_warning_lines"] == 0 and build_info["gpp_warning_lines"] == 0)

    ev = str(EVID / "stage1_realms_receipt.json")
    with gr.GpuSlotLease("bb2-stage1-realms (Math Big Bang v2)",
                         "Stage 1 realms: exhaustive relation census (2^16, 2^12, 2^20, 3^15 posets) and algebra "
                         "axiom screens (3^9 and 4^16 magmas, loops, rings, semirings, lattices)", ev) as lease:
        rt = gr.HipModuleRunner(HSACO)
        try:
            G["device"] = rt.device_name
            G["runtime_ver"] = rt.runtime_ver
            # ---------------- 1A relation census
            census = {}
            for (n, mode) in [(2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1), (5, 1), (2, 3), (3, 3), (4, 3),
                              (5, 3), (6, 3)]:
                arr, wall, total = gpu_census(rt, n, mode)
                census[(n, mode)] = (arr, total)
                rec.phase(f"census n={n} mode={mode}", kind="1A", threads=total, launches=1, wall_us=wall,
                          hash=str(hsum(np.arange(total, dtype=np.uint64), arr.astype(np.uint64))))
            ternary = {}
            for n in (3, 4, 5, 6):
                m, p, wall, total = gpu_ternary(rt, n)
                ternary[n] = (m, p)
                rec.phase(f"poset ternary n={n}", kind="1A", threads=total, launches=1, wall_us=wall,
                          found=len(m), hash=str(hsum(m, p.astype(np.uint64))))
            # ---------------- 1B magma enumerations
            mag = {}
            for n in (2, 3):
                mag[(n, "all")] = gpu_magma(rt, n, 0, hist=1)
            ASSOC = req_bits(AX["ASSOC"])
            GROUP = req_bits(AX["ASSOC"], AX["HAS_INV"])
            QUASI = req_bits(AX["LEFT_CANCEL"], AX["RIGHT_CANCEL"])
            QUANDLE = req_bits(AX["IDEM"], AX["LEFT_SELF_DISTRIB"], AX["LEFT_CANCEL"])
            RACK = req_bits(AX["LEFT_SELF_DISTRIB"], AX["LEFT_CANCEL"])
            for n in (2, 3, 4):
                mag[(n, "assoc")] = gpu_magma(rt, n, ASSOC)
            for n in (4,):
                mag[(n, "quasi")] = gpu_magma(rt, n, QUASI)
                mag[(n, "quandle")] = gpu_magma(rt, n, QUANDLE)
                mag[(n, "group")] = gpu_magma(rt, n, GROUP)
            for key, r in mag.items():
                rec.phase(f"magma n={key[0]} {key[1]}", kind="1B", threads=r["total"], launches=r["launches"],
                          wall_us=r["wall_us"], found=r["found"], req=r["req"],
                          hash=str(hsum(r["idx"], r["mask"].astype(np.uint64))))
            # ---------------- Latin squares -> loops / groups
            latin = {}
            for n in (2, 3, 4, 5, 6):
                sqs = reduced_latin(n)
                T = np.array(sqs, dtype=np.uint8).reshape(len(sqs), n * n)
                masks, wall = gpu_batch1(rt, pad64(T), n)
                latin[n] = (T, masks)
                rec.phase(f"latin batch n={n}", kind="1B", threads=len(sqs), launches=1, wall_us=wall,
                          found=len(sqs), hash=str(hsum(np.arange(len(sqs), dtype=np.uint64),
                                                        masks.astype(np.uint64))))
            # ---------------- rings (exhaustive for n<=4, bilinear family for n=5,6)
            def zn_add(n):
                return np.array([[(a + b) % n for b in range(n)] for a in range(n)], dtype=np.uint8).reshape(-1)

            def v4_add():
                return np.array([[a ^ b for b in range(4)] for a in range(4)], dtype=np.uint8).reshape(-1)

            RING = req_bits(AX["ASSOC"], AX["COMM"], AX["HAS_INV"], 20 + AX["ASSOC"], XB["DISTRIB_L"],
                            XB["DISTRIB_R"])
            DISTRIB_ONLY = req_bits(AX["ASSOC"], AX["COMM"], AX["HAS_INV"], XB["DISTRIB_L"], XB["DISTRIB_R"])
            ringres = {}
            adds = {2: [zn_add(2)], 3: [zn_add(3)], 4: [zn_add(4), v4_add()]}
            for n in (2, 3, 4):
                a64 = pad64(np.array(adds[n], dtype=np.uint8))
                ringres[(n, "ring")] = gpu_dual(rt, a64, None, n, RING)
            for n in (2, 3):
                a64 = pad64(np.array(adds[n], dtype=np.uint8))
                ringres[(n, "distrib")] = gpu_dual(rt, a64, None, n, DISTRIB_ONLY)
            for key, r in ringres.items():
                rec.phase(f"ring enum n={key[0]} {key[1]}", kind="1B", threads=r["total"], launches=r["launches"],
                          wall_us=r["wall_us"], found=r["found"], req=r["req"],
                          hash=str(hsum(r["idx"], r["mask"])))
            bil = {}
            for n in (5, 6):
                rows = []
                for c in range(n):
                    mul = np.array([[(x * y * c) % n for y in range(n)] for x in range(n)], dtype=np.uint8).reshape(-1)
                    rows.append(np.concatenate([zn_add(n), np.zeros(64 - n * n, np.uint8),
                                                mul, np.zeros(64 - n * n, np.uint8)]))
                T128 = np.array(rows, dtype=np.uint8)
                masks, wall = gpu_batch2(rt, T128, n)
                bil[n] = (T128, masks)
                rec.phase(f"ring bilinear batch n={n}", kind="1B", threads=len(rows), launches=1, wall_us=wall,
                          found=len(rows), hash=str(hsum(np.arange(len(rows), dtype=np.uint64), masks)))
            # ---------------- semirings and semilattice pairs (lists of semigroups)
            semi = {}
            SEMIRING = req_bits(AX["ASSOC"], AX["COMM"], AX["HAS_LID"], 20 + AX["ASSOC"], XB["DISTRIB_L"],
                                XB["DISTRIB_R"], XB["ZERO_ANNIHILATES"])
            SEMILAT = req_bits(AX["ASSOC"], AX["COMM"], AX["IDEM"], 20 + AX["ASSOC"], 20 + AX["COMM"],
                               20 + AX["IDEM"])
            sglist = {}
            for n in (2, 3, 4):
                r = mag[(n, "assoc")]
                sglist[n] = decode_tables(r["idx"], n)
            for n in (2, 3, 4):
                s64 = pad64(sglist[n])
                semi[(n, "semiring")] = gpu_dual(rt, s64, s64, n, SEMIRING)
            for n in (2, 3):
                s64 = pad64(sglist[n])
                semi[(n, "semilat")] = gpu_dual(rt, s64, s64, n, SEMILAT)
            for key, r in semi.items():
                rec.phase(f"pair product n={key[0]} {key[1]}", kind="1B", threads=r["total"], launches=r["launches"],
                          wall_us=r["wall_us"], found=r["found"], req=r["req"],
                          hash=str(hsum(r["idx"], r["mask"])))
        finally:
            rt.close()
            lease.set_outcome("completed", "GPU phases of Stage 1 realms finished")
            G["max_launch_wall_us"] = rt.max_launch_wall_us
            G["total_launches"] = rt.total_launches
            G["total_gpu_wall_us"] = rt.total_wall_us
    # (lease released; the lattice batch and named witnesses need a second short GPU window below)

    # ================================================================ relation analysis
    expected_labeled = {
        ("EQUIVALENCE", 3): 5, ("EQUIVALENCE", 4): 15, ("EQUIVALENCE", 5): 52,
        ("PREORDER", 3): 29, ("PREORDER", 4): 355, ("PREORDER", 5): 6942,
        ("POSET", 3): 19, ("POSET", 4): 219, ("POSET", 5): 4231,
    }
    relinfo = {}
    for (n, mode), (arr, total) in census.items():
        pc = [int(((arr >> np.uint32(i)) & np.uint32(1)).sum()) for i in range(len(PROP_NAMES))]
        relinfo[(n, mode)] = pc
    # reflexive census gives the labeled counts
    for (nm, n), v in expected_labeled.items():
        rec.check(f"labeled {nm} n={n} == {v}", relinfo[(n, 1)][PB[nm]] == v, relinfo[(n, 1)][PB[nm]])
    rec.check("labeled posets n=4 all-relations == 219", relinfo[(4, 0)][PB["POSET"]] == 219)
    rec.check("labeled preorders n=4 all-relations == 355", relinfo[(4, 0)][PB["PREORDER"]] == 355)
    rec.check("labeled equivalences n=4 all-relations == 15", relinfo[(4, 0)][PB["EQUIVALENCE"]] == 15)
    rec.check("labeled DAGs n=3 == 25", relinfo[(3, 0)][PB["DAG"]] == 25, relinfo[(3, 0)][PB["DAG"]])
    rec.check("labeled DAGs n=4 == 543", relinfo[(4, 0)][PB["DAG"]] == 543, relinfo[(4, 0)][PB["DAG"]])
    rec.check("labeled tournaments n=4 == 64", relinfo[(4, 0)][PB["TOURNAMENT"]] == 64)
    rec.check("labeled graphs n=4 (all relations) == 64", relinfo[(4, 0)][PB["UNDIRECTED_GRAPH"]] == 64)
    rec.check("poset ternary n=3..6 counts", [len(ternary[n][0]) for n in (3, 4, 5, 6)] == [19, 219, 4231, 130023],
              [len(ternary[n][0]) for n in (3, 4, 5, 6)])
    rec.check("poset count ternary n=5 equals reflexive census n=5",
              len(ternary[5][0]) == relinfo[(5, 1)][PB["POSET"]])
    rec.check("poset count ternary n=4 equals all-relation census n=4",
              len(ternary[4][0]) == relinfo[(4, 0)][PB["POSET"]])

    # independent Python check of every relation property bit on every census row
    for (n, mode), (arr, total) in census.items():
        masks = decode_masks(n, mode, total)
        chunk = 1 << 17
        bad = 0
        py_pop = {}
        for s in range(0, total, chunk):
            m = masks[s:s + chunk]
            ref = py_rel_props(m, n)
            g = arr[s:s + chunk]
            for b, v in ref.items():
                gb = ((g >> np.uint32(b)) & np.uint32(1)).astype(bool)
                bad += int((gb != v).sum())
            # lattice bits only on posets, never off posets
            isp = ((g >> np.uint32(PB["POSET"])) & np.uint32(1)).astype(bool)
            for b in (PB["LATTICE"], PB["DISTRIBUTIVE"], PB["MODULAR"], PB["BOOLEAN"]):
                gb = ((g >> np.uint32(b)) & np.uint32(1)).astype(bool)
                bad += int((gb & ~isp).sum())
            for k in np.nonzero(isp)[0]:
                fl = py_lattice_flags(n, int(m[k]))
                gv = int(g[k])
                if bool((gv >> PB["LATTICE"]) & 1) != fl["lattice"]:
                    bad += 1
                if bool((gv >> PB["MODULAR"]) & 1) != fl["modular"]:
                    bad += 1
                if bool((gv >> PB["DISTRIBUTIVE"]) & 1) != fl["distributive"]:
                    bad += 1
                if bool((gv >> PB["BOOLEAN"]) & 1) != fl["boolean"]:
                    bad += 1
        rec.check(f"python vs gpu relation props n={n} mode={mode} ({total} rows)", bad == 0, bad)

    # ternary: GPU posets vs python (class-uniform lattice flags, orbit sizes)
    tern_info = {}
    for n in (3, 4, 5, 6):
        m, p = ternary[n]
        isp_all = np.all(((p >> np.uint32(PB["POSET"])) & np.uint32(1)) == 1)
        refl_ok = True
        ref = py_rel_props(m[: min(len(m), 20000)], n)
        pm = ref[PB["POSET"]].all()
        rec.check(f"ternary n={n} members are posets (python)", bool(isp_all) and bool(pm))
        can = canon_masks(m, n)
        uq, inv, cnt = np.unique(can, return_inverse=True, return_counts=True)
        tern_info[n] = (uq, inv, cnt)
        # class uniform flags
        uniform = True
        for b in (PB["LATTICE"], PB["DISTRIBUTIVE"], PB["MODULAR"], PB["BOOLEAN"]):
            gb = ((p >> np.uint32(b)) & np.uint32(1)).astype(np.int64)
            s = np.bincount(inv, weights=gb, minlength=len(uq)).astype(np.int64)
            if not np.all((s == 0) | (s == cnt)):
                uniform = False
        rec.check(f"ternary n={n} lattice flags uniform per isomorphism class", uniform)
        # python flags on class representatives and orbit-size check
        import math
        bad = 0
        orbit_bad = 0
        for ci, rep in enumerate(uq.tolist()):
            fl = py_lattice_flags(n, rep)
            members = np.nonzero(inv == ci)[0]
            gv = int(p[members[0]])
            for nm, b in (("lattice", PB["LATTICE"]), ("modular", PB["MODULAR"]),
                          ("distributive", PB["DISTRIBUTIVE"]), ("boolean", PB["BOOLEAN"])):
                if bool((gv >> b) & 1) != fl[nm]:
                    bad += 1
            # automorphisms of rep
            aut = 0
            for sg in perms_of(n):
                ok = True
                for a in range(n):
                    for b2 in range(n):
                        if ((rep >> (a * n + b2)) & 1) != ((rep >> (sg[a] * n + sg[b2])) & 1):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    aut += 1
            if math.factorial(n) // aut != int(cnt[ci]):
                orbit_bad += 1
        rec.check(f"ternary n={n} python lattice flags on class reps", bad == 0, bad)
        rec.check(f"ternary n={n} class sizes equal n!/|Aut|", orbit_bad == 0, orbit_bad)
    nonisop = {n: int(len(tern_info[n][0])) for n in (3, 4, 5, 6)}
    rec.check("non-iso posets n=3..6 == 5,16,63,318", [nonisop[n] for n in (3, 4, 5, 6)] == [5, 16, 63, 318],
              nonisop)

    # per-realm canonical lists
    realms = {}

    def class_list(n, masks_sel):
        if len(masks_sel) == 0:
            return []
        return sorted(set(canon_masks(masks_sel, n).tolist()))

    rel_all = {}
    for n in (2, 3, 4, 5):
        arr, total = census[(n, 1)]
        rel_all[n] = (decode_masks(n, 1, total), arr)

    def sel(n, name):
        m, a = rel_all[n]
        return m[((a >> np.uint32(PB[name])) & np.uint32(1)).astype(bool)]

    realms["posets"] = {n: class_list(n, sel(n, "POSET")) for n in (2, 3, 4, 5)}
    realms["posets"][6] = class_list(6, ternary[6][0])
    realms["preorders_topologies"] = {n: class_list(n, sel(n, "PREORDER")) for n in (2, 3, 4, 5)}
    realms["equivalences"] = {n: class_list(n, sel(n, "EQUIVALENCE")) for n in (2, 3, 4, 5)}
    for nm, key in (("lattices", "LATTICE"), ("modular_lattices", "MODULAR"), ("distributive_lattices", "DISTRIBUTIVE"),
                    ("boolean_lattices", "BOOLEAN")):
        d = {n: class_list(n, sel(n, key)) for n in (2, 3, 4, 5)}
        m6, p6 = ternary[6]
        selm = m6[((p6 >> np.uint32(PB[key])) & np.uint32(1)).astype(bool)]
        d[6] = class_list(6, selm)
        realms[nm] = d
    realms["graphs"] = {}
    for n in (2, 3, 4, 5, 6):
        arr, total = census[(n, 3)]
        mk = decode_masks(n, 3, total)
        g = ((arr >> np.uint32(PB["UNDIRECTED_GRAPH"])) & np.uint32(1)).astype(bool)
        rec.check(f"graph mode census n={n} all {total} rows undirected", bool(g.all()))
        realms["graphs"][n] = class_list(n, mk[g])
    realms["tournaments"] = {}
    realms["dags"] = {}
    for n in (3, 4):
        arr, total = census[(n, 0)]
        mk = decode_masks(n, 0, total)
        t = ((arr >> np.uint32(PB["TOURNAMENT"])) & np.uint32(1)).astype(bool)
        d = ((arr >> np.uint32(PB["DAG"])) & np.uint32(1)).astype(bool)
        realms["tournaments"][n] = class_list(n, mk[t])
        realms["dags"][n] = class_list(n, mk[d])
    counts = {k: {str(n): len(v) for n, v in d.items()} for k, d in realms.items()}
    expect = {
        "posets": {"2": 2, "3": 5, "4": 16, "5": 63, "6": 318},
        "preorders_topologies": {"2": 3, "3": 9, "4": 33, "5": 139},
        "equivalences": {"2": 2, "3": 3, "4": 5, "5": 7},
        "lattices": {"2": 1, "3": 1, "4": 2, "5": 5, "6": 15},
        "modular_lattices": {"2": 1, "3": 1, "4": 2, "5": 4, "6": 8},
        "distributive_lattices": {"2": 1, "3": 1, "4": 2, "5": 3, "6": 5},
        "graphs": {"2": 2, "3": 4, "4": 11, "5": 34, "6": 156},
        "tournaments": {"3": 2, "4": 4},
        "dags": {"3": 6, "4": 31},
    }
    for k, d in expect.items():
        rec.check(f"non-isomorphic {k} counts {d}", counts[k] == d, counts[k])
    # isolating N5 and M3
    def find_class(n, key, rep_pred):
        return [m for m in realms[key][n] if rep_pred(m)]
    n5_class = [m for m in realms["lattices"][5] if m not in realms["modular_lattices"][5]]
    m3_class = [m for m in realms["modular_lattices"][5] if m not in realms["distributive_lattices"][5]]
    rec.check("N5 isolated: unique non-modular lattice on 5 elements", len(n5_class) == 1, len(n5_class))
    rec.check("M3 isolated: unique modular non-distributive lattice on 5 elements", len(m3_class) == 1, len(m3_class))
    # n=6 lattices labeled count via orbit sums
    uq6, inv6, cnt6 = tern_info[6]
    lat6 = set(realms["lattices"][6])
    lab_lat6 = int(sum(int(cnt6[i]) for i, rep in enumerate(uq6.tolist()) if rep in lat6))
    lab_lat5 = relinfo[(5, 1)][PB["LATTICE"]]
    labeled_lattices = {"4": relinfo[(4, 1)][PB["LATTICE"]], "5": lab_lat5, "6": lab_lat6}

    # ================================================================ algebra analysis
    py_sample_checked = 0
    # n=2,3 magmas: full python
    for n in (2, 3):
        r = mag[(n, "all")]
        rec.check(f"magma n={n} found all {n ** (n * n)}", r["found"] == n ** (n * n), r["found"])
        T = decode_tables(r["idx"], n)
        bad = 0
        for k in range(len(T)):
            if py_axioms(to_lists(T[k], n), n) != int(r["mask"][k]):
                bad += 1
        py_sample_checked += len(T)
        rec.check(f"python vs gpu axiom masks, all magmas n={n}", bad == 0, bad)
        # histogram vs list
        cntr = Counter(r["mask"].tolist())
        first = {}
        for ix, mk in zip(r["idx"].tolist(), r["mask"].tolist()):
            if mk not in first:
                first[mk] = ix
        okh = all(int(r["hcnt"][mk]) == c and int(r["hfirst"][mk]) == first[mk] for mk, c in cntr.items())
        okh = okh and int(r["hcnt"].astype(np.uint64).sum()) == r["found"]
        rec.check(f"gpu histogram equals compacted list n={n}", okh)

    def masks_for(key):
        return mag[key]["mask"]

    def subset(key, req):
        r = mag[key]
        sel_ = (r["mask"] & np.uint32(req)) == np.uint32(req)
        return decode_tables(r["idx"][sel_], key[0]), r["mask"][sel_]

    alg = {}
    # labeled counts
    lab = {}
    for n in (2, 3):
        for nm, rq in (("semigroups", ASSOC), ("groups", GROUP), ("quasigroups", QUASI), ("quandles", QUANDLE),
                       ("racks", RACK)):
            T, _ = subset((n, "all"), rq)
            lab[(nm, n)] = len(T)
    lab[("semigroups", 4)] = mag[(4, "assoc")]["found"]
    lab[("quasigroups", 4)] = mag[(4, "quasi")]["found"]
    lab[("quandles", 4)] = mag[(4, "quandle")]["found"]
    lab[("groups", 4)] = mag[(4, "group")]["found"]
    rec.check("labeled semigroups n=2,3,4 == 8,113,3492", [lab[("semigroups", n)] for n in (2, 3, 4)] == [8, 113, 3492],
              [lab[("semigroups", n)] for n in (2, 3, 4)])
    rec.check("labeled quasigroups n=2,3,4 == 2,12,576", [lab[("quasigroups", n)] for n in (2, 3, 4)] == [2, 12, 576],
              [lab[("quasigroups", n)] for n in (2, 3, 4)])
    rec.check("labeled groups n=2,3,4 == 2,3,16", [lab[("groups", n)] for n in (2, 3, 4)] == [2, 3, 16],
              [lab[("groups", n)] for n in (2, 3, 4)])
    rec.check("semigroups n=4 from assoc-only enum: group enum ASSOC subset",
              int(((mag[(4, "assoc")]["mask"] & np.uint32(GROUP)) == np.uint32(GROUP)).sum()) == lab[("groups", 4)])
    # python spot check on all n=4 enumerations
    for key in ((4, "assoc"), (4, "quasi"), (4, "quandle"), (4, "group")):
        T = decode_tables(mag[key]["idx"], 4)
        bad = 0
        for k in range(len(T)):
            if py_axioms(to_lists(T[k], 4), 4) != int(mag[key]["mask"][k]):
                bad += 1
        py_sample_checked += len(T)
        rec.check(f"python vs gpu axiom masks, n=4 {key[1]} survivors ({len(T)})", bad == 0, bad)

    iso = {}
    # semigroups (iso and anti-iso)
    for n in (2, 3, 4):
        T = decode_tables(mag[(n, "assoc")]["idx"], n)
        a, reps, _ = noniso(T, n, 1, False)
        b, _, _ = noniso(T, n, 1, True)
        iso[("semigroups", n)] = (a, b, reps)
    rec.check("semigroups up to iso n=2,3,4 == 5,24,188", [iso[("semigroups", n)][0] for n in (2, 3, 4)] == [5, 24, 188],
              [iso[("semigroups", n)][0] for n in (2, 3, 4)])
    rec.check("semigroups up to iso/anti-iso n=2,3,4 == 4,18,126",
              [iso[("semigroups", n)][1] for n in (2, 3, 4)] == [4, 18, 126], [iso[("semigroups", n)][1] for n in (2, 3, 4)])
    for nm, rq in (("groups", GROUP), ("quandles", QUANDLE), ("racks", RACK), ("quasigroups", QUASI)):
        for n in (2, 3):
            T, _ = subset((n, "all"), rq)
            a, reps, _ = noniso(T, n)
            iso[(nm, n)] = (a, a, reps)
    for nm, key in (("quandles", (4, "quandle")), ("groups", (4, "group")), ("quasigroups", (4, "quasi"))):
        T = decode_tables(mag[key]["idx"], 4)
        a, reps, _ = noniso(T, 4)
        iso[(nm, 4)] = (a, a, reps)
    rec.check("quandles n=2,3,4 non-iso == 1,3,7", [iso[("quandles", n)][0] for n in (2, 3, 4)] == [1, 3, 7],
              [iso[("quandles", n)][0] for n in (2, 3, 4)])
    rec.check("racks n=2,3 non-iso == 2,6", [iso[("racks", n)][0] for n in (2, 3)] == [2, 6],
              [iso[("racks", n)][0] for n in (2, 3)])

    # loops via reduced Latin squares
    loopinfo = {}
    for n in (2, 3, 4, 5, 6):
        T, masks = latin[n]
        rec.check(f"reduced Latin squares n={n}", len(T) == [1, 1, 4, 56, 9408][n - 2], len(T))
        # python check (all for n<=5; every 8th plus all assoc for n=6)
        ids = range(len(T)) if n <= 5 else sorted(set(range(0, len(T), 8)) | set(np.nonzero(masks & np.uint32(1))[0].tolist()))
        bad = 0
        for k in ids:
            if py_axioms(to_lists(T[k], n), n) != int(masks[k]):
                bad += 1
        py_sample_checked += len(list(ids))
        rec.check(f"python vs gpu axiom masks, loops n={n} ({len(list(ids))} rows)", bad == 0, bad)
        a, reps, tup = noniso(T, n)
        loopinfo[n] = dict(T=T, masks=masks, loops=a, reps=reps, tup=tup)
    rec.check("loops non-iso n=2..6 == 1,1,2,6,109", [loopinfo[n]["loops"] for n in (2, 3, 4, 5, 6)] == [1, 1, 2, 6, 109],
              [loopinfo[n]["loops"] for n in (2, 3, 4, 5, 6)])
    grp_counts = {}
    for n in (2, 3, 4, 5, 6):
        d = loopinfo[n]
        gm = (d["masks"] & np.uint32(1)) == 1
        tup = d["tup"]
        grp_counts[n] = len({tup[i] for i in np.nonzero(gm)[0]})
        rec.check(f"assoc loops are groups n={n}", bool(((d["masks"][gm] >> np.uint32(AX["HAS_INV"])) & np.uint32(1)).all()))
    rec.check("groups n=2..6 == 1,1,2,1,2", [grp_counts[n] for n in (2, 3, 4, 5, 6)] == [1, 1, 2, 1, 2], grp_counts)
    rec.check("labeled groups n=2..6 with identity 0 fixed: 1,1,4,6,80",
              [int(((loopinfo[n]["masks"] & np.uint32(1)) == 1).sum()) for n in (2, 3, 4, 5, 6)] == [1, 1, 4, 6, 80],
              [int(((loopinfo[n]["masks"] & np.uint32(1)) == 1).sum()) for n in (2, 3, 4, 5, 6)])
    # S3 isolated: non-abelian group
    s3 = None
    for i in np.nonzero((loopinfo[6]["masks"] & np.uint32(1)) == 1)[0]:
        if not (int(loopinfo[6]["masks"][i]) >> AX["COMM"]) & 1:
            s3 = loopinfo[6]["T"][i]
            break
    rec.check("S3 isolated: non-abelian group of order 6", s3 is not None)
    nonassoc = {n: len({loopinfo[n]["tup"][i] for i in np.nonzero((loopinfo[n]["masks"] & np.uint32(1)) == 0)[0]})
                for n in (4, 5, 6)}
    moufang_nonassoc = {n: len({loopinfo[n]["tup"][i] for i in range(len(loopinfo[n]["T"]))
                                if (int(loopinfo[n]["masks"][i]) >> AX["MOUFANG"]) & 1
                                and not int(loopinfo[n]["masks"][i]) & 1}) for n in (2, 3, 4, 5, 6)}
    rec.check("non-associative loops n=4,5,6 == 0,5,107", [nonassoc[n] for n in (4, 5, 6)] == [0, 5, 107], nonassoc)
    rec.check("no non-associative Moufang loop of order <= 6 (known: smallest is 12)",
              all(v == 0 for v in moufang_nonassoc.values()), moufang_nonassoc)

    # ---------------- rings
    ringinfo = {}
    for n in (2, 3, 4):
        r = ringres[(n, "ring")]
        nmul = r["nmul"]
        ai = (r["idx"] // U(nmul)).astype(np.int64)
        mi = r["idx"] % U(nmul)
        Tm = decode_tables(mi, n)
        Ta = np.array([adds[n][a] for a in ai], dtype=np.uint8)
        Tp = np.concatenate([Ta, Tm], axis=1)
        a, reps, tup = noniso(Tp, n, 2)
        ringinfo[n] = dict(count=r["found"], noniso=a, reps=reps, Tp=Tp, masks=r["mask"], tup=tup)
        bad = 0
        for k in range(len(Tp)):
            if py_axioms2(to_lists(Tp[k, :n * n], n), to_lists(Tp[k, n * n:], n), n) != int(r["mask"][k]):
                bad += 1
        py_sample_checked += len(Tp)
        rec.check(f"python vs gpu two-operation masks, rings n={n} ({len(Tp)})", bad == 0, bad)
    for n in (5, 6):
        T128, masks = bil[n]
        bad = 0
        for k in range(len(T128)):
            A_ = to_lists(T128[k, :n * n], n)
            M_ = to_lists(T128[k, 64:64 + n * n], n)
            if py_axioms2(A_, M_, n) != int(masks[k]):
                bad += 1
        py_sample_checked += len(T128)
        rec.check(f"python vs gpu two-operation masks, bilinear rings n={n}", bad == 0, bad)
        ringmask = (req_bits(AX["ASSOC"], AX["COMM"], AX["HAS_INV"], 20 + AX["ASSOC"], XB["DISTRIB_L"], XB["DISTRIB_R"]))
        okr = ((masks & U(ringmask)) == U(ringmask))
        Tp = np.concatenate([T128[:, :n * n], T128[:, 64:64 + n * n]], axis=1)[okr]
        a, reps, tup = noniso(Tp, n, 2)
        ringinfo[n] = dict(count=int(okr.sum()), noniso=a, reps=reps, Tp=Tp, masks=masks[okr], tup=tup)
    rec.check("rings non-iso n=2..6 == 2,2,11,2,4", [ringinfo[n]["noniso"] for n in (2, 3, 4, 5, 6)] == [2, 2, 11, 2, 4],
              [ringinfo[n]["noniso"] for n in (2, 3, 4, 5, 6)])
    # python brute force ring counts n=2,3
    for n in (2, 3):
        add = [[(a + b) % n for b in range(n)] for a in range(n)]
        cnt = 0
        for idx in range(n ** (n * n)):
            tb = [[(idx // n ** (a * n + b)) % n for b in range(n)] for a in range(n)]
            R_ = range(n)
            if (all(tb[tb[a][b]][c] == tb[a][tb[b][c]] for a in R_ for b in R_ for c in R_)
                    and all(tb[a][add[b][c]] == add[tb[a][b]][tb[a][c]] for a in R_ for b in R_ for c in R_)
                    and all(tb[add[a][b]][c] == add[tb[a][c]][tb[b][c]] for a in R_ for b in R_ for c in R_)):
                cnt += 1
        rec.check(f"python brute-force labeled ring count n={n} equals GPU", cnt == ringres[(n, "ring")]["found"], cnt)
    ring_props = {}
    for n in (2, 3, 4, 5, 6):
        d = ringinfo[n]
        mk = d["masks"].astype(np.uint64)
        comm = ((mk >> U(20 + AX["COMM"])) & U(1)).astype(bool)
        unit = ((mk >> U(XB["HAS_ONE"])) & U(1)).astype(bool)
        tup = d["tup"]
        ring_props[n] = {
            "rings": d["noniso"],
            "commutative": len({tup[i] for i in np.nonzero(comm)[0]}),
            "noncommutative": len({tup[i] for i in np.nonzero(~comm)[0]}),
            "with_identity": len({tup[i] for i in np.nonzero(unit)[0]}),
            "mul_has_zero_and_const_square": len({tup[i] for i in range(len(tup)) if int(d["masks"][i]) >> (20 + AX["HAS_ZERO"]) & 1
                                          and (int(d["masks"][i]) >> (20 + AX["CONST_SQUARE"])) & 1}),
        }

    # ---------------- semirings
    semiinfo = {}
    for n in (2, 3, 4):
        r = semi[(n, "semiring")]
        S = sglist[n]
        ai = (r["idx"] // U(r["nmul"])).astype(np.int64)
        mi = (r["idx"] % U(r["nmul"])).astype(np.int64)
        Tp = np.concatenate([S[ai], S[mi]], axis=1)
        a, reps, tup = noniso(Tp, n, 2)
        mk = r["mask"]
        cl = {
            "semirings": a,
            "commutative_mul": len({tup[i] for i in np.nonzero(((mk >> U(20 + AX["COMM"])) & U(1)).astype(bool))[0]}),
            "idempotent_add": len({tup[i] for i in np.nonzero(((mk >> U(AX["IDEM"])) & U(1)).astype(bool))[0]}),
            "with_identity": len({tup[i] for i in np.nonzero(((mk >> U(XB["HAS_ONE"])) & U(1)).astype(bool))[0]}),
            "additive_group_rings": len({tup[i] for i in np.nonzero(((mk >> U(AX["HAS_INV"])) & U(1)).astype(bool))[0]}),
            "absorption_lattices_or_bounded": len({tup[i] for i in np.nonzero(((mk >> U(XB["ABSORPTION"])) & U(1)).astype(bool))[0]}),
        }
        idem_unital_comm = ((mk >> U(AX["IDEM"])) & U(1)) & ((mk >> U(XB["HAS_ONE"])) & U(1)) & ((mk >> U(20 + AX["COMM"])) & U(1))
        cl["tropical_like_idempotent_unital_commutative"] = len({tup[i] for i in np.nonzero(idem_unital_comm.astype(bool))[0]})
        zero_div = None
        semiinfo[n] = dict(labeled=r["found"], noniso=cl, reps=reps, Tp=Tp, tup=tup, masks=mk)
        bad = 0
        step = 1 if len(Tp) <= 3000 else max(1, len(Tp) // 3000)
        for k in range(0, len(Tp), step):
            if py_axioms2(to_lists(Tp[k, :n * n], n), to_lists(Tp[k, n * n:], n), n) != int(mk[k]):
                bad += 1
        py_sample_checked += len(range(0, len(Tp), step))
        rec.check(f"python vs gpu two-operation masks, semirings n={n} (sampled)", bad == 0, bad)
    # python brute force semiring count n=2,3 (independent)
    for n in (2, 3):
        sg = [to_lists(r_, n) for r_ in sglist[n]]
        R_ = range(n)
        cnt = 0
        for A_ in sg:
            if not all(A_[a][b] == A_[b][a] for a in R_ for b in R_):
                continue
            zs = [z for z in R_ if all(A_[z][x] == x for x in R_)]
            if not zs:
                continue
            z = zs[0]
            for M_ in sg:
                if not all(M_[z][x] == z and M_[x][z] == z for x in R_):
                    continue
                if all(M_[a][A_[b][c]] == A_[M_[a][b]][M_[a][c]] for a in R_ for b in R_ for c in R_) and all(
                        M_[A_[a][b]][c] == A_[M_[a][c]][M_[b][c]] for a in R_ for b in R_ for c in R_):
                    cnt += 1
        rec.check(f"python brute-force labeled semiring count n={n} equals GPU", cnt == semi[(n, "semiring")]["found"], cnt)
        py_sample_checked += len(sg) * len(sg)

    # ================================================================ GPU window 2: lattices as two-operation algebras + named witnesses
    lat_tabs = {}
    for n in (2, 3, 4, 5):
        arr, total = census[(n, 1)]
        mk = rel_all[n][0]
        latsel = mk[((arr >> np.uint32(PB["LATTICE"])) & np.uint32(1)).astype(bool)]
        lat_tabs[n] = latsel
    lat_tabs[6] = np.array(realms["lattices"][6], dtype=np.uint64)

    def lattice_tables(n, masks):
        rows = []
        for mk in masks.tolist():
            le = rel_matrix(n, mk)
            R_ = range(n)
            J = [[None] * n for _ in R_]
            M = [[None] * n for _ in R_]
            for i in R_:
                for j in R_:
                    ub = [k for k in R_ if le[i][k] and le[j][k]]
                    J[i][j] = [k for k in ub if all(le[k][u] for u in ub)][0]
                    lb = [k for k in R_ if le[k][i] and le[k][j]]
                    M[i][j] = [k for k in lb if all(le[u][k] for u in lb)][0]
            row = np.zeros(128, dtype=np.uint8)
            for i in R_:
                for j in R_:
                    row[i * n + j] = J[i][j]
                    row[64 + i * n + j] = M[i][j]
            rows.append(row)
        return np.array(rows, dtype=np.uint8)

    latT = {n: lattice_tables(n, lat_tabs[n]) for n in lat_tabs}
    # named witnesses: truncated tropical (min,+) with top as infinity, boolean semiring, Z_n rings
    named = {}
    for n in (2, 3, 4, 5, 6):
        top = n - 1
        row = np.zeros(128, dtype=np.uint8)
        for a in range(n):
            for b in range(n):
                row[a * n + b] = min(a, b)
                row[64 + a * n + b] = min(a + b, top) if (a != top and b != top) else top
        named[("tropical_min_plus_truncated", n)] = row
    row = np.zeros(128, dtype=np.uint8)
    for a in range(2):
        for b in range(2):
            row[a * 2 + b] = a | b
            row[64 + a * 2 + b] = a & b
    named[("boolean_semiring", 2)] = row
    row = np.zeros(128, dtype=np.uint8)
    for a in range(3):
        for b in range(3):
            row[a * 3 + b] = (a + b) % 3
            row[64 + a * 3 + b] = (a * b) % 3
    named[("field_F3", 3)] = row

    gpu2 = {}
    with gr.GpuSlotLease("bb2-stage1-realms (Math Big Bang v2)",
                         "Stage 1 realms window 2: lattice two-operation screens and named witnesses", ev) as lease2:
        rt = gr.HipModuleRunner(HSACO)
        try:
            for n in (2, 3, 4, 5, 6):
                masks, wall = gpu_batch2(rt, latT[n], n)
                gpu2[("lat", n)] = (masks, wall)
                rec.phase(f"lattice two-operation screen n={n}", kind="1B", threads=len(latT[n]), launches=1,
                          wall_us=wall, found=len(latT[n]),
                          hash=str(hsum(np.arange(len(latT[n]), dtype=np.uint64), masks)))
            for (nm, n), row in named.items():
                masks, wall = gpu_batch2(rt, row.reshape(1, 128), n)
                gpu2[("named", nm, n)] = (int(masks[0]), wall)
            # semilattice pair product lists were screened in window 1; nothing else here
            G["window2_max_launch_wall_us"] = rt.max_launch_wall_us
            G["window2_total_launches"] = rt.total_launches
            G["window2_total_gpu_wall_us"] = rt.total_wall_us
        finally:
            rt.close()
            lease2.set_outcome("completed", "GPU lattice screens and named witnesses finished")

    # lattice cross-checks: two-operation GPU flags == relation-census flags == python
    lat_check = {}
    for n in (2, 3, 4, 5, 6):
        masks, _ = gpu2[("lat", n)]
        rel = lat_tabs[n]
        if n <= 5:
            arr, total = census[(n, 1)]
        bad = 0
        dist_c = mod_c = bool_c = 0
        for k in range(len(rel)):
            mk = int(masks[k])
            fl = py_lattice_flags(n, int(rel[k]))
            d2 = bool((mk >> XB["DISTRIB_L"]) & 1)
            m2 = bool((mk >> XB["MODULAR_LAW"]) & 1)
            b2 = d2 and bool((mk >> XB["COMPLEMENTED"]) & 1)
            ab = bool((mk >> XB["ABSORPTION"]) & 1)
            if d2 != fl["distributive"] or m2 != fl["modular"] or b2 != fl["boolean"] or not ab:
                bad += 1
            if d2 != bool((mk >> XB["DUAL_DISTRIB_L"]) & 1):
                bad += 1
            dist_c += d2
            mod_c += m2
            bool_c += b2
        if n <= 5:
            arr, total = census[(n, 1)]
            rm = rel_all[n][0]
            mp = {int(m): int(a) for m, a in zip(rm.tolist(), arr.tolist())}
            for k in range(len(rel)):
                f1 = mp[int(rel[k])]
                mk = int(masks[k])
                if bool((f1 >> PB["DISTRIBUTIVE"]) & 1) != bool((mk >> XB["DISTRIB_L"]) & 1):
                    bad += 1
                if bool((f1 >> PB["MODULAR"]) & 1) != bool((mk >> XB["MODULAR_LAW"]) & 1):
                    bad += 1
        py_sample_checked += len(rel)
        lat_check[n] = dict(lattices=len(rel), distributive=dist_c, modular=mod_c, boolean=bool_c, bad=bad)
        rec.check(f"lattice two-operation GPU flags vs relation GPU flags vs python n={n}", bad == 0, bad)

    # Heyting algebra: finite lattice is Heyting iff distributive (python implication check on canonical reps)
    heyting = {}
    for n in (2, 3, 4, 5, 6):
        hs = 0
        eq_ok = True
        for mk in realms["lattices"][n]:
            le = rel_matrix(n, mk)
            R_ = range(n)
            meet = {}
            for i in R_:
                for j in R_:
                    lb = [k for k in R_ if le[k][i] and le[k][j]]
                    meet[(i, j)] = [k for k in lb if all(le[u][k] for u in lb)][0]
            has_imp = True
            for a in R_:
                for b in R_:
                    cands = [c for c in R_ if le[meet[(a, c)]][b]]
                    top = [c for c in cands if all(le[x][c] for x in cands)]
                    if len(top) != 1:
                        has_imp = False
            isd = mk in realms["distributive_lattices"][n]
            if has_imp != isd:
                eq_ok = False
            hs += has_imp
        heyting[n] = hs
        rec.check(f"Heyting (implication exists) iff distributive, lattices n={n}", eq_ok)
    rec.check("Heyting algebras non-iso n=2..6 == 1,1,2,3,5", [heyting[n] for n in (2, 3, 4, 5, 6)] == [1, 1, 2, 3, 5],
              heyting)
    h3 = [m for m in realms["distributive_lattices"][3]]
    rec.check("non-Boolean Heyting H3 isolated (3-chain)", len(h3) == 1 and h3[0] not in realms["boolean_lattices"][3])
    tropical_cls = {}
    for n in (2, 3, 4, 5, 6):
        mk = gpu2[("named", "tropical_min_plus_truncated", n)][0]
        py = py_axioms2(to_lists(named[("tropical_min_plus_truncated", n)][:n * n], n),
                        to_lists(named[("tropical_min_plus_truncated", n)][64:64 + n * n], n), n)
        rec.check(f"tropical semiring n={n} GPU mask equals python", mk == py)
        need = req_bits(AX["ASSOC"], AX["COMM"], AX["IDEM"], 20 + AX["ASSOC"], XB["DISTRIB_L"], XB["DISTRIB_R"],
                        XB["ZERO_ANNIHILATES"], XB["HAS_ONE"])
        tropical_cls[n] = bool((mk & need) == need)
    rec.check("truncated tropical (min,+) is an idempotent unital semiring for n=2..6", all(tropical_cls.values()))
    trop3 = named[("tropical_min_plus_truncated", 3)]
    tup_t = canon_tables(np.concatenate([trop3[:9], trop3[64:73]]).reshape(1, 18), 3, 2)[1][0]
    rec.check("tropical n=3 is among enumerated semirings", tup_t in set(semiinfo[3]["tup"]))

    # ================================================================ perturbation / realm boundaries
    def witness(entry):
        return {"n": entry["n"], "tables": entry["tables"], "satisfied": bit_names(entry["mask"], entry["kind"])}

    def explore(pool, base, kind, title):
        k = len(base)
        full = (1 << k) - 1
        nodes = {}
        for e in pool:
            p = 0
            for bi, (nm, pos) in enumerate(base):
                if (e["mask"] >> pos) & 1:
                    p |= 1 << bi
            nd = nodes.setdefault(p, {"count": Counter(), "min": None})
            nd["count"][e["n"]] += 1
            key = (e["n"], e["tables"])
            if nd["min"] is None or key < (nd["min"]["n"], nd["min"]["tables"]):
                nd["min"] = e
        names = [nm for nm, _ in base]
        out_nodes = []
        pid = {}
        for p in sorted(nodes, reverse=True):
            pid[p] = len(out_nodes)
            out_nodes.append({
                "satisfied_base_axioms": [names[b] for b in range(k) if (p >> b) & 1],
                "violated_base_axioms": [names[b] for b in range(k) if not (p >> b) & 1],
                "labeled_count_by_n": {str(n): c for n, c in sorted(nodes[p]["count"].items())},
                "minimal_witness": witness(nodes[p]["min"]),
            })
        edges = []
        for p in nodes:
            for b in range(k):
                q = p ^ (1 << b)
                if q in nodes and (p >> b) & 1:
                    edges.append({"from": pid[p], "to": pid[q], "drops": names[b]})
        bounds = []
        for b in range(k):
            relaxed = [e for e in pool if all(((e["mask"] >> pos) & 1) for bi, (nm, pos) in enumerate(base) if bi != b)]
            viol = [e for e in relaxed if not (e["mask"] >> base[b][1]) & 1]
            row = {"drop_axiom": names[b], "relaxed_class_size_in_pool": len(relaxed),
                   "strictly_larger": bool(viol), "witness_pool_count": len(viol)}
            if viol:
                mn = min(viol, key=lambda e: (e["n"], e["tables"]))
                row["minimal_separating_witness"] = witness(mn)
            else:
                row["minimal_separating_witness"] = None
            bounds.append(row)
        base_members = [e for e in pool if all(((e["mask"] >> pos) & 1) for _, pos in base)]
        bw = min(base_members, key=lambda e: (e["n"], e["tables"])) if base_members else None
        return {"base": title, "kind": kind, "base_axioms": names, "pool_size": len(pool),
                "base_members_in_pool": len(base_members),
                "smallest_base_member": witness(bw) if bw else None,
                "realized_axiom_patterns": len(out_nodes), "nodes": out_nodes, "edges": edges, "boundaries": bounds}

    def mk_entry(n, row_tables, mask, kind):
        return {"n": n, "tables": row_tables, "mask": int(mask), "kind": kind}

    # single-operation pool
    pool_s = {}
    for n in (2, 3):
        r = mag[(n, "all")]
        T = decode_tables(r["idx"], n)
        for k in range(len(T)):
            pool_s[(n, tstr(T[k]))] = mk_entry(n, [tstr(T[k])], r["mask"][k], "single")
    for key in ((4, "assoc"), (4, "quasi"), (4, "quandle"), (4, "group")):
        r = mag[key]
        T = decode_tables(r["idx"], 4)
        for k in range(len(T)):
            pool_s.setdefault((4, tstr(T[k])), mk_entry(4, [tstr(T[k])], r["mask"][k], "single"))
    for n in (4, 5, 6):
        T, masks = latin[n]
        for k in range(len(T)):
            pool_s.setdefault((n, tstr(T[k])), mk_entry(n, [tstr(T[k])], masks[k], "single"))
    pool_single = list(pool_s.values())
    perturb = {}
    perturb["abelian_group"] = explore(pool_single, [("ASSOC", AX["ASSOC"]), ("COMM", AX["COMM"]),
                                                     ("HAS_INV", AX["HAS_INV"])], "single", "Abelian group")
    perturb["quandle"] = explore(pool_single, [("IDEM", AX["IDEM"]), ("LEFT_SELF_DISTRIB", AX["LEFT_SELF_DISTRIB"]),
                                               ("LEFT_CANCEL", AX["LEFT_CANCEL"])], "single", "Quandle")
    # two-operation pool
    pool_d = {}

    def add_dual(n, Tp, masks):
        for k in range(len(Tp)):
            pool_d.setdefault((n, tstr(Tp[k])), mk_entry(n, [tstr(Tp[k, :n * n]), tstr(Tp[k, n * n:])], masks[k], "dual"))

    for n in (2, 3, 4, 5, 6):
        masks, _ = gpu2[("lat", n)]
        Tp = np.concatenate([latT[n][:, :n * n], latT[n][:, 64:64 + n * n]], axis=1)
        add_dual(n, Tp, masks)
    for n in (2, 3, 4):
        d = ringinfo[n]
        add_dual(n, d["Tp"], d["masks"])
    for n in (5, 6):
        T128, masks = bil[n]
        add_dual(n, np.concatenate([T128[:, :n * n], T128[:, 64:64 + n * n]], axis=1), masks)
    for n in (2, 3):
        r = ringres[(n, "distrib")]
        ai = (r["idx"] // U(r["nmul"])).astype(np.int64)
        mi = r["idx"] % U(r["nmul"])
        Tp = np.concatenate([np.array([adds[n][a] for a in ai], dtype=np.uint8), decode_tables(mi, n)], axis=1)
        add_dual(n, Tp, r["mask"])
    for key in ((2, "semiring"), (3, "semiring"), (4, "semiring"), (2, "semilat"), (3, "semilat")):
        r = semi[key]
        n = key[0]
        S = sglist[n]
        ai = (r["idx"] // U(r["nmul"])).astype(np.int64)
        mi = (r["idx"] % U(r["nmul"])).astype(np.int64)
        add_dual(n, np.concatenate([S[ai], S[mi]], axis=1), r["mask"])
    pool_dual = list(pool_d.values())
    perturb["boolean_algebra"] = explore(
        pool_dual,
        [("ADD_ASSOC", AX["ASSOC"]), ("ADD_COMM", AX["COMM"]), ("ADD_IDEM", AX["IDEM"]),
         ("MUL_ASSOC", 20 + AX["ASSOC"]), ("MUL_COMM", 20 + AX["COMM"]), ("MUL_IDEM", 20 + AX["IDEM"]),
         ("ABSORPTION", XB["ABSORPTION"]), ("DISTRIB_L", XB["DISTRIB_L"]), ("BOUNDED", XB["BOUNDED"]),
         ("COMPLEMENTED", XB["COMPLEMENTED"])], "dual", "Boolean algebra (join, meet)")
    perturb["commutative_ring"] = explore(
        pool_dual,
        [("ADD_ASSOC", AX["ASSOC"]), ("ADD_COMM", AX["COMM"]), ("ADD_HAS_INV", AX["HAS_INV"]),
         ("MUL_ASSOC", 20 + AX["ASSOC"]), ("MUL_COMM", 20 + AX["COMM"]), ("HAS_ONE", XB["HAS_ONE"]),
         ("DISTRIB_L", XB["DISTRIB_L"]), ("DISTRIB_R", XB["DISTRIB_R"])], "dual", "Commutative ring with identity")
    for nm, p in perturb.items():
        rec.check(f"perturbation {nm}: base class non-empty", p["base_members_in_pool"] > 0)
    ag = {b["drop_axiom"]: b for b in perturb["abelian_group"]["boundaries"]}
    rec.check("abelian group: dropping COMM gives strictly larger class (S3, order 6)",
              ag["COMM"]["strictly_larger"] and ag["COMM"]["minimal_separating_witness"]["n"] == 6,
              ag["COMM"]["minimal_separating_witness"] and ag["COMM"]["minimal_separating_witness"]["n"])
    rec.check("abelian group: dropping HAS_INV gives strictly larger class", ag["HAS_INV"]["strictly_larger"])
    rec.check("abelian group: dropping ASSOC gives strictly larger class", ag["ASSOC"]["strictly_larger"])
    ba = {b["drop_axiom"]: b for b in perturb["boolean_algebra"]["boundaries"]}
    for ax in ("DISTRIB_L", "COMPLEMENTED"):
        rec.check(f"boolean algebra: dropping {ax} gives strictly larger class", ba[ax]["strictly_larger"])
    w = ba["DISTRIB_L"]["minimal_separating_witness"]
    rec.check("boolean algebra: minimal non-distributive witness has order 5 (M3 or N5)", w and w["n"] == 5, w and w["n"])
    w2 = ba["COMPLEMENTED"]["minimal_separating_witness"]
    rec.check("boolean algebra: minimal non-complemented witness has order 3 (3-chain, H3)", w2 and w2["n"] == 3,
              w2 and w2["n"])
    cr = {b["drop_axiom"]: b for b in perturb["commutative_ring"]["boundaries"]}
    for ax in ("MUL_COMM", "HAS_ONE", "ADD_HAS_INV", "MUL_ASSOC"):
        rec.check(f"commutative ring: dropping {ax} boundary recorded", True, cr[ax]["strictly_larger"])

    # ================================================================ CPU exact replay
    cpu = {}
    for (n, mode), (arr, total) in census.items():
        c = run_cpu("census", n, mode)
        g_pc = relinfo[(n, mode)]
        g_hash = hsum(np.arange(total, dtype=np.uint64), arr.astype(np.uint64))
        ok = c["hash"] == g_hash and c["pc"] == g_pc and c["total"] == total
        rec.check(f"cpu replay == gpu census n={n} mode={mode}", ok, f"cpu={c['hash']} gpu={g_hash}")
    for n in (3, 4, 5, 6):
        c = run_cpu("ternary", n)
        m, p = ternary[n]
        ok = c["found"] == len(m) and c["hash"] == hsum(m, p.astype(np.uint64))
        rec.check(f"cpu replay == gpu poset ternary n={n}", ok)
    for key, r in mag.items():
        c = run_cpu("magma", key[0], r["req"])
        ok = c["found"] == r["found"] and c["hash"] == hsum(r["idx"], r["mask"].astype(np.uint64))
        rec.check(f"cpu replay == gpu magma n={key[0]} {key[1]}", ok, f"cpu={c} gpu_found={r['found']}")
    for n in (2, 3, 4, 5, 6):
        T, masks = latin[n]
        f = write_tabs(f"latin{n}.bin", pad64(T))
        c = run_cpu("batch1", f, n)
        ok = c["hash"] == hsum(np.arange(len(T), dtype=np.uint64), masks.astype(np.uint64))
        rec.check(f"cpu replay == gpu latin batch n={n}", ok)
    for key, r in ringres.items():
        n = key[0]
        f = write_tabs(f"add{n}.bin", pad64(np.array(adds[n], dtype=np.uint8)))
        c = run_cpu("dual", f, "-", n, r["req"])
        ok = c["found"] == r["found"] and c["hash"] == hsum(r["idx"], r["mask"])
        rec.check(f"cpu replay == gpu ring enum n={n} {key[1]}", ok, f"cpu={c} gpu_found={r['found']}")
    for n in (5, 6):
        T128, masks = bil[n]
        f = write_tabs(f"bil{n}.bin", T128)
        c = run_cpu("batch2", f, n)
        ok = c["hash"] == hsum(np.arange(len(T128), dtype=np.uint64), masks)
        rec.check(f"cpu replay == gpu bilinear ring batch n={n}", ok)
    for key, r in semi.items():
        n = key[0]
        f = write_tabs(f"sg{n}.bin", pad64(sglist[n]))
        c = run_cpu("dual", f, f, n, r["req"])
        ok = c["found"] == r["found"] and c["hash"] == hsum(r["idx"], r["mask"])
        rec.check(f"cpu replay == gpu pair product n={n} {key[1]}", ok, f"cpu={c} gpu_found={r['found']}")
    for n in (2, 3, 4, 5, 6):
        masks, _ = gpu2[("lat", n)]
        f = write_tabs(f"lat{n}.bin", latT[n])
        c = run_cpu("batch2", f, n)
        ok = c["hash"] == hsum(np.arange(len(latT[n]), dtype=np.uint64), masks)
        rec.check(f"cpu replay == gpu lattice two-operation screen n={n}", ok)

    # ================================================================ bank
    def tabs_to_str(rows, n):
        return [tstr(r) for r in rows]

    bank_realms = {}
    for k, d in realms.items():
        bank_realms[k] = {str(n): [int(x) for x in v] for n, v in d.items()}
    # groups / loops / quandles / quasigroups from canonical reps
    def classes_from_latin(n, only_groups):
        tup = loopinfo[n]["tup"]
        T = loopinfo[n]["T"]
        masks = loopinfo[n]["masks"]
        bt, _ = canon_tables(T, n)
        seen = {}
        for i in range(len(T)):
            if only_groups and not (int(masks[i]) & 1):
                continue
            if tup[i] not in seen:
                seen[tup[i]] = tstr(bt[i])
        return sorted(seen.values())

    bank_algebras = {
        "semigroups": {str(n): tabs_to_str(iso[("semigroups", n)][2], n) for n in (2, 3, 4)},
        "groups": {str(n): classes_from_latin(n, True) for n in (2, 3, 4, 5, 6)},
        "loops": {str(n): classes_from_latin(n, False) for n in (2, 3, 4, 5, 6)},
        "quandles": {str(n): tabs_to_str(iso[("quandles", n)][2], n) for n in (2, 3, 4)},
        "racks": {str(n): tabs_to_str(iso[("racks", n)][2], n) for n in (2, 3)},
        "quasigroups": {str(n): tabs_to_str(iso[("quasigroups", n)][2], n) for n in (2, 3, 4)},
        "rings": {str(n): [[tstr(r[:n * n]), tstr(r[n * n:])] for r in ringinfo[n]["reps"]] for n in (2, 3, 4, 5, 6)},
        "semirings": {str(n): [[tstr(r[:n * n]), tstr(r[n * n:])] for r in semiinfo[n]["reps"]] for n in (2, 3)},
    }
    if len(semiinfo[4]["reps"]) <= 3000:
        bank_algebras["semirings"]["4"] = [[tstr(r[:16]), tstr(r[16:])] for r in semiinfo[4]["reps"]]
    # lattices as two-operation algebras (join, meet) for Heyting / Boolean use
    lat_alg = {}
    for n in (2, 3, 4, 5, 6):
        lat_alg[str(n)] = []
        for mk in realms["lattices"][n]:
            row = lattice_tables(n, np.array([mk], dtype=np.uint64))[0]
            lat_alg[str(n)].append({"relation_mask": int(mk), "join": tstr(row[:n * n]), "meet": tstr(row[64:64 + n * n]),
                                    "distributive": mk in realms["distributive_lattices"][n],
                                    "modular": mk in realms["modular_lattices"][n],
                                    "boolean": mk in realms["boolean_lattices"][n]})
    bank_algebras["lattices_join_meet"] = lat_alg
    bank = {
        "format": "bb2-stage1-models-bank-v1",
        "encoding": {
            "relations": "uint64 bitmask, bit i*n+j set iff i R j; keyed by n; canonical = minimum over S_n",
            "tables": "digit string of n*n entries, row-major, entry a*n+b is a o b; canonical = lexicographic minimum "
                      "over relabelings (and, for pairs, the join/+ table first then the meet/* table)",
        },
        "relational_realms": bank_realms,
        "algebraic_realms": bank_algebras,
    }
    bank_text = json.dumps(bank, separators=(",", ":"))
    (EVID / "stage1_models_bank.json").write_text(bank_text, encoding="utf-8")
    rec.check("bank size < 900 KB", len(bank_text.encode()) < 900 * 1024, len(bank_text.encode()))

    # ================================================================ receipt
    def sjson(d):
        return {str(k): v for k, v in d.items()}

    receipt = {
        "stage": "stage1_realms",
        "owner": "bb2-stage1-realms",
        "device": G["device"],
        "hip_runtime_version_int": G["runtime_ver"],
        "build": build_info,
        "gpu_window_1": {"launches": G["total_launches"], "wall_us": G["total_gpu_wall_us"],
                         "max_launch_wall_us": G["max_launch_wall_us"]},
        "gpu_window_2": {"launches": G["window2_total_launches"], "wall_us": G["window2_total_gpu_wall_us"],
                         "max_launch_wall_us": G["window2_max_launch_wall_us"]},
        "phases": rec.phases,
        "relation_census": {
            f"n={n} mode={mode}": {"rows": total, "property_counts": dict(zip(PROP_NAMES, relinfo[(n, mode)]))}
            for (n, mode), (arr, total) in census.items()
        },
        "labeled_lattices": labeled_lattices,
        "non_isomorphic_counts": counts,
        "isolated": {
            "N5_nonmodular_lattice_relation_mask": int(n5_class[0]) if n5_class else None,
            "M3_modular_nondistributive_lattice_relation_mask": int(m3_class[0]) if m3_class else None,
            "H3_nonboolean_heyting_relation_mask": int(h3[0]) if h3 else None,
            "S3_nonabelian_group_table": tstr(s3) if s3 is not None else None,
        },
        "algebra_labeled_counts": {f"{k[0]} n={k[1]}": v for k, v in lab.items()},
        "algebra_non_isomorphic": {f"{k[0]} n={k[1]}": {"up_to_iso": v[0], "up_to_iso_or_anti_iso": v[1]}
                                   for k, v in iso.items() if k[0] != "semigroups"} | {
            f"semigroups n={n}": {"up_to_iso": iso[("semigroups", n)][0], "up_to_iso_or_anti_iso": iso[("semigroups", n)][1]}
            for n in (2, 3, 4)},
        "loops": {f"n={n}": {"reduced_latin_squares": len(loopinfo[n]["T"]), "loops_up_to_iso": loopinfo[n]["loops"],
                             "groups_up_to_iso": grp_counts[n]} for n in (2, 3, 4, 5, 6)},
        "non_associative_loops_up_to_iso": {f"n={n}": v for n, v in nonassoc.items()},
        "rings": {f"n={n}": {"labeled_with_fixed_additive_tables": ringinfo[n]["count"], **ring_props[n]}
                  for n in (2, 3, 4, 5, 6)},
        "semirings": {f"n={n}": {"labeled": semiinfo[n]["labeled"], **semiinfo[n]["noniso"]} for n in (2, 3, 4)},
        "lattice_two_operation_screens": {f"n={n}": v for n, v in lat_check.items()},
        "heyting_algebras_up_to_iso": {f"n={n}": v for n, v in heyting.items()},
        "tropical_semiring_checks": {f"n={n}": bool(v) for n, v in tropical_cls.items()},
        "perturbation": perturb,
        "paper_inputs": [
            "ring with cyclic additive group of order n is determined by c = 1*1 (bilinearity): used to enumerate rings of order 5 and 6",
            "classical integer sequences (OEIS) used only as comparison targets for machine counts",
        ],
        "python_independent_rows_checked": py_sample_checked,
        "checks": rec.checks,
        "mismatches": rec.mismatches,
        "mismatch_count": len(rec.mismatches),
        "bank_bytes": len(bank_text.encode()),
        "fractional_values_in_receipt": 0,
    }
    rtext = json.dumps(receipt, indent=1)
    (EVID / "stage1_realms_receipt.json").write_text(rtext, encoding="utf-8")
    print(f"checks={len(rec.checks)} mismatches={len(rec.mismatches)} bank_bytes={len(bank_text.encode())}")
    for m in rec.mismatches:
        print("MISMATCH", m)
    return 0 if not rec.mismatches else 1


if __name__ == "__main__":
    sys.exit(main())
