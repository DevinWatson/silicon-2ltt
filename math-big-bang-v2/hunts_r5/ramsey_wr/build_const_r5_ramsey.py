"""Pure-Integer Constant Buffer Builder for Round-5 Slot-0 Dedicated Ramsey Hunter.

Builds `E:\\math-big-bang-v2\\hunts_r5\\const\\r5_ramsey_wr_const.bin` (`14,784 B` exact,
64-byte aligned) and its official BLAKE3-256 manifest `r5_ramsey_wr_const_manifest.json`.

Contents (100% pure-integer, ZERO floats, independently verified before serialization):
  1. Pure-integer Q16 Metropolis acceptance LUT `exp_lut[16][64]` (`floor(65535 * exp(-d / T_t))`).
  2. 6 focused Ramsey targets (100% GPU bandwidth; 95% open world-record frontiers + 5% calibration):
       * ridx=0 (35%): R(3,10)>=41 (n=40, s=3, t=10) - seed_idx=0 Round-5 v3 E=7, seed_idx=1 Round-4 E=9!
       * ridx=1 (25%): R(4,7)>=50  (n=49, s=4, t=7)  - seed_idx=0 Round-5 v3 E=26, seed_idx=1 Round-4 E=37!
       * ridx=2 (20%): R(5,6)>=59  (n=58, s=5, t=6)  - seed_idx=0 Round-5 v3 E=217, seed_idx=1 2-blk E=609!
       * ridx=3 (10%): R(4,6)>=37  (n=36, s=4, t=6)  - seed_idx=0 Round-5 v3 E=44, seed_idx=1 Round-4 E=47!
       * ridx=4 ( 5%): R(3,11)>=48 (n=47, s=3, t=11) - seed_idx=0 Round-5 v3 E=29, seed_idx=1 Round-4 E=38!
       * ridx=5 ( 5%): R(4,5)>=25  (n=24, s=4, t=5)  - calibration (strictly E>=12 non-solutions!).
  3. 8 verified diverse warm-start graphs per target (`upper_tri[26]`, exact `init_ks`, `init_kt`,
     `init_E`, and exact precomputed 64-bit `defect_mask`).

Strictly ZERO floating-point literals, types, division `/`, or `math`/`random` float APIs.
"""

from __future__ import annotations

import argparse
import json
import struct
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import verify_v3  # noqa: E402

MASK16: int = 0xFFFF
MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF

CONST_MAGIC: int = 0x523552414D575201  # "R5RAMWR\x01"
CONST_VERSION: int = 1
N_TARGETS: int = 6
N_SEEDS_PER_TARGET: int = 8
N_TEMP_LEVELS: int = 16
UT_U64_WORDS: int = 26
MAX_N: int = 58
CONST_TOTAL_BYTES: int = 14784  # 64 + 2048 + 384 + 12288

DEFAULT_CONST_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r5\const")
DEFAULT_CONST_BIN: Path = DEFAULT_CONST_DIR.joinpath("r5_ramsey_wr_const.bin")
DEFAULT_CONST_MANIFEST: Path = DEFAULT_CONST_DIR.joinpath("r5_ramsey_wr_const_manifest.json")

# ---------------------------------------------------------------------------
# Pure-Integer SplitMix64 PRNG (Deterministic, Zero Floats)
# ---------------------------------------------------------------------------

def sm64_mix(z: int) -> int:
    z &= MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


class SplitMix64:
    def __init__(self, seed: int) -> None:
        self.state = seed & MASK64

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        return sm64_mix(self.state)

    def randrange(self, bound: int) -> int:
        if bound <= 1:
            return 0
        return self.next_u64() % bound

    def sample_sorted(self, lo: int, hi_incl: int, k: int) -> List[int]:
        pool = list(range(lo, hi_incl + 1))
        out: List[int] = []
        for _ in range(k):
            idx = self.randrange(len(pool))
            out.append(pool.pop(idx))
        out.sort()
        return out


# ---------------------------------------------------------------------------
# 1. Pure-Integer Metropolis Acceptance LUT (`exp_lut[16][64]`, Q16)
# ---------------------------------------------------------------------------

# 16 temperatures T_t = TEMP_NUMS_Q4[t] / 16 spanning [1/8 .. 24] in exact rationals.
# Dense cold-to-moderate levels (2..16) sharpen low-energy polishing around E = 1..50,
# while warm levels (22..384) escape deep basins on R(5,6) and R(4,7).
TEMP_NUMS_Q4: Tuple[int, ...] = (
    2, 3, 4, 6, 8, 10, 12, 16, 22, 32, 48, 64, 96, 128, 256, 384
)


def _int_exp_neg_ratio_q16(num: int, den: int) -> int:
    """Compute floor(65535 * exp(-num / den)) using 100% pure-integer big-int Taylor series."""
    if num <= 0:
        return 65535
    if num > den * 14:
        return 0
    k = 0
    den_s = den
    while num * 4 > den_s:
        den_s <<= 1
        k += 1
    shift = 80
    one = 1 << shift
    acc = one
    term = one
    for j in range(1, 30):
        term = (term * num) // (den_s * j)
        if term == 0:
            break
        acc += term
    for _ in range(k):
        acc = (acc * acc) >> shift
    val = (65535 * one) // acc
    if val < 0:
        return 0
    if val > 65535:
        return 65535
    return val


def build_exp_lut() -> List[List[int]]:
    lut: List[List[int]] = []
    for t_num in TEMP_NUMS_Q4:
        row: List[int] = [65535]
        for d in range(1, 64):
            v = _int_exp_neg_ratio_q16(16 * d, t_num)
            if v > row[-1]:
                v = row[-1]
            row.append(v)
        lut.append(row)
    return lut


# ---------------------------------------------------------------------------
# 2. Exact Ramsey Packing (26 x uint64), Clique Counting & Defect Masks
# ---------------------------------------------------------------------------

def pack_upper_tri26(adj: Sequence[int], n: int) -> List[int]:
    """Pack symmetric loopless `adj[0..n-1]` (n <= 58) into 26 x uint64 upper triangle."""
    words = [0] * UT_U64_WORDS
    bit_idx = 0
    for i in range(n):
        row = adj[i]
        for j in range(i + 1, n):
            if (row >> j) & 1:
                words[bit_idx >> 6] |= 1 << (bit_idx & 63)
            bit_idx += 1
    return words


def unpack_upper_tri26(words: Sequence[int], n: int) -> List[int]:
    """Unpack 26 x uint64 upper triangle back to symmetric loopless `adj[0..n-1]`."""
    adj = [0] * n
    bit_idx = 0
    for i in range(n):
        for j in range(i + 1, n):
            if (words[bit_idx >> 6] >> (bit_idx & 63)) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            bit_idx += 1
    return adj


def comp_adj(adj: Sequence[int], n: int) -> List[int]:
    full = (1 << n) - 1
    return [full ^ adj[i] ^ (1 << i) for i in range(n)]


def validate_graph(adj: Sequence[int], n: int) -> None:
    if len(adj) != n:
        raise ValueError(f"Graph length {len(adj)} != n={n}")
    full = (1 << n) - 1
    for i in range(n):
        row = adj[i]
        if (row & ~full) != 0:
            raise ValueError(f"Upper bits set on vertex {i}")
        if (row >> i) & 1:
            raise ValueError(f"Nonzero diagonal on vertex {i}")
        for j in range(i + 1, n):
            if ((row >> j) & 1) != ((adj[j] >> i) & 1):
                raise ValueError(f"Asymmetry on ({i},{j})")


def count_cliques_exact(adj: Sequence[int], n: int, k: int) -> int:
    """Exact bitmask clique counter for `K_k` in graph `adj[0..n-1]`."""
    full = (1 << n) - 1

    def _rec(mask: int, rem: int) -> int:
        if rem == 1:
            return mask.bit_count()
        if rem == 2:
            c = 0
            m = mask
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                m ^= lsb
                c += (adj[v] & m).bit_count()
            return c
        if mask.bit_count() < rem:
            return 0
        c = 0
        m = mask
        while m.bit_count() >= rem:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            c += _rec(m & adj[v], rem - 1)
        return c

    return _rec(full, k)


def has_clique_in_mask(adj: Sequence[int], mask: int, rem: int) -> bool:
    """Fast early-exit exact predicate: does `mask` induce at least one `K_rem`?"""
    if rem == 1:
        return mask != 0
    if rem == 2:
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            if (adj[v] & m) != 0:
                return True
        return False
    if mask.bit_count() < rem:
        return False
    m = mask
    while m.bit_count() >= rem:
        lsb = m & -m
        v = lsb.bit_length() - 1
        m ^= lsb
        nxt = m & adj[v]
        if nxt.bit_count() >= rem - 1 and has_clique_in_mask(adj, nxt, rem - 1):
            return True
    return False


def compute_defect_mask_ks(adj: Sequence[int], n: int, s: int) -> int:
    """Exact 64-bit bitmask of all vertices participating in at least one `K_s` in `adj`."""
    dm = 0
    if s == 3:
        for u in range(n):
            au = adj[u]
            m = au & ~((1 << (u + 1)) - 1)
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                m ^= lsb
                tri = au & adj[v]
                if tri != 0:
                    dm |= (1 << u) | (1 << v) | tri
        return dm
    for u in range(n):
        if has_clique_in_mask(adj, adj[u], s - 1):
            dm |= 1 << u
    return dm


def count_cliques_from_v0(adj: Sequence[int], k: int, cap: int = 1000000) -> int:
    def _rec(mask: int, rem: int, acc: int) -> int:
        if acc >= cap:
            return cap
        if rem == 1:
            return acc + mask.bit_count()
        if rem == 2:
            m = mask
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                m ^= lsb
                acc += (adj[v] & m).bit_count()
                if acc >= cap:
                    return cap
            return acc
        if mask.bit_count() < rem:
            return acc
        m = mask
        while m.bit_count() >= rem:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            acc = _rec(m & adj[v], rem - 1, acc)
            if acc >= cap:
                return cap
        return acc

    return _rec(adj[0], k - 1, 0)


def make_circulant(n: int, diffs: Sequence[int]) -> List[int]:
    adj = [0] * n
    for i in range(n):
        m = 0
        for d in diffs:
            m |= (1 << ((i + d) % n)) | (1 << ((i - d) % n))
        m &= ~(1 << i)
        adj[i] = m
    return adj


def make_2block_circulant(n: int, d0: Sequence[int], d1: Sequence[int], dc: Sequence[int]) -> List[int]:
    m = n // 2
    adj = [0] * n
    for i in range(m):
        for d in d0:
            j = (i + d) % m
            if j != i:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        for d in d1:
            j = (i + d) % m
            if j != i:
                adj[m + i] |= 1 << (m + j)
                adj[m + j] |= 1 << (m + i)
        for d in dc:
            j = (i + d) % m
            adj[i] |= 1 << (m + j)
            adj[m + j] |= 1 << i
    if n == 2 * m + 1:
        last = 2 * m
        for i in range(0, m, 2):
            adj[last] |= 1 << i
            adj[i] |= 1 << last
        for i in range(1, m, 2):
            adj[last] |= 1 << (m + i)
            adj[m + i] |= 1 << last
    return adj


def make_gf49_cyclotomic(coset_indices: Sequence[int], order_div: int = 8) -> List[int]:
    """Construct Cayley graph over GF(7^2) = GF(7)[x]/(x^2 + 1) using multiplicative cosets."""
    # Primitive root g = 3 + x in GF(49) (x^2 = 6 mod 7; order of 3+x is 48)
    def _mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return ((a[0] * b[0] - a[1] * b[1]) % 7, (a[0] * b[1] + a[1] * b[0]) % 7)

    pows: List[Tuple[int, int]] = [(1, 0)]
    cur = (1, 0)
    gen = (3, 1)
    for _ in range(47):
        cur = _mul(cur, gen)
        pows.append(cur)
    assert len(set(pows)) == 48

    conn: set[Tuple[int, int]] = set()
    want = set(c % order_div for c in coset_indices)
    for k, elem in enumerate(pows):
        if (k % order_div) in want:
            conn.add(elem)
            conn.add(((-elem[0]) % 7, (-elem[1]) % 7))

    elems: List[Tuple[int, int]] = [(a, b) for a in range(7) for b in range(7)]
    adj = [0] * 49
    for i, (a1, b1) in enumerate(elems):
        m = 0
        for j, (a2, b2) in enumerate(elems):
            if i != j and ((a2 - a1) % 7, (b2 - b1) % 7) in conn:
                m |= 1 << j
        adj[i] = m
    return adj


# ---------------------------------------------------------------------------
# 3. Verified Round-5 v3 & Round-4 Champion Witnesses (Pure-Integer Constants)
# ---------------------------------------------------------------------------

# Verified Round-5 v3 R(3,10)>=41 E=7 champion (`ramsey_r0_R_3_10_41_E7_50e5daa8.txt`):
# n=40, #K_3=7, #K_10(comp)=0, 184 edges, deg in [8, 10]
R5V3_CHAMP_R310_E7: Tuple[int, ...] = (
    0x0000002401910828, 0x0000001020470508, 0x00000023041500a0, 0x000000808c005053,
    0x0000000a0060a0a8, 0x0000008062021015, 0x0000008060428288, 0x0000001081804454,
    0x000000a10b008202, 0x0000004a14901140, 0x0000004444200882, 0x0000000818446401,
    0x0000001501402228, 0x000000a022111810, 0x00000042022a8888, 0x0000001084054150,
    0x000000481800a007, 0x0000000514104062, 0x0000004401808806, 0x0000008c30d04000,
    0x00000000c02a2205, 0x0000001133104410, 0x0000004206081852, 0x00000001460c0281,
    0x0000000844241181, 0x0000000c80e06120, 0x0000000021c2860c, 0x0000005460010908,
    0x00000020802b0a00, 0x000000220c282062, 0x0000002a09900460, 0x0000004312108088,
    0x0000000880a21104, 0x00000084e0404214, 0x000000020a0e1401, 0x0000001143090a10,
    0x000000a808209082, 0x0000005070002105, 0x000000a088454600, 0x0000005200082168,
)

# Verified Round-5 v3 R(4,7)>=50 E=26 champion (`ramsey_r1_R_4_7_50_E26_1aa79deb.txt`):
# n=49, #K_4=23, #K_7(comp)=3, 433 edges, deg in [17, 20]
R5V3_CHAMP_R47_E26: Tuple[int, ...] = (
    0x000124ea20115c92, 0x000148961270b901, 0x00009389804d3248, 0x0001265908c8e404,
    0x00004e0720748961, 0x00009d44022b9250, 0x000132c24e072034, 0x0000713109a64901,
    0x0000eb20191c8092, 0x0001c0e406912c24, 0x0001a88145724a09, 0x00005848c0e40693,
    0x0000062434c96027, 0x000165022390524e, 0x0000c04e07243489, 0x00011029af49013a,
    0x000101191c909265, 0x0000e486992c04e0, 0x00008045720a49d4, 0x000029c0e486912c,
    0x00002134c9212713, 0x0000036392124cb2, 0x000090d225809c1e, 0x000008af49493a88,
    0x00011a5c90d2e580, 0x000006992424e262, 0x000064724249d640, 0x00003a44b09381c8,
    0x000115e929271102, 0x000123901a4cb011, 0x0000d325849c0c40, 0x0000ae49493a8804,
    0x00001c80d2a5849c, 0x0000992404e26053, 0x0001520249965232, 0x000044b09381c80d,
    0x0001e8282751008a, 0x0001921a54b09381, 0x000104809d6c4a69, 0x0000404932ca0647,
    0x00009602703921a4, 0x00010524eb20115c, 0x0000634996023039, 0x0000b01389880d32,
    0x00002927594088e4, 0x00001c10ac1a25c9, 0x0000849c44026b92, 0x00004932c0464724,
    0x000002743101a64b,
)

# Verified Round-5 v3 R(5,6)>=59 E=217 champion (`ramsey_r2_R_5_6_59_E217_c6a81b11.txt`):
# n=58, #K_5=155, #K_6(comp)=62, 776 edges, deg in [25, 28]
R5V3_CHAMP_R56_E217: Tuple[int, ...] = (
    0x012be0a326683cb4, 0x0253c3620cd97948, 0x01a782cc99a0f2d1, 0x014f0d992361e522,
    0x02be0a326683ea45, 0x013d36608d87d489, 0x02782cc99a0f2916, 0x00f45983161ed225,
    0x03e0b326283ea44a, 0x03c1664c507f6894, 0x0386c419b2f29129, 0x0305993341eda253,
    0x029b1066c3ca44a7, 0x001664c507d68b5f, 0x006cc11b0fa912be, 0x005193341e522dbc,
    0x01b3046c2ca44a7a, 0x03464cd07948b7f0, 0x02cc99a0fa912be0, 0x01183365e5225bc3,
    0x03326683cb44a782, 0x0220cd9794894f0d, 0x00c98a0fad12be0b, 0x0193361e52257c36,
    0x0326683cb45a782c, 0x0208d8794894f4d9, 0x0098a0fa9169e0b3, 0x003161fda257c166,
    0x0066cbca45a686c4, 0x00cd8796894f0519, 0x019b2fa9129e1a10, 0x03341e5a2d7c1464,
    0x006c3ea44a786cc9, 0x00d07948b4f05993, 0x01b0f29129e9b304, 0x0341f522dfc1464c,
    0x02c3fa44afa2cc18, 0x018794894f0d9933, 0x030f2d129e0b3266, 0x025f52257c3620cd,
    0x003fb44a782cc98a, 0x01794895f0d88336, 0x00f2d169e0b32668, 0x01e52253d36608d8,
    0x03ca45bf828c99a0, 0x03d4895f4d982361, 0x0329169e1b326683, 0x025a253c3664cd07,
    0x02a44bf868c19a2f, 0x016895f05193341f, 0x029129e1b1066cbc, 0x01a2d3c1664c5079,
    0x0244a786cc99b0f2, 0x008b4f05993141f5, 0x0112be9b3046c3ca, 0x022d3c3664c51794,
    0x004a7a6cc19b0f2d, 0x0095f0d883361f52,
)

# Verified Round-5 v3 R(4,6)>=37 E=44 champion (`ramsey_r3_R_4_6_37_E44_54245083.txt`):
# n=36, #K_4=11, #K_6(comp)=22, E = 2*11 + 22 = 44, 253 edges, deg in [13, 15]
R5V3_CHAMP_R46_E44: Tuple[int, ...] = (
    0x000000039c021568, 0x0000000522344a70, 0x0000000e60c00fe0, 0x0000000c280c79c1,
    0x00000009c1b07182, 0x000000028262a547, 0x000000098081e82f, 0x0000000e022f141c,
    0x0000000c1534883d, 0x0000000a364a6806, 0x000000006c1cb0a5, 0x000000004839934e,
    0x000000011013ec99, 0x0000000070e51678, 0x00000004954c925a, 0x00000001078e5d60,
    0x00000005936838c0, 0x000000060df092a1, 0x000000001ae0e58a, 0x00000002a981ce88,
    0x0000000472821d12, 0x00000000ac0729b2, 0x00000004ca876224, 0x00000003b05ea054,
    0x00000007780bc110, 0x0000000b505582a2, 0x0000000de022c701, 0x00000009c16e0c09,
    0x0000000283957301, 0x0000000505b8260e, 0x0000000e0f502c14, 0x000000081ce94071,
    0x0000000a2f819053, 0x00000001538a02a5, 0x000000006553418e, 0x00000001ce0003dc,
)

# Verified Round-5 v3 R(3,11)>=48 E=29 champion (`ramsey_r4_R_3_11_48_E29_db9c6312.txt`):
# n=47, #K_3=29, #K_11(comp)=0, 262 edges, deg in [10, 13]
R5V3_CHAMP_R311_E29: Tuple[int, ...] = (
    0x000024830060c020, 0x0000601e08808240, 0x0000120889818090, 0x0000201831060920,
    0x00004810060c1244, 0x00000060cc180089, 0x000000c190300912, 0x0000418210601224,
    0x0000010260c12448, 0x00000600c1804892, 0x00000c1983089100, 0x0000180306012248,
    0x000030600c124490, 0x000060c818088900, 0x0000011830091201, 0x0000012060122407,
    0x0000602440264904, 0x0000044182499008, 0x0000098788910018, 0x0000300600226430,
    0x0000420c02449060, 0x00000418248900c1, 0x0000183009120181, 0x0000006112240306,
    0x000060c20440060c, 0x0000418048920c10, 0x0000030491201830, 0x0000060022443026,
    0x00000c02448060c8, 0x000018248820c108, 0x0000300912018320, 0x0000601024060664,
    0x0000422440860c41, 0x00000260110c0983, 0x00000491241d0002, 0x000009204030640e,
    0x000012448060441a, 0x0000048b20c19020, 0x0000081201823060, 0x00001224030420c1,
    0x000024080604c180, 0x000008930c100204, 0x0000112418220601, 0x0000224830440c10,
    0x0000449060481804, 0x00000900c109300b, 0x0000100183112092,
)

# Verified Round-4 R(3,10)>=41 E=9 champion (`ramsey_r3_R_3_10_41_E9_5824b6bd.txt`):
# n=40, #K_3=9, #K_10(comp)=0, 184 edges, deg in [8, 11]
R4_CHAMP_R310_E9: Tuple[int, ...] = (
    0x0000002421910828, 0x0000001040470508, 0x00000023041508a0, 0x000000808c005053,
    0x0000000a0060a0a8, 0x0000008062021015, 0x0000008060428288, 0x00000000a1804454,
    0x000000a10b008202, 0x0000000a30901540, 0x0000004404200a82, 0x0000000818446405,
    0x0000001501402228, 0x000000a062111810, 0x00000042022a8888, 0x0000001084054150,
    0x000000401800a007, 0x0000000514104062, 0x0000004421808806, 0x0000008c70504000,
    0x00000000802a2205, 0x0000001153104410, 0x0000004202081852, 0x0000008146040281,
    0x0000000a04241181, 0x0000000c80e06120, 0x000000002182840c, 0x0000005460010908,
    0x00000020802b0a00, 0x000000010c0c22e1, 0x0000002208a82062, 0x0000004312108088,
    0x00000008a0a21104, 0x00000084c1404214, 0x000000020a0e1401, 0x0000005103080a10,
    0x000000a808209002, 0x0000005050002105, 0x000000a888454400, 0x0000005200882168,
)

# Verified Round-4 R(3,10)>=41 E=12 diverse basin (`ramsey_r3_R_3_10_41_E12_93a8f80d.txt`):
R4_CHAMP_R310_E12: Tuple[int, ...] = (
    0x000000b461000218, 0x000000c063020184, 0x000000208814880a, 0x0000004210884445,
    0x00000042180808a1, 0x0000001060818610, 0x0000000848460288, 0x0000001080a07052,
    0x00000001104a6602, 0x0000004202001161, 0x000000a408200928, 0x0000000800c25414,
    0x0000005038088a80, 0x0000002a21118180, 0x000000404a048988, 0x0000008504407024,
    0x000000818a0a2020, 0x0000001414210942, 0x000000a620084044, 0x0000000805151118,
    0x000000c060a82004, 0x0000000103120480, 0x0000005223008940, 0x00000025011008a8,
    0x0000000088e82003, 0x0000000414614202, 0x000000aaaa0a8000, 0x0000001005015454,
    0x000000a882021118, 0x0000000104543023, 0x0000002280104063, 0x0000004455010084,
    0x0000000a20a18100, 0x0000001144442218, 0x0000000882868401, 0x0000005514082840,
    0x0000000a084210a1, 0x0000004054842405, 0x000000288050521a, 0x0000000014158403,
)

# Verified Round-4 R(4,7)>=50 E=37 champion (`ramsey_r4_R_4_7_50_E37_4af5a576.txt`):
# n=49, #K_4=33, #K_7(comp)=4, 436 edges, deg in [17, 20]
R4_CHAMP_R47_E37: Tuple[int, ...] = (
    0x000124eb20115c92, 0x00014a9612703901, 0x00009389804d3248, 0x0001265908c8e404,
    0x00004e1720348961, 0x00009d44022b9250, 0x000132c24e072034, 0x0000713109a64901,
    0x0000ab201b1c8092, 0x0001e0e406912c24, 0x0001a88145724a09, 0x00005848c0e48693,
    0x0000862434c96027, 0x000165022390524e, 0x0000c04e07243489, 0x00019029af490938,
    0x000121191c809265, 0x0000e486992c04e0, 0x00008045720a49d4, 0x000009c0e486912c,
    0x00002134c9602713, 0x0000032392124cb2, 0x000080d225909c0e, 0x000008af49493a88,
    0x00011a5c90d2e580, 0x000006892424e362, 0x00004c724249d640, 0x00003a44b09381c8,
    0x000115e929271102, 0x000163901a4cb011, 0x0000d325849c0c40, 0x0000ae49493a8804,
    0x00001c80d2a5849d, 0x0000992404e26053, 0x0001520249965232, 0x000044b09381c80d,
    0x0001e8282551009a, 0x0001921a54b09381, 0x000104809d4c4a69, 0x0000404932ca0647,
    0x00009602703921a4, 0x00010524eb20115e, 0x0000634996023039, 0x0000b0138d880d32,
    0x00002927590088e4, 0x00001c10a81327c9, 0x0000849c64026a92, 0x00004932c046d724,
    0x000002743101a64b,
)

# Verified Round-4 R(4,7)>=50 E=44 diverse basin (`ramsey_r4_R_4_7_50_E44_7f248f09.txt`):
R4_CHAMP_R47_E44: Tuple[int, ...] = (
    0x000124e320115c92, 0x0001491702343921, 0x00001389890d3258, 0x000127594088e414,
    0x000040b013a3c90d, 0x00009c4c026b9242, 0x000132e046472424, 0x0000743921a60b01,
    0x0000eb20115c9292, 0x000096027c3909a4, 0x000189884d324849, 0x00005940c8e40693,
    0x00000720348b6127, 0x000144022b92504e, 0x0000c24717203419, 0x00013121a6490138,
    0x000128195c809275, 0x0000e526992c34f0, 0x0000804d724a09c6, 0x000008c8e406932c,
    0x00002434c9602703, 0x0001022a90524eb2, 0x00004e8724348960, 0x000009ae49013898,
    0x0001195480926594, 0x000086912c04e072, 0x0000457a0a49d640, 0x0001c0e486932e04,
    0x000134c920275310, 0x00012392124cb281, 0x0000d2a5809d0e48, 0x0000ae49493a8804,
    0x00001c80d245c08f, 0x0000992c24e26203, 0x0000724a49d64022, 0x0000e48694ad04ac,
    0x0001c9202711009a, 0x000190124cb291d1, 0x000125849d0c4869, 0x000049497ac80455,
    0x000090d225829d0e, 0x00012404e260534c, 0x00000249965232a9, 0x0000b09381c90d22,
    0x0000292751008ae4, 0x00001a4cb01381c9, 0x0000809c4c426992, 0x0000493aca064720,
    0x000002703921a44b,
)

# Verified Round-4 R(4,7)>=50 E=45 diverse basin (`ramsey_r4_R_4_7_50_E45_6d809be5.txt`):
R4_CHAMP_R47_E45: Tuple[int, ...] = (
    0x0001a4cb08191c90, 0x000089c2c486912c, 0x000013a8a045720a, 0x0001265848c2e486,
    0x0000ce260534c921, 0x00001d64222b9252, 0x00012cdc80f525a0, 0x0000711009ae4949,
    0x00004b09391c90d2, 0x000140c42e992c24, 0x0001288065720a49, 0x00005849c0e40691,
    0x0000a60514c92127, 0x0001e5230b90124c, 0x00001c80d325809c, 0x000190088e41413a,
    0x000101381c80d265, 0x000044a6b92404aa, 0x0000a065720249d6, 0x0001101a64b013a1,
    0x00000115c9282751, 0x00002303921a4cf0, 0x000090d325809c4c, 0x0000088e41493aca,
    0x0001383492d26590, 0x0000a6b90524e220, 0x0000647242499612, 0x00009a709013a389,
    0x000195c809275100, 0x0000e912c04e0724, 0x00005324a49c4c0a, 0x00010e486932c846,
    0x0001489602743901, 0x0000390524ea2013, 0x0001720341961270, 0x000074909289894d,
    0x0001c8092f5900c8, 0x000112c04f072034, 0x000124a09c440a6b, 0x0000c06912c24647,
    0x00009602703121a6, 0x00018d24ca20111c, 0x0000434896027079, 0x00001213a9804d72,
    0x0000092e5948c8a4, 0x0000404e272434c9, 0x0000249d64022b90, 0x000103903a44b013,
    0x000082759109a649,
)

# Verified Round-4 R(4,6)>=37 E=47 champion (`ramsey_r1_R_4_6_37_E47_fa794399.txt`):
# n=36, #K_4=17, #K_6(comp)=13, E = 2*17 + 13 = 47, 256 edges, deg in [13, 16]
R4_CHAMP_R46_E47: Tuple[int, ...] = (
    0x000000039c021568, 0x000000052a304e70, 0x0000000e70c01fe0, 0x0000000e280c79c1,
    0x00000009c0b07182, 0x000000028262a547, 0x000000098081e82f, 0x0000000e0607141c,
    0x0000000c1534883d, 0x0000000a364a6806, 0x000000007c1ca0a7, 0x000000004839934e,
    0x000000013073489d, 0x0000000260e50678, 0x00000004954c925a, 0x00000001079e4d60,
    0x00000005936838c0, 0x000000060dd092a1, 0x000000001ae0e588, 0x00000002a9c1ce08,
    0x0000000472829d12, 0x00000000e5053932, 0x000000044a8f7224, 0x00000003a05ea054,
    0x00000007782bc100, 0x0000000b505582a2, 0x0000000de022c781, 0x00000009c14e0c0b,
    0x0000000283155705, 0x0000000505b8360e, 0x0000000e0f702c14, 0x000000081ca94071,
    0x0000000a2f819053, 0x00000001538a22ad, 0x000000006553418e, 0x00000001ce0003dc,
)

# Verified Round-4 R(4,6)>=37 E=51 diverse basin (`ramsey_r1_R_4_6_37_E51_1d848c7a.txt`):
R4_CHAMP_R46_E51: Tuple[int, ...] = (
    0x000000029c18476a, 0x000000093a220875, 0x0000000a70441cb2, 0x0000000c605839d1,
    0x00000005048f608e, 0x000000078368a407, 0x0000000326418a0b, 0x0000000a09839c1c,
    0x0000000c9b073809, 0x00000000624fd441, 0x000000044815a2a5, 0x00000000917281ce,
    0x00000001b453838c, 0x0000000200f70538, 0x00000006c9b20211, 0x0000000982941ee0,
    0x0000000b052037d0, 0x000000062a107b92, 0x0000000c30a8a714, 0x000000081f640239,
    0x0000000056a2fc09, 0x00000008a51d6822, 0x00000001cc083a6c, 0x00000003bc14e090,
    0x00000007382949a0, 0x0000000e541a8362, 0x00000004a2f91051, 0x0000000941ca4583,
    0x00000003039c1907, 0x0000000705a6124e, 0x0000000e8a50460c, 0x0000000c44e0d921,
    0x0000000839c19072, 0x00000000738360e5, 0x00000000e7064538, 0x00000001ca2d818e,
)

# Verified Round-4 R(3,11)>=48 E=38 champion (`ramsey_r5_R_3_11_48_E38_cd7f68ae.txt`):
# n=47, #K_3=38, #K_11(comp)=0, 263 edges, deg in [10, 13]
R4_CHAMP_R311_E38: Tuple[int, ...] = (
    0x0000415401600252, 0x000006800a0005a5, 0x0000210004802b0a, 0x00004a4009801214,
    0x000014004200ac29, 0x0000280014805052, 0x000050006802b021, 0x0000280268084902,
    0x0000501400429086, 0x00000001a005a00d, 0x00004004a00b4812, 0x0000002900561494,
    0x0000020282282968, 0x0000009401505254, 0x000001480024a4a0, 0x000002a001684350,
    0x0000200a4ac20600, 0x0000094005210d40, 0x000016a00b004a00, 0x0000054114109480,
    0x00004a0028a82800, 0x000034005012d001, 0x00002800a481a901, 0x000004254151002c,
    0x000020029286a009, 0x0000484525051012, 0x0000000b4a4a0024, 0x00000010941500ca,
    0x000000ac29280020, 0x0000001a125006c0, 0x000002b084a100d0, 0x0000054849401600,
    0x0000129206880a00, 0x000005a525011080, 0x00000a0a12802501, 0x00001604b4014800,
    0x00002d2168002101, 0x0000505250848800, 0x000020a0820a4009, 0x000009435004a002,
    0x00005292800a4005, 0x0000210d4014900a, 0x0000401a80ac0012, 0x00001094025200a8,
    0x0000292900240150, 0x00005250016100a4, 0x0000252002100549,
)

# Verified Round-4 R(3,11)>=48 E=45 diverse basin (`ramsey_r5_R_3_11_48_E45_acc00d40.txt`):
R4_CHAMP_R311_E45: Tuple[int, ...] = (
    0x0000680640186804, 0x00000600e410804c, 0x0000380003010193, 0x0000018007012e02,
    0x000003082c800e04, 0x0000241201605c00, 0x0000600702007802, 0x000040112408e204,
    0x000000444902f004, 0x00000206d1009098, 0x000048482202c038, 0x00000040d0068079,
    0x0000492004180360, 0x0000120800a001c9, 0x00000300901105e1, 0x000001a000700f82,
    0x0000404e00e0400c, 0x0000048204980d00, 0x00000b0e07400800, 0x0000020c0ac21081,
    0x000010180f02d003, 0x000049049601a020, 0x000038002a0d8020, 0x00000490130b2010,
    0x000040012094032c, 0x0000002040fc044c, 0x000020010036109a, 0x0000400390580110,
    0x0000382028a04a00, 0x000000e411400492, 0x0000101b02000b03, 0x000000f808204a02,
    0x000008644d0000c0, 0x000000e048070261, 0x00000411202d0341, 0x00002400c01d2410,
    0x00002b04c09000a0, 0x00000603b2009000, 0x00003103a0010d00, 0x00007802a0828008,
    0x000014500024d018, 0x00005030000c6212, 0x0000492c00820022, 0x0000049110641405,
    0x000003c050502004, 0x000000d814400065, 0x00000680092114c1,
)


# ---------------------------------------------------------------------------
# 4. Pinned 6 Focused Round-5 Ramsey Targets & Diverse Seed Generator
# ---------------------------------------------------------------------------

# Radziszowski Dynamic Survey DS1 Rev. 18 (April 2026) bounds:
#   R(3,10) in [40, 41], R(4,7) in [49, 58], R(5,6) in [58, 87],
#   R(4,6) in [36, 40], R(3,11) in [47, 50], R(4,5) = 25.
# (ridx, name, n, s, t, w_s, w_t, d_min, d_max, steps_per_iter, survey_lb, survey_ub, is_cal, warp_pct)
RAMSEY_TARGET_SPECS: Tuple[
    Tuple[int, str, int, int, int, int, int, int, int, int, int, int, int, int], ...
] = (
    (0, "R(3,10)>=41", 40, 3, 10, 1, 1,  7, 12, 1, 40, 41, 0, 35),
    (1, "R(4,7)>=50",  49, 4,  7, 1, 1, 14, 22, 2, 49, 58, 0, 25),
    (2, "R(5,6)>=59",  58, 5,  6, 1, 1, 20, 32, 2, 58, 87, 0, 20),
    (3, "R(4,6)>=37",  36, 4,  6, 2, 1, 10, 18, 3, 36, 40, 0, 10),
    (4, "R(3,11)>=48", 47, 3, 11, 1, 1,  9, 14, 1, 47, 50, 0,  5),
    (5, "R(4,5)>=25",  24, 4,  5, 1, 1,  6, 14, 4, 25, 25, 1,  5),
)


def _perturb_graph(adj: Sequence[int], n: int, d_min: int, d_max: int, n_flips: int, rng: SplitMix64) -> List[int]:
    g = list(adj)
    flips_done = 0
    for _ in range(n_flips * 12):
        if flips_done >= n_flips:
            break
        u = rng.randrange(n)
        v = rng.randrange(n - 1)
        if v >= u:
            v += 1
        has_e = (g[u] >> v) & 1
        du = g[u].bit_count()
        dv = g[v].bit_count()
        if has_e:
            if du - 1 >= d_min and dv - 1 >= d_min:
                g[u] ^= 1 << v
                g[v] ^= 1 << u
                flips_done += 1
        else:
            if du + 1 <= d_max and dv + 1 <= d_max:
                g[u] |= 1 << v
                g[v] |= 1 << u
                flips_done += 1
    return g


def build_ramsey_seeds() -> Tuple[List[Dict[str, Any]], List[List[Dict[str, Any]]]]:
    """Build & verify all 6 targets x 8 diverse seeds (seed_idx=0 strictly min_seed_E)."""
    rng = SplitMix64(0x523552414D575235)
    targets_out: List[Dict[str, Any]] = []
    all_seeds: List[List[Dict[str, Any]]] = []

    # seed_kind=0 -> Round-5 v3 champion (strictly seed_idx=0!)
    # seed_kind=1 -> Round-4 champion / diverse basin (preserved at seed_idx=1 for diversity!)
    pinned_r4: Dict[int, List[Tuple[int, Tuple[int, ...]]]] = {
        0: [(0, R5V3_CHAMP_R310_E7), (1, R4_CHAMP_R310_E9), (1, R4_CHAMP_R310_E12)],
        1: [(0, R5V3_CHAMP_R47_E26), (1, R4_CHAMP_R47_E37), (1, R4_CHAMP_R47_E44), (1, R4_CHAMP_R47_E45)],
        2: [(0, R5V3_CHAMP_R56_E217)],
        3: [(0, R5V3_CHAMP_R46_E44), (1, R4_CHAMP_R46_E47), (1, R4_CHAMP_R46_E51)],
        4: [(0, R5V3_CHAMP_R311_E29), (1, R4_CHAMP_R311_E38), (1, R4_CHAMP_R311_E45)],
        5: [],
    }

    pinned_circs: Dict[int, List[Tuple[int, ...]]] = {
        0: [
            (3, 7, 9, 14, 15, 20),
            (1, 4, 6, 13, 17, 20),
            (2, 5, 9, 12, 16, 19),
        ],
        1: [
            (6, 8, 9, 11, 17, 18, 20, 21, 24),
            (1, 4, 7, 10, 12, 15, 19, 22, 23),
            (2, 5, 6, 11, 13, 16, 18, 20, 24),
        ],
        2: [
            (1, 4, 9, 10, 14, 16, 19, 20, 21, 22, 23, 27, 28),
            (3, 7, 8, 10, 13, 14, 15, 17, 20, 24, 25, 26, 29),
            (2, 5, 7, 9, 10, 11, 12, 13, 18, 19, 21, 22, 26, 29),
        ],
        3: [
            (5, 10, 11, 12, 13, 14, 16),
            (1, 3, 7, 9, 10, 14, 17),
            (2, 5, 6, 8, 13, 15, 17),
        ],
        4: [
            (1, 2, 8, 12, 17, 21),
            (1, 4, 7, 13, 19, 22),
            (1, 2, 5, 8, 13, 19),
            (1, 3, 7, 11, 16, 20),
        ],
        # Calibration ridx=5 R(4,5;24): STRICTLY non-solutions (E >= 12) so GPU genuinely solves!
        5: [
            (1, 2, 3, 5, 7),
            (1, 3, 4, 6, 9),
            (1, 2, 5, 7, 10),
            (2, 3, 5, 8, 11),
            (1, 4, 6, 7, 11),
            (1, 2, 4, 6, 10),
            (1, 3, 5, 8, 10),
            (2, 4, 5, 7, 9),
        ],
    }

    # Pinned strong 2-block-circulant / QR_29 seeds for R(5,6)>=59 (n=58 = 2 * 29)
    pinned_r56_2blk: List[Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]] = [
        (
            (1, 5, 6, 7, 9),
            (2, 3, 8, 10, 12),
            (0, 2, 4, 5, 7, 10, 13, 14, 15, 16, 19, 22, 23, 26, 27, 28),
        ),
        (
            (1, 5, 6, 7, 9, 13),
            (2, 3, 8, 10, 11, 14),
            (2, 3, 5, 7, 8, 12, 18, 19, 22, 23, 25, 26, 27, 28),
        ),
        (
            (1, 4, 5, 6, 7, 8, 13),
            (2, 3, 8, 10, 11, 12, 14),
            (1, 2, 5, 6, 7, 8, 10, 12, 13, 17, 20, 27),
        ),
        (
            (1, 4, 5, 6, 7, 9, 13),
            (2, 3, 5, 8, 11, 12, 14),
            (3, 4, 5, 6, 7, 9, 10, 11, 13, 18, 22, 27),
        ),
        (
            (1, 4, 5, 6, 7, 9, 13),
            (2, 3, 8, 10, 11, 12, 14),
            (1, 3, 6, 9, 10, 15, 18, 23, 24, 25, 26, 28),
        ),
    ]

    for spec in RAMSEY_TARGET_SPECS:
        ridx, name, n, s, t, w_s, w_t, d_min, d_max, spi, slb, sub, is_cal, wpct = spec
        candidates: List[Tuple[int, int, int, int, List[int]]] = []
        seen_ut: set[Tuple[int, ...]] = set()

        def _try_add(adj: Sequence[int], seed_kind: int) -> bool:
            g = [int(x) & MASK64 for x in adj]
            validate_graph(g, n)
            degs = [row.bit_count() for row in g]
            if min(degs) < d_min or max(degs) > d_max:
                return False
            ut = tuple(pack_upper_tri26(g, n))
            if ut in seen_ut:
                return False
            ks = count_cliques_exact(g, n, s)
            kt = count_cliques_exact(comp_adj(g, n), n, t)
            if t >= 10 and kt > 64:
                return False
            if ks > 4096 or kt > 4096:
                return False
            e = w_s * ks + w_t * kt
            if is_cal and e < 12:
                return False
            seen_ut.add(ut)
            candidates.append((e, ks, kt, seed_kind, g))
            return True

        # 1. Verified Round-4 champions (guaranteed seed_idx=0 for ridx=0,1,3,4!)
        champ_adj: List[int] = []
        for sk, raw_adj in pinned_r4[ridx]:
            if _try_add(raw_adj, sk) and not champ_adj:
                champ_adj = [int(x) for x in raw_adj]

        # 2. For R(4,7)>=50 (n=49): GF(49) cyclotomic / Paley-like algebraic seeds
        if ridx == 1:
            for cosets in ((0, 1, 2), (0, 2, 5), (0, 1, 3)):
                _try_add(make_gf49_cyclotomic(cosets, order_div=8), 4)

        # 3. For R(5,6)>=59 (n=58): strong 2-block-circulant / QR_29 seeds
        if ridx == 2:
            for d0, d1, dc in pinned_r56_2blk:
                _try_add(make_2block_circulant(n, d0, d1, dc), 3)

        # 4. Pinned circulants
        for diffs in pinned_circs[ridx]:
            _try_add(make_circulant(n, diffs), 2)

        # 5. Perturbed diverse variants of Round-4 champion (2..4 edge kicks) so warps fan out
        #    around the best known basin while keeping strong circulants in the 8-seed pool
        if champ_adj:
            for k_flips in (2, 3, 4, 5):
                _try_add(_perturb_graph(champ_adj, n, d_min, d_max, k_flips, rng), 5)

        # 6. Top off with deterministic circulant / perturbed seeds if fewer than 8 distinct
        half = n // 2
        if len(candidates) < N_SEEDS_PER_TARGET:
            target_deg_lo = max(1, d_min // 2)
            target_deg_hi = min(half, max(target_deg_lo + 1, d_max // 2))
            for _ in range(120):
                if len(candidates) >= N_SEEDS_PER_TARGET + 4:
                    break
                sz = target_deg_lo + rng.randrange(target_deg_hi - target_deg_lo + 1)
                diffs = rng.sample_sorted(1, half, sz)
                a = make_circulant(n, diffs)
                if d_min <= a[0].bit_count() <= d_max:
                    _try_add(a, 2)

        candidates.sort(key=lambda x: (x[0], x[3]))
        while len(candidates) < N_SEEDS_PER_TARGET:
            base = candidates[len(candidates) % len(candidates)][4]
            _try_add(_perturb_graph(base, n, d_min, d_max, 3, rng), 5)
            candidates.sort(key=lambda x: (x[0], x[3]))

        # Select 8 diverse seeds:
        #   - seed_idx = 0: strictly best v3 champion (sk == 0, min_seed_E!)
        #   - seed_idx = 1: strictly Round-4 champion (sk == 1) when present, or best
        #                   structural 2-block-circulant (ridx == 2) for fresh-basin diversity!
        #   - seed_idx = 2..7: balanced mix of perturbed v3 / secondary basins + structural seeds.
        if champ_adj:
            v3_champs = [c for c in candidates if c[3] == 0]
            r4_champs = [c for c in candidates if c[3] == 1]
            pert_pool = [c for c in candidates if c[3] == 5]
            structural = [c for c in candidates if c[3] in (2, 3, 4)]

            pinned_head: List[Tuple[int, int, int, int, List[int]]] = []
            if v3_champs:
                pinned_head.append(v3_champs[0])
            if r4_champs:
                pinned_head.append(r4_champs[0])
            elif structural:
                pinned_head.append(structural[0])

            rem_champs_pert = [c for c in (r4_champs[1:] + pert_pool) if c not in pinned_head]
            rem_struct = [c for c in structural if c not in pinned_head]
            tail_pool = rem_champs_pert[:3] + rem_struct[:3]
            for c in candidates:
                if len(pinned_head) + len(tail_pool) >= N_SEEDS_PER_TARGET:
                    break
                if c not in pinned_head and c not in tail_pool:
                    tail_pool.append(c)
            tail_sorted = sorted(tail_pool[: N_SEEDS_PER_TARGET - len(pinned_head)], key=lambda x: (x[0], x[3]))
            chosen = pinned_head + tail_sorted
        else:
            chosen = candidates[:N_SEEDS_PER_TARGET]

        row_seeds: List[Dict[str, Any]] = []
        for e, ks, kt, sk, adj in chosen:
            if is_cal:
                assert e >= 12, f"Calibration seed for ridx={ridx} must satisfy E>=12, got {e}"
            ut = pack_upper_tri26(adj, n)
            assert unpack_upper_tri26(ut, n) == adj
            dm = compute_defect_mask_ks(adj, n, s)
            row_seeds.append(
                {
                    "upper_tri": ut,
                    "init_ks": ks,
                    "init_kt": kt,
                    "init_E": e,
                    "seed_kind": sk,
                    "defect_mask": dm,
                }
            )

        min_seed_E = row_seeds[0]["init_E"]
        assert min_seed_E == min(sd["init_E"] for sd in row_seeds), (
            f"seed_idx=0 must be min_seed_E for ridx={ridx}: got {[sd['init_E'] for sd in row_seeds]}"
        )
        emit_thresh_E = 0 if is_cal else max(0, min_seed_E - 1)
        targets_out.append(
            {
                "ridx": ridx,
                "name": name,
                "n": n,
                "s": s,
                "t": t,
                "w_s": w_s,
                "w_t": w_t,
                "d_min": d_min,
                "d_max": d_max,
                "steps_per_iter": spi,
                "emit_thresh_E": emit_thresh_E,
                "survey_lb": slb,
                "survey_ub": sub,
                "is_calibration": is_cal,
                "min_seed_E": min_seed_E,
                "mask_n": (1 << n) - 1,
                "warp_pct": wpct,
            }
        )
        all_seeds.append(row_seeds)

    return targets_out, all_seeds


# ---------------------------------------------------------------------------
# 5. Binary Serialization & Exact Deserialization (`14,784 B` Exact)
# ---------------------------------------------------------------------------

def serialize_r5_ramsey_const(
    exp_lut: Sequence[Sequence[int]],
    targets: Sequence[Dict[str, Any]],
    seeds: Sequence[Sequence[Dict[str, Any]]],
) -> bytes:
    buf = bytearray()

    # 1. Header (64 B)
    buf += struct.pack(
        "<QIIIIIIQ3Q",
        CONST_MAGIC,
        CONST_VERSION,
        N_TARGETS,
        N_SEEDS_PER_TARGET,
        N_TEMP_LEVELS,
        UT_U64_WORDS,
        MAX_N,
        CONST_TOTAL_BYTES,
        0,
        0,
        0,
    )
    assert len(buf) == 64

    # 2. exp_lut[16][64] (2,048 B)
    for row in exp_lut:
        assert len(row) == 64
        buf += struct.pack("<64H", *(int(x) & MASK16 for x in row))
    assert len(buf) == 64 + 2048

    # 3. targets[6] (6 * 64 = 384 B)
    for tgt in targets:
        buf += struct.pack(
            "<14IQ",
            int(tgt["ridx"]),
            int(tgt["n"]),
            int(tgt["s"]),
            int(tgt["t"]),
            int(tgt["w_s"]),
            int(tgt["w_t"]),
            int(tgt["d_min"]),
            int(tgt["d_max"]),
            int(tgt["steps_per_iter"]),
            int(tgt["emit_thresh_E"]),
            int(tgt["survey_lb"]),
            int(tgt["survey_ub"]),
            int(tgt["is_calibration"]),
            int(tgt["min_seed_E"]),
            int(tgt["mask_n"]) & MASK64,
        )
    assert len(buf) == 64 + 2048 + 384

    # 4. seeds[6][8] (48 * 256 = 12,288 B)
    for ridx in range(N_TARGETS):
        assert len(seeds[ridx]) == N_SEEDS_PER_TARGET
        for sd in seeds[ridx]:
            ut = sd["upper_tri"]
            assert len(ut) == UT_U64_WORDS
            buf += struct.pack(
                "<26QIIIIQ3Q",
                *(int(w) & MASK64 for w in ut),
                int(sd["init_ks"]) & MASK32,
                int(sd["init_kt"]) & MASK32,
                int(sd["init_E"]) & MASK32,
                int(sd["seed_kind"]) & MASK32,
                int(sd["defect_mask"]) & MASK64,
                0,
                0,
                0,
            )

    assert len(buf) == CONST_TOTAL_BYTES, f"Size mismatch: {len(buf)} != {CONST_TOTAL_BYTES}"
    return bytes(buf)


def parse_r5_ramsey_const(raw: bytes) -> Dict[str, Any]:
    if len(raw) != CONST_TOTAL_BYTES:
        raise ValueError(f"Bad const size: {len(raw)} != {CONST_TOTAL_BYTES}")
    off = 0
    hdr = struct.unpack_from("<QIIIIIIQ3Q", raw, off)
    off += 64
    if hdr[0] != CONST_MAGIC or hdr[1] != CONST_VERSION or hdr[7] != CONST_TOTAL_BYTES:
        raise ValueError(f"Bad R5RamseyConstHeader: magic={hex(hdr[0])} ver={hdr[1]} bytes={hdr[7]}")

    exp_lut: List[List[int]] = []
    for _ in range(N_TEMP_LEVELS):
        exp_lut.append(list(struct.unpack_from("<64H", raw, off)))
        off += 128

    targets: List[Dict[str, Any]] = []
    for _ in range(N_TARGETS):
        t = struct.unpack_from("<14IQ", raw, off)
        off += 64
        targets.append(
            {
                "ridx": t[0],
                "name": f"R({t[2]},{t[3]})>={t[1] + 1}",
                "n": t[1],
                "s": t[2],
                "t": t[3],
                "w_s": t[4],
                "w_t": t[5],
                "d_min": t[6],
                "d_max": t[7],
                "steps_per_iter": t[8],
                "emit_thresh_E": t[9],
                "survey_lb": t[10],
                "survey_ub": t[11],
                "is_calibration": t[12],
                "min_seed_E": t[13],
                "mask_n": t[14],
            }
        )

    seeds: List[List[Dict[str, Any]]] = []
    for _ in range(N_TARGETS):
        row: List[Dict[str, Any]] = []
        for _ in range(N_SEEDS_PER_TARGET):
            s = struct.unpack_from("<26QIIIIQ3Q", raw, off)
            off += 256
            row.append(
                {
                    "upper_tri": list(s[:26]),
                    "init_ks": s[26],
                    "init_kt": s[27],
                    "init_E": s[28],
                    "seed_kind": s[29],
                    "defect_mask": s[30],
                }
            )
        seeds.append(row)

    assert off == CONST_TOTAL_BYTES
    return {
        "magic": hdr[0],
        "version": hdr[1],
        "total_bytes": hdr[7],
        "exp_lut": exp_lut,
        "targets": targets,
        "seeds": seeds,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Build Round-5 Slot-0 Ramsey const buffer.")
    ap.add_argument("--out-bin", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--out-manifest", type=Path, default=DEFAULT_CONST_MANIFEST)
    args = ap.parse_args(argv)

    exp_lut = build_exp_lut()
    targets, seeds = build_ramsey_seeds()
    blob = serialize_r5_ramsey_const(exp_lut, targets, seeds)

    # Round-trip self-check
    parsed = parse_r5_ramsey_const(blob)
    assert len(parsed["targets"]) == N_TARGETS
    for ridx in range(N_TARGETS):
        tgt = parsed["targets"][ridx]
        n = int(tgt["n"])
        s = int(tgt["s"])
        t = int(tgt["t"])
        for sidx, sd in enumerate(parsed["seeds"][ridx]):
            adj = unpack_upper_tri26(sd["upper_tri"], n)
            validate_graph(adj, n)
            ks = count_cliques_exact(adj, n, s)
            kt = count_cliques_exact(comp_adj(adj, n), n, t)
            e = int(tgt["w_s"]) * ks + int(tgt["w_t"]) * kt
            assert ks == sd["init_ks"] and kt == sd["init_kt"] and e == sd["init_E"], (ridx, sidx)
            assert compute_defect_mask_ks(adj, n, s) == sd["defect_mask"]

    args.out_bin.parent.mkdir(parents=True, exist_ok=True)
    args.out_bin.write_bytes(blob)
    b3_hex = verify_v3.blake3_hash(blob).hex()

    manifest: Dict[str, Any] = {
        "schema": "r5_ramsey_wr_const_manifest_v1",
        "const_bin": str(args.out_bin),
        "const_bytes": len(blob),
        "const_blake3": b3_hex,
        "const_magic_hex": f"0x{CONST_MAGIC:016x}",
        "const_version": CONST_VERSION,
        "temp_nums_q4": list(TEMP_NUMS_Q4),
        "targets": [
            {
                "ridx": int(tgt["ridx"]),
                "name": str(tgt["name"]),
                "n": int(tgt["n"]),
                "s": int(tgt["s"]),
                "t": int(tgt["t"]),
                "w_s": int(tgt["w_s"]),
                "w_t": int(tgt["w_t"]),
                "d_min": int(tgt["d_min"]),
                "d_max": int(tgt["d_max"]),
                "steps_per_iter": int(tgt["steps_per_iter"]),
                "emit_thresh_E": int(tgt["emit_thresh_E"]),
                "survey_lb": int(tgt["survey_lb"]),
                "survey_ub": int(tgt["survey_ub"]),
                "is_calibration": int(tgt["is_calibration"]),
                "warp_pct": int(tgt["warp_pct"]),
                "min_seed_E": int(tgt["min_seed_E"]),
                "seed_energies": [int(sd["init_E"]) for sd in seeds[int(tgt["ridx"])]],
                "seed_ks": [int(sd["init_ks"]) for sd in seeds[int(tgt["ridx"])]],
                "seed_kt": [int(sd["init_kt"]) for sd in seeds[int(tgt["ridx"])]],
                "seed_kinds": [int(sd["seed_kind"]) for sd in seeds[int(tgt["ridx"])]],
                "seed0_defect_vertices": int(seeds[int(tgt["ridx"])][0]["defect_mask"]).bit_count(),
            }
            for tgt in targets
        ],
    }
    args.out_manifest.parent.mkdir(parents=True, exist_ok=True)
    args.out_manifest.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    # Self-audit manifest with verify_v3
    _, jv = verify_v3.scan_json_file(args.out_manifest, args.out_manifest.name)
    assert not jv, f"Manifest JSON violations: {jv}"

    print(json.dumps(manifest, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
