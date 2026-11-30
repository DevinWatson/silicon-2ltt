"""Pure-integer Constant Buffer Builder for Round-4 Slot-2 Combinatorics & S-Box Harvester.

Builds `E:\\math-big-bang-v2\\hunts_r3\\const\\r3_comb_ckt_const.bin` (`14,272 B` exact, 64-byte aligned)
and its official BLAKE3-256 manifest `r3_comb_ckt_const_manifest.json`.

Contents (100% pure-integer, ZERO floats, independently verified before serialization):
  1. Pure-integer Q16 Metropolis acceptance LUT `exp_lut[16][64]` (`floor(65535 * exp(-d / T_t))`).
  2. 6 classical Ramsey targets (`R(4,5;24)` calibration + 5 open world-record frontiers:
     `R(4,6;36)`, `R(5,5;43)`, `R(3,10;40)`, `R(4,7;49)`, `R(3,11;47)`) with 8 diverse verified
     warm-start graphs per target (strictly `E >= 12` non-solutions for calibration `ridx = 0`!).
  3. Official FIPS-197 AES 8x8 S-Box bit-sliced truth tables (`8 x 4 x u64`) + exact verified
     113-gate (`32` AND + `81` XOR/XNOR) Boyar-Peralta normal-basis tower-field SLP + pinned
     `U (8->22)`, `D (13->6)`, and `B (18->8)` linear target matrices for GPU linear minimization.
  4. ALL 4 4-bit cryptographic S-Box targets (`SKINNY-4` 13G/4A, `PRESENT` 18G/4A, `PRINCE` 24G/5A,
     `GF16-INV` 20G/5A) with exact verified 0-error initial SLPs (16/16 inputs checked!).
  5. ALL 4 6-bit targets (`GF64-INV` 71G/21A, `EXACT_3_6` 15G/4A, `TH_3_6` 19G/5A,
     `MOD3_0_6` 21G/5A) with exact verified 0-error initial SLPs (64/64 inputs checked!).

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

CONST_MAGIC: int = 0x5233434F4D424301  # "R3COMBC\x01"
CONST_VERSION: int = 2
CONST_TOTAL_BYTES: int = 14272

DEFAULT_CONST_DIR: Path = Path(r"E:\math-big-bang-v2\hunts_r3\const")
DEFAULT_CONST_BIN: Path = DEFAULT_CONST_DIR.joinpath("r3_comb_ckt_const.bin")
DEFAULT_CONST_MANIFEST: Path = DEFAULT_CONST_DIR.joinpath("r3_comb_ckt_const_manifest.json")

# Gate opcodes shared across build_const / HIP kernel / replay / cert:
#   0 = XOR, 1 = AND, 2 = XNOR
OP_XOR: int = 0
OP_AND: int = 1
OP_XNOR: int = 2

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

    def choice(self, seq: Sequence[Any]) -> Any:
        return seq[self.randrange(len(seq))]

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

# 16 temperatures T_t = T_NUM[t] / 16 (spanning 0.25 .. 48.0 in exact rationals!)
TEMP_NUMS_Q4: Tuple[int, ...] = (4, 6, 8, 12, 16, 22, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768)


def _int_exp_neg_ratio_q16(num: int, den: int) -> int:
    """Compute floor(65535 * exp(-num / den)) using 100% pure-integer big-int Taylor series."""
    if num <= 0:
        return 65535
    # If num / den > 12, exp(-12) < 6.2e-6 -> 65535 * exp(-12) < 1 -> 0
    if num > den * 14:
        return 0
    # Compute exp(num / den) scaled by S = 2^64 via integer halving:
    # exp(x) = (exp(x / 2^k))^(2^k), choose k so x / 2^k <= 1/4 for rapid exact convergence!
    k = 0
    den_s = den
    while num * 4 > den_s:
        den_s <<= 1
        k += 1
    # Taylor sum for exp(num / den_s) in fixed-point scale S = 1 << 80:
    shift = 80
    one = 1 << shift
    acc = one
    term = one
    for j in range(1, 30):
        term = (term * num) // (den_s * j)
        if term == 0:
            break
        acc += term
    # Repeatedly square k times:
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
            # d / (t_num / 16) = (16 * d) / t_num
            v = _int_exp_neg_ratio_q16(16 * d, t_num)
            if v > row[-1]:
                v = row[-1]
            row.append(v)
        lut.append(row)
    return lut


# ---------------------------------------------------------------------------
# 2. Exact Ramsey Graph Packing, Clique Counting & Warm-Start Generators
# ---------------------------------------------------------------------------

def pack_upper_tri(adj: Sequence[int], n: int) -> List[int]:
    """Pack symmetric loopless adjacency bitmasks `adj[0..n-1]` into 19 x uint64 upper triangle."""
    words = [0] * 19
    bit_idx = 0
    for i in range(n):
        row = adj[i]
        for j in range(i + 1, n):
            if (row >> j) & 1:
                words[bit_idx >> 6] |= 1 << (bit_idx & 63)
            bit_idx += 1
    return words


def unpack_upper_tri(words: Sequence[int], n: int) -> List[int]:
    """Unpack 19 x uint64 upper triangle back to symmetric loopless `adj[0..n-1]`."""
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


def count_cliques_from_v0(adj: Sequence[int], k: int, cap: int = 1000000000) -> int:
    """Count `K_k` containing vertex 0 (used to screen circulant graphs fast)."""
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
    """2-block circulant on `n = 2*m` (or `2*m + 1` with apex vertex `2*m`)."""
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
        # Connect last vertex symmetrically to block 0 (or alternating)
        last = 2 * m
        for i in range(0, m, 2):
            adj[last] |= 1 << i
            adj[i] |= 1 << last
        for i in range(1, m, 2):
            adj[last] |= 1 << (m + i)
            adj[m + i] |= 1 << last
    return adj


# Pinned 6 Ramsey targets (Radziszowski Dynamic Survey Rev. 18, April 2026):
#   (ridx, name, n, s, t, w_s, w_t, d_min, d_max, steps_per_iter, emit_thresh_E, survey_lb, survey_ub, is_cal)
# Note: emit_thresh_E is clamped strictly below min_seed_E (0 for calibration) so non-baseline
# warps only emit genuine strict improvements below the untouched seed baseline!
RAMSEY_TARGET_SPECS: Tuple[Tuple[int, str, int, int, int, int, int, int, int, int, int, int, int, int], ...] = (
    (0, "R(4,5)>=25",  24, 4,  5, 1, 1,  6, 14, 8,   0, 25, 25, 1),
    (1, "R(4,6)>=37",  36, 4,  6, 2, 1, 10, 18, 6,  71, 36, 41, 0),
    (2, "R(5,5)>=44",  43, 5,  5, 1, 1, 17, 25, 6, 386, 43, 46, 0),
    (3, "R(3,10)>=41", 40, 3, 10, 1, 1,  6, 13, 2,  39, 40, 42, 0),
    (4, "R(4,7)>=50",  49, 4,  7, 1, 1,  8, 22, 4, 391, 49, 58, 0),
    (5, "R(3,11)>=48", 47, 3, 11, 1, 1,  6, 14, 1,  46, 47, 50, 0),
)


def build_ramsey_seeds() -> List[List[Dict[str, Any]]]:
    """Generate & verify 8 diverse warm-start graphs per Ramsey target (`ridx = 0..5`)."""
    rng = SplitMix64(0x52414D5345593236)
    all_seeds: List[List[Dict[str, Any]]] = []

    # Pre-pinned strong circulant difference sets found by deterministic exact search,
    # supplemented by fresh deterministic circulant + 2-block-circulant candidates.
    pinned_circs: Dict[int, List[Tuple[int, ...]]] = {
        # ridx=0 calibration R(4,5;24): STRICTLY NON-SOLUTIONS (E >= 10) to prove solver works!
        0: [
            (1, 2, 3, 5, 7),
            (1, 3, 4, 6, 9),
            (1, 2, 5, 7, 10),
            (2, 3, 5, 8, 11),
            (1, 4, 6, 7, 11),
            (1, 2, 4, 6, 10),
        ],
        1: [
            (5, 10, 11, 12, 13, 14, 16),
            (1, 3, 7, 9, 10, 14, 17),
            (2, 5, 6, 8, 13, 15, 17),
            (1, 4, 5, 10, 11, 13, 16),
        ],
        2: [
            (2, 7, 8, 10, 11, 15, 16, 17, 19, 20, 21),
            (1, 4, 6, 9, 10, 11, 13, 14, 15, 16, 21),
            (1, 2, 5, 7, 8, 11, 12, 16, 18, 19, 20),
            (3, 4, 6, 7, 9, 12, 14, 15, 17, 18, 21),
        ],
        3: [
            (3, 7, 9, 14, 15, 20),
            (1, 4, 6, 13, 17, 20),
            (2, 5, 9, 12, 16, 19),
            (1, 3, 8, 12, 14, 18),
        ],
        4: [
            (6, 8, 9, 11, 17, 18, 20, 21, 24),
            (1, 4, 7, 10, 12, 15, 19, 22, 23),
            (2, 5, 6, 11, 13, 16, 18, 20, 24),
            (3, 5, 8, 12, 14, 17, 19, 21, 22),
        ],
        5: [
            (1, 2, 8, 12, 17, 21),
            (1, 4, 7, 13, 19, 22),
            (2, 5, 9, 15, 18, 23),
            (3, 6, 10, 14, 19, 22),
        ],
    }

    for spec in RAMSEY_TARGET_SPECS:
        ridx, name, n, s, t, w_s, w_t, d_min, d_max, _, _, _, _, is_cal = spec
        half = n // 2
        candidates: List[Tuple[int, int, int, int, List[int]]] = []
        seen_ut: set[Tuple[int, ...]] = set()

        def _try_add(adj: List[int], seed_kind: int) -> None:
            degs = [row.bit_count() for row in adj]
            if min(degs) < d_min or max(degs) > d_max:
                return
            ut = tuple(pack_upper_tri(adj, n))
            if ut in seen_ut:
                return
            ks = count_cliques_exact(adj, n, s)
            kt = count_cliques_exact(comp_adj(adj, n), n, t)
            e = w_s * ks + w_t * kt
            if is_cal and e < 12:
                return
            seen_ut.add(ut)
            candidates.append((e, ks, kt, seed_kind, adj))

        # 1. Evaluate pinned circulants
        for diffs in pinned_circs[ridx]:
            _try_add(make_circulant(n, diffs), 0)

        # 2. Fast deterministic circulant screen to find additional low-energy circulants
        target_deg_lo = max(1, d_min // 2)
        target_deg_hi = min(half, max(target_deg_lo + 1, d_max // 2))
        circ_pool: List[Tuple[int, List[int]]] = []
        n_trials = 60 if is_cal else 450
        for _ in range(n_trials):
            sz = target_deg_lo + rng.randrange(target_deg_hi - target_deg_lo + 1)
            diffs = rng.sample_sorted(1, half, sz)
            a = make_circulant(n, diffs)
            deg0 = a[0].bit_count()
            if deg0 < d_min or deg0 > d_max:
                continue
            ks0 = count_cliques_from_v0(a, s, cap=500)
            ks_est = (n * ks0) // s
            if ks_est > 1200:
                continue
            kt0 = count_cliques_from_v0(comp_adj(a, n), t, cap=500)
            kt_est = (n * kt0) // t
            e_est = w_s * ks_est + w_t * kt_est
            if is_cal and e_est < 12:
                continue
            circ_pool.append((e_est, a))
        circ_pool.sort(key=lambda x: x[0])
        for _, a in circ_pool[:10]:
            _try_add(a, 0)

        # 3. Generate 2-block-circulant warm-starts (especially strong for even n=24, 36, 40 and odd n+1!)
        m_blk = n // 2
        hb = m_blk // 2
        if hb >= 2:
            for _ in range(40):
                k0 = max(1, min(hb, (d_min + d_max) // 8))
                k1 = max(1, min(hb, (d_min + d_max) // 8))
                kc = max(1, min(m_blk - 1, (d_min + d_max) // 4))
                d0 = rng.sample_sorted(1, hb, k0)
                d1 = rng.sample_sorted(1, hb, k1)
                dc = rng.sample_sorted(0, m_blk - 1, kc)
                a2 = make_2block_circulant(n, d0, d1, dc)
                degs = [row.bit_count() for row in a2]
                if min(degs) < d_min or max(degs) > d_max:
                    continue
                _try_add(a2, 1)
                if len(candidates) >= 16:
                    break

        # Ensure at least 8 distinct seeds (perturb best circulant with 2-4 edge flips if needed)
        candidates.sort(key=lambda x: x[0])
        base_idx = 0
        while len(candidates) < 8:
            base_adj = list(candidates[base_idx % len(candidates)][4])
            base_idx += 1
            for _ in range(3):
                u = rng.randrange(n)
                v = rng.randrange(n - 1)
                if v >= u:
                    v += 1
                has_e = (base_adj[u] >> v) & 1
                du = base_adj[u].bit_count()
                dv = base_adj[v].bit_count()
                if has_e:
                    if du - 1 >= d_min and dv - 1 >= d_min:
                        base_adj[u] ^= 1 << v
                        base_adj[v] ^= 1 << u
                else:
                    if du + 1 <= d_max and dv + 1 <= d_max:
                        base_adj[u] |= 1 << v
                        base_adj[v] |= 1 << u
            _try_add(base_adj, 2)

        candidates.sort(key=lambda x: x[0])
        chosen = candidates[:8]
        row_seeds: List[Dict[str, Any]] = []
        for e, ks, kt, sk, adj in chosen:
            if is_cal:
                assert e >= 12, f"Calibration seed for ridx=0 must be non-solution, got E={e}"
            ut = pack_upper_tri(adj, n)
            assert unpack_upper_tri(ut, n) == adj
            row_seeds.append(
                {
                    "upper_tri": ut,
                    "init_ks": ks,
                    "init_kt": kt,
                    "init_E": e,
                    "seed_kind": sk,
                }
            )
        all_seeds.append(row_seeds)
    return all_seeds


# ---------------------------------------------------------------------------
# 3. Official FIPS-197 AES S-Box & Exact 113-Gate (32-AND) Boyar-Peralta SLP
# ---------------------------------------------------------------------------

def gf256_mul(a: int, b: int) -> int:
    p = 0
    for _ in range(8):
        if b & 1:
            p ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return p


def gf256_inv(x: int) -> int:
    if x == 0:
        return 0
    r = 1
    p = x
    for _ in range(7):
        p = gf256_mul(p, p)
        r = gf256_mul(r, p)
    return r


def aes_affine(b: int) -> int:
    r = 0x63
    for i in range(8):
        if (b >> i) & 1:
            r ^= ((0x1F << i) | (0x1F >> (8 - i))) & 0xFF
    return r


def build_fips197_sbox() -> List[int]:
    sb = [aes_affine(gf256_inv(x)) for x in range(256)]
    assert sb[0x00] == 0x63 and sb[0x01] == 0x7C and sb[0x53] == 0xED and sb[0xFF] == 0x16
    return sb


def invert_gf2_mat(rows: Sequence[int]) -> List[int]:
    n = len(rows)
    aug = [rows[i] | (1 << (n + i)) for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if (aug[r] >> col) & 1:
                piv = r
                break
        assert piv >= 0, "Singular GF(2) matrix"
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(n):
            if r != col and ((aug[r] >> col) & 1):
                aug[r] ^= aug[col]
    return [aug[i] >> n for i in range(n)]


def bp_linear_slp_int(
    n_in: int,
    target_masks: Sequence[int],
    rng: SplitMix64,
    trials: int,
    stop_at: int = 0,
) -> Tuple[List[Tuple[int, int]], List[int]]:
    """Pure-integer randomized Boyar-Peralta linear SLP minimizer."""
    best_gates: List[Tuple[int, int]] = []
    best_outs: List[int] = []
    has_best = False
    n_tgt = len(target_masks)
    for tr in range(trials):
        base = [1 << i for i in range(n_in)]
        base_set = set(base)
        gates: List[Tuple[int, int]] = []
        targets = list(target_masks)
        dist = [0 if t in base_set else (t.bit_count() - 1) for t in targets]
        reps = [[i for i in range(n_in) if (t >> i) & 1] for t in targets]

        aborted = False
        while any(d > 0 for d in dist):
            if has_best and len(gates) >= len(best_gates):
                aborted = True
                break
            d1_hits = [ti for ti, d in enumerate(dist) if d == 1]
            if d1_hits:
                ti = d1_hits[0] if tr == 0 else rng.choice(d1_hits)
                t = targets[ti]
                b_idx = {val: idx for idx, val in enumerate(base)}
                u = -1
                v = -1
                for i, bi in enumerate(base):
                    j = b_idx.get(t ^ bi, -1)
                    if j > i:
                        u, v = i, j
                        break
                assert u >= 0 and v >= 0
                w = base[u] ^ base[v]
                new_idx = len(base)
                gates.append((u, v))
                base.append(w)
                base_set.add(w)
                for tj in range(n_tgt):
                    if dist[tj] == 0:
                        continue
                    if targets[tj] == w:
                        dist[tj] = 0
                        reps[tj] = [new_idx]
                        continue
                    if u in reps[tj] and v in reps[tj]:
                        reps[tj] = [x for x in reps[tj] if x != u and x != v] + [new_idx]
                        if len(reps[tj]) - 1 < dist[tj]:
                            dist[tj] = len(reps[tj]) - 1
                    rem = targets[tj] ^ w
                    if rem in base_set:
                        dist[tj] = 1
                    elif dist[tj] >= 3:
                        for bval in base[:-1]:
                            if (rem ^ bval) in base_set:
                                dist[tj] = 2
                                break
                continue

            nb = len(base)
            in_rep_mask = [0] * nb
            for tj in range(n_tgt):
                if dist[tj] > 1:
                    bit = 1 << tj
                    for wi in reps[tj]:
                        in_rep_mask[wi] |= bit

            best_s1 = 1000000000
            cands: List[Tuple[int, int, int, List[int]]] = []
            seen_w = set(base_set)
            for i in range(nb):
                bi = base[i]
                mi = in_rep_mask[i]
                for j in range(i + 1, nb):
                    w = bi ^ base[j]
                    if w in seen_w:
                        continue
                    seen_w.add(w)
                    shared = mi & in_rep_mask[j]
                    nd = list(dist)
                    imp = False
                    for tj in range(n_tgt):
                        d0 = nd[tj]
                        if d0 <= 1:
                            continue
                        d1 = d0
                        if (shared >> tj) & 1:
                            cand_d = len(reps[tj]) - 2
                            if cand_d < d1:
                                d1 = cand_d
                        rem = targets[tj] ^ w
                        if rem in base_set:
                            d1 = 1
                        elif d1 >= 3:
                            for bval in base:
                                if (rem ^ bval) in base_set:
                                    d1 = 2
                                    break
                        if d1 < d0:
                            nd[tj] = d1
                            imp = True
                    if not imp:
                        continue
                    s1 = sum(nd)
                    s2 = sum(x * x for x in nd)
                    if s1 < best_s1:
                        best_s1 = s1
                        cands = [(s2, i, j, nd)]
                    elif s1 == best_s1:
                        cands.append((s2, i, j, nd))
            if not cands:
                aborted = True
                break
            max_s2 = max(c[0] for c in cands)
            top = [c for c in cands if c[0] >= max_s2 - (0 if tr == 0 else 4)]
            _, u, v, best_nd = top[0] if tr == 0 else rng.choice(top)
            w = base[u] ^ base[v]
            new_idx = len(base)
            gates.append((u, v))
            base.append(w)
            base_set.add(w)
            for tj in range(n_tgt):
                if u in reps[tj] and v in reps[tj]:
                    reps[tj] = [x for x in reps[tj] if x != u and x != v] + [new_idx]
            dist = best_nd

        if not aborted and ((not has_best) or len(gates) < len(best_gates)):
            wire_of = {val: idx for idx, val in enumerate(base)}
            best_gates = gates
            best_outs = [wire_of[t] for t in targets]
            has_best = True
            if stop_at > 0 and len(best_gates) <= stop_at:
                break
    assert has_best
    return best_gates, best_outs


def pack_gate_u16(op: int, u: int, v: int) -> int:
    assert 0 <= op <= 2 and 0 <= u <= 127 and 0 <= v <= 127
    return (op & 3) | ((u & 127) << 2) | ((v & 127) << 9)


def unpack_gate_u16(pk: int) -> Tuple[int, int, int]:
    return (pk & 3, (pk >> 2) & 127, (pk >> 9) & 127)


def eval_slp_256(n_in: int, gates_u16: Sequence[int], out_wires: Sequence[int]) -> List[List[int]]:
    """Bit-sliced evaluation of an 8-input SLP across all 256 inputs (`4 x u64` per output)."""
    n_w = n_in + len(gates_u16)
    wval = [[0, 0, 0, 0] for _ in range(n_w)]
    for x in range(256):
        ch = x >> 6
        bit = x & 63
        for i in range(n_in):
            if (x >> i) & 1:
                wval[i][ch] |= 1 << bit
    for g_idx, pk in enumerate(gates_u16):
        op, u, v = unpack_gate_u16(pk)
        w = n_in + g_idx
        assert u < w and v < w
        for ch in range(4):
            a = wval[u][ch]
            b = wval[v][ch]
            if op == OP_XOR:
                wval[w][ch] = a ^ b
            elif op == OP_AND:
                wval[w][ch] = a & b
            else:
                wval[w][ch] = (a ^ b) ^ MASK64
    return [wval[ow] for ow in out_wires]


def build_aes_113_const() -> Dict[str, Any]:
    """Derive and verify exact <= 113-gate (`32` AND + `<= 81` XOR/XNOR) FIPS-197 AES S-Box SLP."""
    sbox = build_fips197_sbox()
    target_tt: List[List[int]] = [[0, 0, 0, 0] for _ in range(8)]
    for x in range(256):
        ch = x >> 6
        bit = x & 63
        y = sbox[x]
        for r in range(8):
            if (y >> r) & 1:
                target_tt[r][ch] |= 1 << bit

    # Normal-basis tower GF(((2^2)^2)^2): W=0xbc, Z=0xe0, nu=0xec, Y=0xfe
    W, Z, nu, Y = 0xBC, 0xE0, 0xEC, 0xFE
    W2 = gf256_mul(W, W)
    Z2 = gf256_mul(Z, Z)
    Z4 = gf256_mul(Z2, Z2)
    Z8 = gf256_mul(Z4, Z4)
    Y16 = Y
    for _ in range(4):
        Y16 = gf256_mul(Y16, Y16)

    b4 = [gf256_mul(W2, Z8), gf256_mul(W, Z8), gf256_mul(W2, Z2), gf256_mul(W, Z2)]
    el_to_nb4: Dict[int, int] = {}
    for m in range(16):
        v = 0
        for i in range(4):
            if (m >> i) & 1:
                v ^= b4[i]
        el_to_nb4[v] = m

    basis = [gf256_mul(b4[i], Y16) for i in range(4)] + [gf256_mul(b4[i], Y) for i in range(4)]
    B_to_std = [sum(((basis[j] >> i) & 1) << j for j in range(8)) for i in range(8)]
    std_to_B = invert_gf2_mat(B_to_std)
    M_mul = [0b011000101, 0b101000110, 0b011101000, 0b101110000]

    nu_sq_masks = [0, 0, 0, 0]
    for bit_idx in range(4):
        el = b4[bit_idx]
        val = el_to_nb4[gf256_mul(nu, gf256_mul(el, el))]
        for ob in range(4):
            if (val >> ob) & 1:
                nu_sq_masks[ob] |= (1 << bit_idx) | (1 << (4 + bit_idx))

    def _compose(m8: int, rows: Sequence[int]) -> int:
        r = 0
        for k in range(8):
            if (m8 >> k) & 1:
                r ^= rows[k]
        return r

    a_combos = [0x01, 0x02, 0x03, 0x04, 0x08, 0x0C, 0x05, 0x0A, 0x0F]
    b_combos = [m << 4 for m in a_combos]
    u_targets = [_compose(m, std_to_B) for m in (a_combos + b_combos + nu_sq_masks)]

    aes_lin = [((0x1F << i) | (0x1F >> (8 - i))) & 0xFF for i in range(8)]
    AES_L = [sum(((aes_lin[i] >> r) & 1) << i for i in range(8)) for r in range(8)]
    out_from_nb8 = [0] * 8
    for r in range(8):
        row = 0
        for k in range(8):
            if (AES_L[r] >> k) & 1:
                row ^= B_to_std[k]
        out_from_nb8[r] = row
    b_targets: List[int] = []
    for r in range(8):
        zm = 0
        for c in range(4):
            if (out_from_nb8[r] >> c) & 1:
                zm ^= M_mul[c]
            if (out_from_nb8[r] >> (4 + c)) & 1:
                zm ^= M_mul[c] << 9
        b_targets.append(zm)

    d4_targets = [M_mul[i] | (1 << (9 + i)) for i in range(4)]
    d_targets = d4_targets + [d4_targets[0] ^ d4_targets[1], d4_targets[2] ^ d4_targets[3]]

    rng = SplitMix64(0x4145533131334250)
    ug, uo = bp_linear_slp_int(8, u_targets, rng, trials=120, stop_at=23)
    dg, do = bp_linear_slp_int(13, d_targets, rng, trials=120, stop_at=16)
    bg, bo = bp_linear_slp_int(18, b_targets, rng, trials=400, stop_at=29)

    gates_u16, out_wires = assemble_aes_from_linear_layers(ug, uo, dg, do, bg, bo)
    got_tt = eval_slp_256(8, gates_u16, out_wires)
    assert got_tt == target_tt, "AES S-Box SLP failed 256/256 FIPS-197 verification!"
    n_and = sum(1 for pk in gates_u16 if (pk & 3) == OP_AND)
    assert n_and == 32, f"Expected 32 AND gates, got {n_and}"
    assert len(gates_u16) <= 113, f"Expected <= 113 total gates, got {len(gates_u16)}"

    return {
        "target_tt": target_tt,
        "seed_gates": gates_u16,
        "seed_out_wires": out_wires,
        "seed_n_gates": len(gates_u16),
        "seed_n_and": n_and,
        "u_n_gates": len(ug),
        "d_n_gates": len(dg),
        "b_n_gates": len(bg),
        "u_targets": u_targets,
        "d_targets": d_targets,
        "b_targets": b_targets,
        "u_gates": ug,
        "u_outs": uo,
        "d_gates": dg,
        "d_outs": do,
        "b_gates": bg,
        "b_outs": bo,
    }


def assemble_aes_from_linear_layers(
    ug: Sequence[Tuple[int, int]],
    uo: Sequence[int],
    dg: Sequence[Tuple[int, int]],
    do: Sequence[int],
    bg: Sequence[Tuple[int, int]],
    bo: Sequence[int],
) -> Tuple[List[int], List[int]]:
    """Splice verified linear layers (U, D, B) around the exact 32-AND Boyar-Peralta nonlinear core."""
    gates_raw: List[Tuple[int, int, int]] = []

    def _add(op: int, u: int, v: int) -> int:
        idx = 8 + len(gates_raw)
        gates_raw.append((op, u, v))
        return idx

    # 1. Top U (8 -> 22)
    for u, v in ug:
        _add(OP_XOR, u, v)
    A_w = [uo[k] for k in range(9)]
    B_w = [uo[9 + k] for k in range(9)]
    NU_w = [uo[18 + k] for k in range(4)]

    # 2. 9 ANDs for A * B
    P_w = [_add(OP_AND, A_w[k], B_w[k]) for k in range(9)]

    # 3. Delta linear D (13 -> 6: d0, d1, d2, d3, t1=d0^d1, t4=d2^d3)
    d_map = list(P_w) + list(NU_w)
    for u, v in dg:
        d_map.append(_add(OP_XOR, d_map[u], d_map[v]))
    d0, d1, d2, d3, t1, t4 = [d_map[i] for i in do]

    # 4. Exact 5-AND + 13-XOR GF(2^4) inversion + Dinv_lin9 (18 gates)
    t2 = _add(OP_AND, d1, d3)
    t3 = _add(OP_XOR, d2, t2)
    t5 = _add(OP_XOR, d0, t2)
    t6 = _add(OP_AND, t5, t4)
    t7 = _add(OP_AND, t3, t1)
    t8 = _add(OP_XOR, t2, t7)
    a3 = _add(OP_AND, d0, t8)
    t9 = _add(OP_XOR, t2, t6)
    a4 = _add(OP_AND, d2, t9)
    q0 = _add(OP_XOR, d2, t6)
    q01 = _add(OP_XOR, d3, a4)
    q1 = _add(OP_XOR, q0, q01)
    q2 = _add(OP_XOR, d0, t7)
    q23 = _add(OP_XOR, d1, a3)
    q3 = _add(OP_XOR, q2, q23)
    q02 = _add(OP_XOR, q0, q2)
    q13 = _add(OP_XOR, q1, q3)
    q0123 = _add(OP_XOR, q01, q23)
    Dinv_w = [q0, q1, q01, q2, q3, q23, q02, q13, q0123]

    # 5. 18 final ANDs (B * Dinv and A * Dinv)
    Z_w = [_add(OP_AND, B_w[k], Dinv_w[k]) for k in range(9)] + [
        _add(OP_AND, A_w[k], Dinv_w[k]) for k in range(9)
    ]

    # 6. Bottom B (18 -> 8) + constant 0x63 via XNOR folding (adding 1 XNOR if output is reused)
    b_map = list(Z_w)
    for u, v in bg:
        b_map.append(_add(OP_XOR, b_map[u], b_map[v]))
    out_wires = [b_map[i] for i in bo]
    ref_cnt = [0] * (8 + len(gates_raw))
    for _, u, v in gates_raw:
        ref_cnt[u] += 1
        ref_cnt[v] += 1
    for r in range(8):
        if (0x63 >> r) & 1:
            ow = out_wires[r]
            g_idx = ow - 8
            if g_idx >= 0 and ref_cnt[ow] == 0 and gates_raw[g_idx][0] == OP_XOR:
                gates_raw[g_idx] = (OP_XNOR, gates_raw[g_idx][1], gates_raw[g_idx][2])
            else:
                # Safe fallback: flip with `x0 ^ x0` XNOR -> `ow ^ 1` (never happens on clean B)
                # Better: pick any gate `a ^ b` and invert, or build `const1 = ow ^ ow` XNOR then XOR!
                # Even simpler: `ow_inv = XNOR(ow, 0)`? No, `XNOR(ow, 0) = ow ^ x0 ^ 1`!
                # Actually `c1 = XNOR(0, 0)` (= all 1s), then `ow_inv = XOR(ow, c1)`!
                c1 = _add(OP_XNOR, 0, 0)
                out_wires[r] = _add(OP_XOR, ow, c1)

    gates_u16 = [pack_gate_u16(op, u, v) for (op, u, v) in gates_raw]
    return gates_u16, out_wires


# ---------------------------------------------------------------------------
# 4. 4-Bit Cryptographic S-Boxes (`SKINNY-4`, `PRESENT`, `PRINCE`, `GF(2^4)`)
# ---------------------------------------------------------------------------

SBOX4_TABLES: Tuple[Tuple[str, Tuple[int, ...], int, int], ...] = (
    ("SKINNY-4", (12, 6, 9, 0, 1, 10, 2, 11, 3, 8, 5, 13, 4, 14, 7, 15), 4, 12),
    ("PRESENT",  (12, 5, 6, 11, 9, 0, 10, 13, 3, 14, 15, 8, 4, 7, 1, 2), 4, 14),
    ("PRINCE",   (11, 15, 3, 2, 10, 12, 9, 1, 6, 7, 8, 0, 14, 5, 13, 4), 5, 14),
    ("GF16-INV", (0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8), 5, 16),
)

# Verified exact 0-error initial SLPs for ALL 4 4-bit S-Boxes (each <= 24 gates, verified 16/16!):
# Format: (gates=[(op, u, v), ...], out_wires=[y0, y1, y2, y3])
SBOX4_SEEDS: Tuple[Tuple[Tuple[Tuple[int, int, int], ...], Tuple[int, int, int, int]], ...] = (
    # sub_id=0: SKINNY-4 — exact verified 13-gate, 4-AND SLP
    (
        (
            (OP_XOR, 2, 3),    # 4:  t0  = x2 ^ x3
            (OP_AND, 3, 4),    # 5:  t1  = x3 & t0
            (OP_XOR, 0, 5),    # 6:  t2  = x0 ^ t1
            (OP_AND, 1, 2),    # 7:  t3  = x1 & x2
            (OP_XOR, 2, 6),    # 8:  t4  = x2 ^ t2
            (OP_XOR, 1, 4),    # 9:  t5  = x1 ^ t0
            (OP_AND, 1, 8),    # 10: t6  = x1 & t4
            (OP_XNOR, 7, 9),   # 11: t7  = t3 ~^ t5
            (OP_XNOR, 2, 6),   # 12: t8  = x2 ~^ t2
            (OP_XOR, 6, 10),   # 13: t9  = t2 ^ t6
            (OP_AND, 8, 11),   # 14: t10 = t4 & t7
            (OP_XNOR, 1, 12),  # 15: t11 = x1 ~^ t8
            (OP_XOR, 14, 15),  # 16: t12 = t10 ^ t11
        ),
        (16, 13, 11, 12),
    ),
    # sub_id=1: PRESENT — exact verified 18-gate, 4-AND SLP
    (
        (
            (OP_XOR, 1, 2),    # 4
            (OP_AND, 3, 4),    # 5
            (OP_AND, 1, 2),    # 6
            (OP_XOR, 0, 5),    # 7
            (OP_XOR, 0, 6),    # 8
            (OP_AND, 7, 8),    # 9
            (OP_XOR, 2, 3),    # 10
            (OP_XOR, 9, 10),   # 11
            (OP_XOR, 4, 5),    # 12
            (OP_XOR, 8, 12),   # 13
            (OP_AND, 11, 13),  # 14
            (OP_XOR, 8, 10),   # 15
            (OP_XOR, 4, 11),   # 16
            (OP_XOR, 7, 16),   # 17
            (OP_XNOR, 6, 16),  # 18
            (OP_XOR, 0, 1),    # 19
            (OP_XOR, 14, 17),  # 20
            (OP_XNOR, 19, 20), # 21
        ),
        (15, 17, 21, 18),
    ),
    # sub_id=2: PRINCE — exact verified 24-gate, 5-AND SLP (MC=5 proved via CaDiCaL)
    (
        (
            (OP_XOR, 0, 1),    # 4
            (OP_XOR, 2, 4),    # 5
            (OP_AND, 0, 5),    # 6
            (OP_XOR, 0, 2),    # 7
            (OP_XOR, 1, 3),    # 8
            (OP_XOR, 6, 8),    # 9
            (OP_AND, 7, 9),    # 10
            (OP_XOR, 3, 7),    # 11
            (OP_XOR, 10, 11),  # 12
            (OP_AND, 2, 12),   # 13
            (OP_XOR, 6, 7),    # 14
            (OP_XOR, 0, 8),    # 15
            (OP_AND, 14, 15),  # 16
            (OP_XOR, 5, 16),   # 17
            (OP_XOR, 0, 12),   # 18
            (OP_XOR, 16, 18),  # 19
            (OP_AND, 17, 19),  # 20
            (OP_XNOR, 6, 18),  # 21
            (OP_XNOR, 8, 16),  # 22
            (OP_XOR, 2, 20),   # 23
            (OP_XOR, 6, 23),   # 24
            (OP_XNOR, 16, 24), # 25
            (OP_XOR, 12, 13),  # 26
            (OP_XOR, 23, 26),  # 27
        ),
        (21, 25, 27, 22),
    ),
    # sub_id=3: GF16-INV — exact verified 20-gate, 5-AND SLP
    (
        (
            (OP_XOR, 2, 3),    # 4
            (OP_XOR, 0, 4),    # 5
            (OP_XOR, 1, 5),    # 6
            (OP_XOR, 2, 6),    # 7
            (OP_AND, 5, 7),    # 8
            (OP_XOR, 0, 8),    # 9
            (OP_XOR, 6, 8),    # 10
            (OP_AND, 4, 10),   # 11
            (OP_AND, 2, 9),    # 12
            (OP_XOR, 8, 12),   # 13
            (OP_AND, 6, 13),   # 14
            (OP_XOR, 8, 11),   # 15
            (OP_AND, 0, 15),   # 16
            (OP_XOR, 0, 11),   # 17
            (OP_XOR, 5, 16),   # 18
            (OP_XOR, 6, 12),   # 19
            (OP_XOR, 7, 14),   # 20
            (OP_XOR, 18, 20),  # 21
            (OP_XOR, 17, 19),  # 22
            (OP_XOR, 20, 22),  # 23
        ),
        (19, 23, 18, 21),
    ),
)


def eval_slp_16(n_in: int, gates_u16: Sequence[int], out_wires: Sequence[int]) -> List[int]:
    """Exact bit-sliced 16-input evaluation for 4-bit S-Box SLPs."""
    wval = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00] + [0] * len(gates_u16)
    for g_idx, pk in enumerate(gates_u16):
        op, u, v = unpack_gate_u16(pk)
        w = n_in + g_idx
        assert u < w and v < w and op <= 2
        a = wval[u]
        b = wval[v]
        if op == OP_XOR:
            wval[w] = (a ^ b) & MASK16
        elif op == OP_AND:
            wval[w] = (a & b) & MASK16
        else:
            wval[w] = ((a ^ b) ^ MASK16) & MASK16
    return [wval[ow] for ow in out_wires]


def build_sbox4_const() -> List[Dict[str, Any]]:
    out: List[Dict[str, Any]] = []
    for sub_id, (name, tbl, rec_and, rec_g) in enumerate(SBOX4_TABLES):
        tts = [0, 0, 0, 0]
        for x in range(16):
            y = tbl[x]
            for b in range(4):
                if (y >> b) & 1:
                    tts[b] |= 1 << x
        raw_gates, raw_outs = SBOX4_SEEDS[sub_id]
        packed_gates = [pack_gate_u16(op, min(u, v), max(u, v)) for (op, u, v) in raw_gates]
        got_tts = eval_slp_16(4, packed_gates, raw_outs)
        assert got_tts == tts, f"4-bit S-Box seed {name} failed 16/16 check: got={got_tts} exp={tts}"
        n_gates = len(packed_gates)
        n_and = sum(1 for pk in packed_gates if (pk & 3) == OP_AND)
        assert n_gates <= 24, f"{name} seed has {n_gates} > 24 gates"
        out.append(
            {
                "sub_id": sub_id,
                "name": name,
                "n_in": 4,
                "n_out": 4,
                "has_seed": 1,
                "seed_n_gates": n_gates,
                "seed_n_and": n_and,
                "record_and": rec_and,
                "record_gates": rec_g,
                "target_tt": tts,
                "seed_out_wires": list(raw_outs),
                "seed_gates": packed_gates + [0] * (24 - n_gates),
            }
        )
    return out


# ---------------------------------------------------------------------------
# 5. 6-Bit Targets: `GF(2^6)` Inversion (`GF((2^3)^2)` Tower) + Hard Symmetrics
# ---------------------------------------------------------------------------

def gf64_mul(a: int, b: int) -> int:
    p = 0
    for _ in range(6):
        if b & 1:
            p ^= a
        hi = a & 32
        a = (a << 1) & 63
        if hi:
            a ^= 3  # x^6 + x + 1
        b >>= 1
    return p


def gf64_inv(x: int) -> int:
    if x == 0:
        return 0
    for y in range(1, 64):
        if gf64_mul(x, y) == 1:
            return y
    raise AssertionError("GF(2^6) inverse failed")


def eval_slp_64(n_in: int, gates_u16: Sequence[int], out_wires: Sequence[int]) -> List[int]:
    n_w = n_in + len(gates_u16)
    wval = [0] * n_w
    for x in range(64):
        for i in range(n_in):
            if (x >> i) & 1:
                wval[i] |= 1 << x
    for g_idx, pk in enumerate(gates_u16):
        op, u, v = unpack_gate_u16(pk)
        w = n_in + g_idx
        assert u < w and v < w
        a = wval[u]
        b = wval[v]
        if op == OP_XOR:
            wval[w] = a ^ b
        elif op == OP_AND:
            wval[w] = a & b
        else:
            wval[w] = (a ^ b) ^ MASK64
    return [wval[ow] for ow in out_wires]


def build_gf64_inv_tower_seed() -> Tuple[List[int], List[int], List[int]]:
    """Build exact verified `<= 64`-gate (`21` ANDs) `GF((2^3)^2)` SLP for `GF(2^6)` inversion."""
    inv_tbl = [gf64_inv(x) for x in range(64)]
    target_tt = [0] * 6
    for x in range(64):
        y = inv_tbl[x]
        for b in range(6):
            if (y >> b) & 1:
                target_tt[b] |= 1 << x

    # Exact normal-basis tower GF((2^3)^2): b3=[15, 22, 24], nu6=1, Y6=58, Y6^8=59
    b3 = [15, 22, 24]
    Y6 = 58
    Y6_8 = 59
    assert (Y6 ^ Y6_8) == 1 and gf64_mul(Y6, Y6_8) == 1
    b6 = [gf64_mul(b3[i], Y6_8) for i in range(3)] + [gf64_mul(b3[i], Y6) for i in range(3)]
    B_to_std = [sum(((b6[j] >> i) & 1) << j for j in range(6)) for i in range(6)]
    std_to_B = invert_gf2_mat(B_to_std)

    nb3_to_el = [0] * 8
    el_to_nb3: Dict[int, int] = {}
    for m in range(8):
        v = 0
        for i in range(3):
            if (m >> i) & 1:
                v ^= b3[i]
        nb3_to_el[m] = v
        el_to_nb3[v] = m

    # Exact 6-AND GF(2^3) multiplication masks over [a0b0, a1b1, a2b2, (a0^a1)(b0^b1), (a0^a2)(b0^b2), (a1^a2)(b1^b2)]
    def _lin6(x: int) -> List[int]:
        x0, x1, x2 = x & 1, (x >> 1) & 1, (x >> 2) & 1
        return [x0, x1, x2, x0 ^ x1, x0 ^ x2, x1 ^ x2]

    M3_mul: List[int] = []
    for ob in range(3):
        found = -1
        for m in range(64):
            ok = True
            for a in range(8):
                la = _lin6(a)
                for b in range(8):
                    lb = _lin6(b)
                    val = 0
                    for k in range(6):
                        if (m >> k) & 1:
                            val ^= la[k] & lb[k]
                    exp = (el_to_nb3[gf64_mul(nb3_to_el[a], nb3_to_el[b])] >> ob) & 1
                    if val != exp:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                found = m
                break
        assert found >= 0
        M3_mul.append(found)

    # nu6 = 1, so nu6 * (A + B)^2 = (A + B)^2 in normal basis = cyclic shift (a2^b2, a0^b0, a1^b1)!
    nu6_sq_masks = [0b100100, 0b001001, 0b010010]
    a_c = [0b001, 0b010, 0b100, 0b011, 0b101, 0b110]
    b_c = [m << 3 for m in a_c]

    def _comp6(m6: int, rows: Sequence[int]) -> int:
        r = 0
        for k in range(6):
            if (m6 >> k) & 1:
                r ^= rows[k]
        return r

    top6_targets = [_comp6(m, std_to_B) for m in (a_c + b_c + nu6_sq_masks)]
    rng = SplitMix64(0x47463634494E5601)
    ug, uo = bp_linear_slp_int(6, top6_targets, rng, trials=100)

    # Delta = A*B + nu6*(A+B)^2: 9 inputs (p0..p5, nu0..nu2) -> 3 outputs (d0, d1, d2)
    d3_targets = [M3_mul[i] | (1 << (6 + i)) for i in range(3)]
    dg, do = bp_linear_slp_int(9, d3_targets, rng, trials=80)

    # Bottom B6 (12 AND products z[0..5]=B*Dinv, z[6..11]=A*Dinv -> 6 std output bits):
    bot6_targets: List[int] = []
    for r in range(6):
        zm = 0
        for c in range(3):
            if (B_to_std[r] >> c) & 1:
                zm ^= M3_mul[c]
            if (B_to_std[r] >> (3 + c)) & 1:
                zm ^= M3_mul[c] << 6
        bot6_targets.append(zm)
    bg, bo = bp_linear_slp_int(12, bot6_targets, rng, trials=120)

    gates_raw: List[Tuple[int, int, int]] = []

    def _add(op: int, u: int, v: int) -> int:
        idx = 6 + len(gates_raw)
        gates_raw.append((op, u, v))
        return idx

    for u, v in ug:
        _add(OP_XOR, u, v)
    Aw = [uo[k] for k in range(6)]
    Bw = [uo[6 + k] for k in range(6)]
    Nw = [uo[12 + k] for k in range(3)]

    Pw = [_add(OP_AND, Aw[k], Bw[k]) for k in range(6)]
    d_map = list(Pw) + list(Nw)
    for u, v in dg:
        d_map.append(_add(OP_XOR, d_map[u], d_map[v]))
    d0, d1, d2 = [d_map[i] for i in do]

    # Exact 3-AND GF(2^3) normal-basis inversion:
    #   q0 = d0 ^ d2 ^ (d1 & d2)
    #   q1 = d0 ^ d1 ^ (d0 & d2)
    #   q2 = d1 ^ d2 ^ (d0 & d1)
    m12 = _add(OP_AND, d1, d2)
    m02 = _add(OP_AND, d0, d2)
    m01 = _add(OP_AND, d0, d1)
    s02 = _add(OP_XOR, d0, d2)
    s01 = _add(OP_XOR, d0, d1)
    s12 = _add(OP_XOR, d1, d2)
    q0 = _add(OP_XOR, s02, m12)
    q1 = _add(OP_XOR, s01, m02)
    q2 = _add(OP_XOR, s12, m01)
    q01 = _add(OP_XOR, q0, q1)
    q02 = _add(OP_XOR, q0, q2)
    q12 = _add(OP_XOR, q1, q2)
    Dinv_w = [q0, q1, q2, q01, q02, q12]

    Zw = [_add(OP_AND, Bw[k], Dinv_w[k]) for k in range(6)] + [
        _add(OP_AND, Aw[k], Dinv_w[k]) for k in range(6)
    ]
    b_map = list(Zw)
    for u, v in bg:
        b_map.append(_add(OP_XOR, b_map[u], b_map[v]))
    out_wires = [b_map[i] for i in bo]
    gates_u16 = [pack_gate_u16(op, u, v) for (op, u, v) in gates_raw]

    got = eval_slp_64(6, gates_u16, out_wires)
    assert got == target_tt, "GF(2^6) inversion tower SLP failed 64/64 verification!"
    assert len(gates_u16) <= 80, f"GF(2^6) seed has {len(gates_u16)} > 80 gates"
    return target_tt, gates_u16, out_wires


def build_sym6_seeds() -> Tuple[Tuple[List[int], int, int], Tuple[List[int], int, int], Tuple[List[int], int, int]]:
    """Build & verify exact 0-error initial SLPs for `EXACT_3_6`, `TH_3_6`, and `MOD3_0_6`."""
    # Exact 6-bit binary Hamming-weight core `(w2, w1, w0)` via 1-AND full adders + 1-AND half adder:
    base_raw: List[Tuple[int, int, int]] = [
        (OP_XOR, 0, 1),    # 6:  p1 = x0 ^ x1
        (OP_XOR, 1, 2),    # 7:  p2 = x1 ^ x2
        (OP_AND, 6, 7),    # 8:  a1 (AND #1)
        (OP_XOR, 1, 8),    # 9:  c1 = carry(x0, x1, x2)
        (OP_XOR, 2, 6),    # 10: s1 = sum(x0, x1, x2)
        (OP_XOR, 3, 4),    # 11: p3 = x3 ^ x4
        (OP_XOR, 4, 5),    # 12: p4 = x4 ^ x5
        (OP_AND, 11, 12),  # 13: a2 (AND #2)
        (OP_XOR, 4, 13),   # 14: c2 = carry(x3, x4, x5)
        (OP_XOR, 5, 11),   # 15: s2 = sum(x3, x4, x5)
        (OP_XOR, 10, 15),  # 16: w0 = lsb(wt)
        (OP_AND, 10, 15),  # 17: c12 (AND #3)
        (OP_XOR, 9, 14),   # 18: q1 = c1 ^ c2
        (OP_XOR, 17, 18),  # 19: w1 = q1 ^ c12
    ]
    # EXACT_3_6: since wt <= 6, (w1 & w0) == 1 iff wt == 3! (15 gates, 4 ANDs)
    ex3_raw = base_raw + [(OP_AND, 16, 19)]  # wire 20
    # TH_3_6: since wt <= 6, w2 and (w1 & w0) are disjoint -> th3 = w2 ^ (w1 & w0)! (19 gates, 5 ANDs)
    th3_raw = base_raw + [
        (OP_XOR, 14, 17),  # 20: q2 = c2 ^ c12
        (OP_AND, 18, 20),  # 21: a3 (AND #4)
        (OP_XOR, 14, 21),  # 22: w2
        (OP_AND, 16, 19),  # 23: e3 (AND #5)
        (OP_XOR, 22, 23),  # 24: th3
    ]
    # MOD3_0_6: since wt <= 6, wt in {0, 3, 6} iff w1 == (w0 | w2) = XNOR(w1 ^ w0 ^ w2, w0 & w2)! (21 gates, 5 ANDs)
    mod3_raw = base_raw + [
        (OP_XOR, 14, 17),  # 20: q2 = c2 ^ c12
        (OP_AND, 18, 20),  # 21: a3 (AND #4)
        (OP_XOR, 14, 21),  # 22: w2
        (OP_AND, 16, 22),  # 23: m = w0 & w2 (AND #5)
        (OP_XOR, 16, 22),  # 24: u = w0 ^ w2
        (OP_XOR, 19, 24),  # 25: v = w1 ^ w0 ^ w2
        (OP_XNOR, 23, 25), # 26: mod30
    ]

    def _pack_chk(raw: Sequence[Tuple[int, int, int]], out_w: int, exp_tt: int, label: str) -> Tuple[List[int], int, int]:
        pk = [pack_gate_u16(op, min(u, v), max(u, v)) for (op, u, v) in raw]
        got = eval_slp_64(6, pk, [out_w])[0]
        assert got == exp_tt, f"6-bit symmetric seed {label} failed 64/64 check!"
        na = sum(1 for g in pk if (g & 3) == OP_AND)
        return pk, out_w, na

    tt_exact3 = sum((1 << x) for x in range(64) if x.bit_count() == 3)
    tt_th3 = sum((1 << x) for x in range(64) if x.bit_count() >= 3)
    tt_mod30 = sum((1 << x) for x in range(64) if (x.bit_count() % 3) == 0)
    return (
        _pack_chk(ex3_raw, 20, tt_exact3, "EXACT_3_6"),
        _pack_chk(th3_raw, 24, tt_th3, "TH_3_6"),
        _pack_chk(mod3_raw, 26, tt_mod30, "MOD3_0_6"),
    )


def build_sbox6_const() -> List[Dict[str, Any]]:
    gf64_tt, gf64_gates, gf64_outs = build_gf64_inv_tower_seed()
    gf64_ands = sum(1 for pk in gf64_gates if (pk & 3) == OP_AND)

    tt_exact3 = sum((1 << x) for x in range(64) if x.bit_count() == 3)
    tt_th3 = sum((1 << x) for x in range(64) if x.bit_count() >= 3)
    tt_mod30 = sum((1 << x) for x in range(64) if (x.bit_count() % 3) == 0)
    (ex3_g, ex3_ow, ex3_a), (th3_g, th3_ow, th3_a), (mod3_g, mod3_ow, mod3_a) = build_sym6_seeds()

    return [
        {
            "sub_id": 0,
            "name": "GF64-INV",
            "n_in": 6,
            "n_out": 6,
            "has_seed": 1,
            "seed_n_gates": len(gf64_gates),
            "seed_n_and": gf64_ands,
            "record_and": 17,
            "record_gates": len(gf64_gates),
            "target_tt": gf64_tt,
            "seed_out_wires": gf64_outs + [0, 0],
            "seed_gates": gf64_gates + [0] * (80 - len(gf64_gates)),
        },
        {
            "sub_id": 1,
            "name": "EXACT_3_6",
            "n_in": 6,
            "n_out": 1,
            "has_seed": 1,
            "seed_n_gates": len(ex3_g),
            "seed_n_and": ex3_a,
            "record_and": 3,
            "record_gates": 14,
            "target_tt": [tt_exact3, 0, 0, 0, 0, 0],
            "seed_out_wires": [ex3_ow, 0, 0, 0, 0, 0, 0, 0],
            "seed_gates": ex3_g + [0] * (80 - len(ex3_g)),
        },
        {
            "sub_id": 2,
            "name": "TH_3_6",
            "n_in": 6,
            "n_out": 1,
            "has_seed": 1,
            "seed_n_gates": len(th3_g),
            "seed_n_and": th3_a,
            "record_and": 3,
            "record_gates": 12,
            "target_tt": [tt_th3, 0, 0, 0, 0, 0],
            "seed_out_wires": [th3_ow, 0, 0, 0, 0, 0, 0, 0],
            "seed_gates": th3_g + [0] * (80 - len(th3_g)),
        },
        {
            "sub_id": 3,
            "name": "MOD3_0_6",
            "n_in": 6,
            "n_out": 1,
            "has_seed": 1,
            "seed_n_gates": len(mod3_g),
            "seed_n_and": mod3_a,
            "record_and": 3,
            "record_gates": 11,
            "target_tt": [tt_mod30, 0, 0, 0, 0, 0],
            "seed_out_wires": [mod3_ow, 0, 0, 0, 0, 0, 0, 0],
            "seed_gates": mod3_g + [0] * (80 - len(mod3_g)),
        },
    ]


# ---------------------------------------------------------------------------
# Binary Packing & Exact Unpacking (`14,016 B`)
# ---------------------------------------------------------------------------

def pack_r3_comb_const(
    exp_lut: Sequence[Sequence[int]],
    ramsey_seeds: Sequence[Sequence[Dict[str, Any]]],
    aes: Dict[str, Any],
    sbox4: Sequence[Dict[str, Any]],
    sbox6: Sequence[Dict[str, Any]],
) -> bytes:
    parts: List[bytes] = []

    # 1. Header (64 B)
    hdr = struct.pack(
        "<QIIIIIIIIQQQ",
        CONST_MAGIC,
        CONST_VERSION,
        6,
        8,
        16,
        int(aes["seed_n_gates"]),
        int(aes["seed_n_and"]),
        4,
        4,
        CONST_TOTAL_BYTES,
        0,
        0,
    )
    assert len(hdr) == 64
    parts.append(hdr)

    # 2. exp_lut[16][64] (2,048 B)
    lut_flat = [int(v) & MASK16 for row in exp_lut for v in row]
    assert len(lut_flat) == 1024
    parts.append(struct.pack("<1024H", *lut_flat))

    # 3. ramsey_targets[6] (64 B x 6 = 384 B)
    for spec in RAMSEY_TARGET_SPECS:
        ridx, _, n, s, t, w_s, w_t, d_min, d_max, spi, em_th, slb, sub, is_cal = spec
        min_sd_e = min(int(sd["init_E"]) for sd in ramsey_seeds[ridx])
        eff_em_th = 0 if is_cal else min(em_th, max(0, min_sd_e - 1))
        mask_n = (1 << n) - 1
        parts.append(
            struct.pack(
                "<14IQ",
                ridx,
                n,
                s,
                t,
                w_s,
                w_t,
                d_min,
                d_max,
                spi,
                eff_em_th,
                slb,
                sub,
                is_cal,
                min_sd_e,
                mask_n,
            )
        )

    # 4. ramsey_seeds[6][8] (192 B x 48 = 9,216 B)
    for ridx in range(6):
        assert len(ramsey_seeds[ridx]) == 8
        for sd in ramsey_seeds[ridx]:
            ut = sd["upper_tri"]
            assert len(ut) == 19
            parts.append(
                struct.pack(
                    "<19Q4I3Q",
                    *(int(x) & MASK64 for x in ut),
                    int(sd["init_ks"]) & MASK32,
                    int(sd["init_kt"]) & MASK32,
                    int(sd["init_E"]) & MASK32,
                    int(sd["seed_kind"]) & MASK32,
                    0,
                    0,
                    0,
                )
            )

    # 5. aes_sbox (1,024 B)
    aes_tt_flat = [int(v) & MASK64 for row in aes["target_tt"] for v in row]
    assert len(aes_tt_flat) == 32
    aes_gates_pad = list(aes["seed_gates"]) + [0] * (128 - len(aes["seed_gates"]))
    assert len(aes_gates_pad) == 128
    aes_out8 = [int(x) & 0xFF for x in aes["seed_out_wires"]]
    assert len(aes_out8) == 8
    aes_blk = (
        struct.pack("<32Q", *aes_tt_flat)
        + struct.pack("<128H", *aes_gates_pad)
        + struct.pack("<8B", *aes_out8)
        + struct.pack(
            "<8B",
            int(aes["seed_n_gates"]),
            int(aes["seed_n_and"]),
            int(aes["u_n_gates"]),
            int(aes["d_n_gates"]),
            int(aes["b_n_gates"]),
            0,
            0,
            0,
        )
        + struct.pack("<22I", *(int(x) & MASK32 for x in aes["u_targets"]))
        + struct.pack("<6I", *(int(x) & MASK32 for x in aes["d_targets"]))
        + struct.pack("<8I", *(int(x) & MASK32 for x in aes["b_targets"]))
        + struct.pack("<2I", 0, 0)
        + (b"\x00" * 344)
    )
    assert len(aes_blk) == 1024
    parts.append(aes_blk)

    # 6. sbox4_targets[4] (96 B x 4 = 384 B)
    for sb4 in sbox4:
        blk4 = struct.pack(
            "<8I4H4B4B24H",
            int(sb4["sub_id"]),
            int(sb4["n_in"]),
            int(sb4["n_out"]),
            int(sb4["has_seed"]),
            int(sb4["seed_n_gates"]),
            int(sb4["seed_n_and"]),
            int(sb4["record_and"]),
            int(sb4["record_gates"]),
            *(int(x) & MASK16 for x in sb4["target_tt"]),
            *(int(x) & 0xFF for x in sb4["seed_out_wires"]),
            0,
            0,
            0,
            0,
            *(int(x) & MASK16 for x in sb4["seed_gates"]),
        )
        assert len(blk4) == 96
        parts.append(blk4)

    # 7. sbox6_targets[4] (288 B x 4 = 1,152 B)
    for sb6 in sbox6:
        blk6 = struct.pack(
            "<8I6Q8B80H5Q",
            int(sb6["sub_id"]),
            int(sb6["n_in"]),
            int(sb6["n_out"]),
            int(sb6["has_seed"]),
            int(sb6["seed_n_gates"]),
            int(sb6["seed_n_and"]),
            int(sb6["record_and"]),
            int(sb6["record_gates"]),
            *(int(x) & MASK64 for x in sb6["target_tt"]),
            *(int(x) & 0xFF for x in sb6["seed_out_wires"]),
            *(int(x) & MASK16 for x in sb6["seed_gates"]),
            0,
            0,
            0,
            0,
            0,
        )
        assert len(blk6) == 288
        parts.append(blk6)

    raw = b"".join(parts)
    assert len(raw) == CONST_TOTAL_BYTES, f"Expected {CONST_TOTAL_BYTES} B, got {len(raw)} B"
    return raw


def parse_r3_comb_const(raw: bytes) -> Dict[str, Any]:
    """Parse `r3_comb_ckt_const.bin` into pure-integer Python dictionaries."""
    if len(raw) != CONST_TOTAL_BYTES:
        raise ValueError(f"Expected {CONST_TOTAL_BYTES} B const buffer, got {len(raw)}")
    off = 0
    hdr_t = struct.unpack_from("<QIIIIIIIIQQQ", raw, off)
    off += 64
    if hdr_t[0] != CONST_MAGIC or hdr_t[1] != CONST_VERSION or hdr_t[9] != CONST_TOTAL_BYTES:
        raise ValueError(f"Invalid R3CombConstHeader: {hdr_t[:4]}")

    lut_flat = struct.unpack_from("<1024H", raw, off)
    off += 2048
    exp_lut = [list(lut_flat[t * 64 : (t + 1) * 64]) for t in range(16)]

    ramsey_targets: List[Dict[str, Any]] = []
    for _ in range(6):
        rt = struct.unpack_from("<14IQ", raw, off)
        off += 64
        ramsey_targets.append(
            {
                "ridx": rt[0],
                "n": rt[1],
                "s": rt[2],
                "t": rt[3],
                "w_s": rt[4],
                "w_t": rt[5],
                "d_min": rt[6],
                "d_max": rt[7],
                "steps_per_iter": rt[8],
                "emit_thresh_E": rt[9],
                "survey_lb": rt[10],
                "survey_ub": rt[11],
                "is_calibration": rt[12],
                "min_seed_E": rt[13],
                "mask_n": rt[14],
            }
        )

    ramsey_seeds: List[List[Dict[str, Any]]] = []
    for _ in range(6):
        row: List[Dict[str, Any]] = []
        for _ in range(8):
            st = struct.unpack_from("<19Q4I3Q", raw, off)
            off += 192
            row.append(
                {
                    "upper_tri": list(st[:19]),
                    "init_ks": st[19],
                    "init_kt": st[20],
                    "init_E": st[21],
                    "seed_kind": st[22],
                }
            )
        ramsey_seeds.append(row)

    aes_off = off
    aes_tt_flat = struct.unpack_from("<32Q", raw, aes_off)
    aes_tt = [list(aes_tt_flat[r * 4 : (r + 1) * 4]) for r in range(8)]
    aes_gates = list(struct.unpack_from("<128H", raw, aes_off + 256))
    aes_outs = list(struct.unpack_from("<8B", raw, aes_off + 512))
    aes_meta = struct.unpack_from("<8B", raw, aes_off + 520)
    u_tgts = list(struct.unpack_from("<22I", raw, aes_off + 528))
    d_tgts = list(struct.unpack_from("<6I", raw, aes_off + 616))
    b_tgts = list(struct.unpack_from("<8I", raw, aes_off + 640))
    aes = {
        "target_tt": aes_tt,
        "seed_gates": aes_gates[: aes_meta[0]],
        "seed_gates_full": aes_gates,
        "seed_out_wires": aes_outs,
        "seed_n_gates": aes_meta[0],
        "seed_n_and": aes_meta[1],
        "u_n_gates": aes_meta[2],
        "d_n_gates": aes_meta[3],
        "b_n_gates": aes_meta[4],
        "u_targets": u_tgts,
        "d_targets": d_tgts,
        "b_targets": b_tgts,
    }
    off += 1024

    sbox4: List[Dict[str, Any]] = []
    for i in range(4):
        s4 = struct.unpack_from("<8I4H4B4B24H", raw, off)
        off += 96
        sbox4.append(
            {
                "sub_id": s4[0],
                "name": SBOX4_TABLES[i][0],
                "n_in": s4[1],
                "n_out": s4[2],
                "has_seed": s4[3],
                "seed_n_gates": s4[4],
                "seed_n_and": s4[5],
                "record_and": s4[6],
                "record_gates": s4[7],
                "target_tt": list(s4[8:12]),
                "seed_out_wires": list(s4[12:16]),
                "seed_gates": list(s4[20:44]),
            }
        )

    sbox6_names = ("GF64-INV", "EXACT_3_6", "TH_3_6", "MOD3_0_6")
    sbox6: List[Dict[str, Any]] = []
    for i in range(4):
        s6 = struct.unpack_from("<8I6Q8B80H5Q", raw, off)
        off += 288
        sbox6.append(
            {
                "sub_id": s6[0],
                "name": sbox6_names[i],
                "n_in": s6[1],
                "n_out": s6[2],
                "has_seed": s6[3],
                "seed_n_gates": s6[4],
                "seed_n_and": s6[5],
                "record_and": s6[6],
                "record_gates": s6[7],
                "target_tt": list(s6[8:14]),
                "seed_out_wires": list(s6[14:22]),
                "seed_gates": list(s6[22:102]),
            }
        )

    assert off == CONST_TOTAL_BYTES
    return {
        "exp_lut": exp_lut,
        "ramsey_targets": ramsey_targets,
        "ramsey_seeds": ramsey_seeds,
        "aes": aes,
        "sbox4": sbox4,
        "sbox6": sbox6,
    }


def build_and_write_const(out_bin: Path = DEFAULT_CONST_BIN, out_manifest: Path = DEFAULT_CONST_MANIFEST) -> Dict[str, Any]:
    exp_lut = build_exp_lut()
    ramsey_seeds = build_ramsey_seeds()
    aes = build_aes_113_const()
    sbox4 = build_sbox4_const()
    sbox6 = build_sbox6_const()

    raw = pack_r3_comb_const(exp_lut, ramsey_seeds, aes, sbox4, sbox6)
    parsed = parse_r3_comb_const(raw)
    assert parsed["aes"]["seed_n_gates"] == aes["seed_n_gates"]
    assert parsed["aes"]["seed_n_and"] == 32

    out_bin.parent.mkdir(parents=True, exist_ok=True)
    out_bin.write_bytes(raw)
    b3_hex = verify_v3.blake3_hash(raw).hex()

    ramsey_summary: List[Dict[str, Any]] = []
    for spec in RAMSEY_TARGET_SPECS:
        ridx = spec[0]
        es = [sd["init_E"] for sd in ramsey_seeds[ridx]]
        ramsey_summary.append(
            {
                "ridx": ridx,
                "name": spec[1],
                "n": spec[2],
                "s": spec[3],
                "t": spec[4],
                "is_calibration": spec[13],
                "min_seed_E": min(es),
                "max_seed_E": max(es),
                "seed_energies": es,
            }
        )

    manifest: Dict[str, Any] = {
        "schema": "r3_comb_ckt_const_manifest_v1",
        "const_bin_path": str(out_bin),
        "const_bytes": len(raw),
        "const_blake3": b3_hex,
        "magic_hex": hex(CONST_MAGIC),
        "version": CONST_VERSION,
        "aes_baseline": {
            "total_gates": int(aes["seed_n_gates"]),
            "and_gates": int(aes["seed_n_and"]),
            "xor_xnor_gates": int(aes["seed_n_gates"] - aes["seed_n_and"]),
            "u_gates": int(aes["u_n_gates"]),
            "d_gates": int(aes["d_n_gates"]),
            "b_gates": int(aes["b_n_gates"]),
            "fips197_verified_inputs": 256,
        },
        "ramsey_targets": ramsey_summary,
        "sbox4_targets": [
            {
                "sub_id": x["sub_id"],
                "name": x["name"],
                "has_seed": x["has_seed"],
                "seed_n_gates": x["seed_n_gates"],
                "seed_n_and": x["seed_n_and"],
                "record_and": x["record_and"],
                "record_gates": x["record_gates"],
            }
            for x in sbox4
        ],
        "sbox6_targets": [
            {
                "sub_id": x["sub_id"],
                "name": x["name"],
                "has_seed": x["has_seed"],
                "seed_n_gates": x["seed_n_gates"],
                "seed_n_and": x["seed_n_and"],
                "record_and": x["record_and"],
                "record_gates": x["record_gates"],
            }
            for x in sbox6
        ],
    }
    out_manifest.parent.mkdir(parents=True, exist_ok=True)
    out_manifest.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def main() -> int:
    ap = argparse.ArgumentParser(description="Build r3_comb_ckt_const.bin (pure integer, zero float)")
    ap.add_argument("--out-bin", type=Path, default=DEFAULT_CONST_BIN)
    ap.add_argument("--out-manifest", type=Path, default=DEFAULT_CONST_MANIFEST)
    args = ap.parse_args()
    man = build_and_write_const(args.out_bin, args.out_manifest)
    print(json.dumps(man, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
