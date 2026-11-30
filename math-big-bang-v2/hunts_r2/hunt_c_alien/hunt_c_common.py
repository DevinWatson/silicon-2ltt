"""Shared Pure-Integer Constants, ABI Structs & Structural Signatures for Round-2 Hunt C.

Strictly ZERO floats (`verify_v3.scan_python_file == 0`).
Mirrors `hunts_r2/native/r2_abi.h` (`R2_ABI_V1`) and `r2_hunt_c_alien.hip` bit-for-bit.
"""

from __future__ import annotations

import struct
from pathlib import Path
from typing import Dict, List, NamedTuple, Sequence, Tuple

# ---------------------------------------------------------------------------
# Frozen R2_ABI_V1 Constants (Exact Match to hunts_r2/native/r2_abi.h)
# ---------------------------------------------------------------------------

R2_ABI_MAGIC: int = 0x3156494241325200
R2_QUEUE_FILE_MAGIC: int = 0x3156513252424200
R2_HUNT_ID_ALIEN: int = 3
R2_PAYLOAD_U64_COUNT: int = 24
R2_SLOT_VRAM_CAP_BYTES: int = 6_442_450_944
R2_SYNC_HARD_STOP_NS: int = 1_500_000_000

# Exact Python struct formats (little-endian, zero floats)
ST_R2_DISPATCH_CONFIG = struct.Struct("<QIIQQQIIIIQQQ4Q16x")   # 128 B
ST_R2_BATCH_STATS = struct.Struct("<8Q")                        #  64 B
ST_R2_CANDIDATE_RECORD = struct.Struct("<QQQIIqqQQ24Q")         # 256 B
ST_R2_QUEUE_FILE_HEADER = struct.Struct("<QIIIIQQQQQQ32s2Q8x")  # 128 B

assert ST_R2_DISPATCH_CONFIG.size == 128
assert ST_R2_BATCH_STATS.size == 64
assert ST_R2_CANDIDATE_RECORD.size == 256
assert ST_R2_QUEUE_FILE_HEADER.size == 128

# ---------------------------------------------------------------------------
# Hunt C Constant Binary Schema (`E:\math-big-bang-v2\hunts_r2\const\hunt_c_const.bin`)
# ---------------------------------------------------------------------------

HUNT_C_CONST_MAGIC: int = 0x314354534E433252  # "R2CNSTC1" LE
HUNT_C_CONST_VERSION: int = 1
HUNT_C_NUM_WEIGHT_BANKS: int = 64
HUNT_C_CLASSICAL_HT_SLOTS: int = 4096
HUNT_C_CLASSICAL_HT_MASK: int = HUNT_C_CLASSICAL_HT_SLOTS - 1
HUNT_C_WEIGHT_BANK_BYTES: int = 1280          # 512(W1) + 128(b1) + 512(W2) + 64(b2) + 64(meta)
HUNT_C_ECA_BLOCK_BYTES: int = 4096            # 256*8(ECA) + 256*8(digests/meta)

ST_CONST_HEADER = struct.Struct("<QIIIIIIIIQQQ")  # 64 B exact
assert ST_CONST_HEADER.size == 64

# ---------------------------------------------------------------------------
# Hunt C Persistent GPU Arena Geometry (128 Islands x 4 Demes = 512 Demes)
# ---------------------------------------------------------------------------
# 512 demes x 3,670,016 B (3,584 KiB) = 1,879,048,192 B = 1,792 MiB = 1.75 GiB exact!
# 512 demes x 1,024 live genomes = 524,288 live genomes per stream (1,048,576 across 2 streams).

NUM_ISLANDS_MAX: int = 128
DEMES_PER_ISLAND: int = 4
NUM_DEMES_MAX: int = NUM_ISLANDS_MAX * DEMES_PER_ISLAND  # 512
GENOMES_PER_DEME: int = 1024
GENOME_BYTES: int = 256

DEME_HDR_OFFSET: int = 0
DEME_HDR_BYTES: int = 65_536                  # 64 KiB (header + mutable Prover/Falsifier WMMA + telemetry)
DEME_POP_CUR_OFFSET: int = 65_536             # 256 KiB (1,024 x 256 B)
DEME_POP_CUR_BYTES: int = 262_144
DEME_POP_NEXT_OFFSET: int = 327_680           # 256 KiB (1,024 x 256 B)
DEME_POP_NEXT_BYTES: int = 262_144
DEME_ARCHIVE_OFFSET: int = 589_824            # 2,048 KiB (131,072 x 16 B exact 128-bit SemSig archive)
DEME_ARCHIVE_SLOTS: int = 131_072
DEME_ARCHIVE_MASK: int = DEME_ARCHIVE_SLOTS - 1
DEME_ARCHIVE_BYTES: int = DEME_ARCHIVE_SLOTS * 16
DEME_BLOOM_OFFSET: int = 2_686_976            # 512 KiB (65,536 x 8 B bloom bitset)
DEME_BLOOM_WORDS: int = 65_536
DEME_BLOOM_BYTES: int = DEME_BLOOM_WORDS * 8
DEME_ELITE_RING_OFFSET: int = 3_211_264       # 448 KiB (1,792 x 256 B champion ring)
DEME_ELITE_RING_SLOTS: int = 1792
DEME_ELITE_RING_BYTES: int = DEME_ELITE_RING_SLOTS * 256
DEME_STRIDE_BYTES: int = 3_670_016            # 3,584 KiB exact

assert DEME_ELITE_RING_OFFSET + DEME_ELITE_RING_BYTES == DEME_STRIDE_BYTES
assert NUM_DEMES_MAX * DEME_STRIDE_BYTES == 1_879_048_192  # 1,792 MiB exact

# Offsets inside Deme Header (64 KiB)
DHDR_META_OFF: int = 0          # 256 B: 32 x uint64_t metadata/counters
DHDR_PROVER_OFF: int = 256      # 1,280 B: mutable Prover R2WmmaWeightBank
DHDR_FALSIFIER_OFF: int = 1536  # 1,280 B: mutable Falsifier R2WmmaWeightBank

# Default storage paths on E:\
E_R2_ROOT: Path = Path(r"E:\math-big-bang-v2\hunts_r2")
DEFAULT_CONST_PATH: Path = E_R2_ROOT.joinpath("const", "hunt_c_const.bin")
DEFAULT_HSACO_PATH: Path = E_R2_ROOT.joinpath("hsaco", "r2_hunt_c_alien.hsaco")
DEFAULT_QUEUE_DIR: Path = E_R2_ROOT.joinpath("queue", "hunt_c")
DEFAULT_CERT_DIR: Path = E_R2_ROOT.joinpath("cert", "hunt_c")
DEFAULT_PROVER_V2_PATH: Path = Path(r"E:\math-big-bang-v2\train_out\hunt_c\prover_hunt_c_v2.mweights")
DEFAULT_FALSIFIER_V2_PATH: Path = Path(r"E:\math-big-bang-v2\train_out\hunt_c\falsifier_hunt_c_v2.mweights")

# Integer masks
MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF
I32_MIN: int = -2147483648
I32_MAX: int = 2147483647
SM64_INC: int = 0x9E3779B97F4A7C15

KIND_NAMES: Dict[int, str] = {
    1: "NONASSOC_TERNARY_ALG_N8_16",
    2: "REV_CIRCUIT_S16_YBE",
    3: "PL_DYADIC_XOR_3D_4D",
    4: "CA64_RAD2_4STATE_GLIDER",
}


# ---------------------------------------------------------------------------
# Pure-Integer Bitwise Primitives (Bit-Identical to r2_hunt_c_alien.hip)
# ---------------------------------------------------------------------------

def splitmix64_mix(z: int) -> int:
    z = z & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def sm64_step(state: int) -> Tuple[int, int]:
    ns = (state + SM64_INC) & MASK64
    return ns, splitmix64_mix(ns)


def rotl64(x: int, r: int) -> int:
    x &= MASK64
    r &= 63
    if r == 0:
        return x
    return ((x << r) | (x >> (64 - r))) & MASK64


def rotr64(x: int, r: int) -> int:
    x &= MASK64
    r &= 63
    if r == 0:
        return x
    return ((x >> r) | (x << (64 - r))) & MASK64


def popcount32(x: int) -> int:
    return (x & MASK32).bit_count()


def popcount64(x: int) -> int:
    return (x & MASK64).bit_count()


def clamp_i8(v: int) -> int:
    if v < -128:
        return -128
    if v > 127:
        return 127
    return v


def clamp_i32(v: int) -> int:
    if v < I32_MIN:
        return I32_MIN
    if v > I32_MAX:
        return I32_MAX
    return v


def to_signed_i8(b: int) -> int:
    v = b & 0xFF
    return v - 256 if v >= 128 else v


def floor_rshift_i64(x: int, s: int) -> int:
    # Matches Python `x >> s` AND GPU `floor_rshift_i64(x, s)` bit-for-bit
    return x >> s


# ---------------------------------------------------------------------------
# Shared Exact Classical-Filter Signatures (GPU == CPU Bit-Identical!)
# ---------------------------------------------------------------------------

def pack_cayley_rows(n: int, tbl: Sequence[int]) -> Tuple[int, ...]:
    """Pack an `n x n` (`n in {8, 16}`) binary Cayley table into 16 `uint64_t` nibble rows."""
    assert n in (8, 16) and len(tbl) == n * n
    mask_n = n - 1
    rows: List[int] = [0] * 16
    for a in range(n):
        rw = 0
        base = a * n
        for b in range(n):
            rw |= (int(tbl[base + b]) & mask_n) << (b << 2)
        rows[a] = rw & MASK64
    return tuple(rows)


def alg_struct_sig_bin(n: int, rows: Sequence[int]) -> Tuple[int, int]:
    """Isomorphism-invariant 128-bit structural signature for `n in {8, 16}` binary magma.

    Bit-identical to `alg_struct_sig_bin` in `r2_hunt_c_alien.hip`.
    ZERO stack arrays, ZERO division, 100% invariant under any relabeling `pi in S_n`.
    """
    mask_n = n - 1

    def _op(a: int, b: int) -> int:
        return (rows[a] >> (b << 2)) & mask_n

    sum_e = 0
    xor_e = 0
    for x in range(n):
        xx = _op(x, x)
        d_hits = 0
        cur = x
        for _ in range(16):
            cur = _op(cur, cur)
            if cur == x:
                d_hits += 1
        d1 = 1 if xx == x else 0
        d2 = 1 if _op(xx, xx) == x else 0
        d3 = 1 if _op(_op(xx, xx), xx) == xx else 0

        row_mask = 0
        col_mask = 0
        comm_cnt = 0
        left_idem = 0
        right_idem = 0
        diag_eq = 0
        for y in range(n):
            xy = _op(x, y)
            yx = _op(y, x)
            row_mask |= 1 << xy
            col_mask |= 1 << yx
            if xy == yx:
                comm_cnt += 1
            if xy == x:
                left_idem += 1
            if xy == y:
                right_idem += 1
            if xy == xx:
                diag_eq += 1
        rc = popcount32(row_mask)
        cc = popcount32(col_mask)
        ecode = (
            rc
            | (cc << 5)
            | (comm_cnt << 10)
            | (left_idem << 15)
            | (right_idem << 20)
            | (diag_eq << 25)
            | (d_hits << 30)
            | (d1 << 35)
            | (d2 << 36)
            | (d3 << 37)
            | (n << 40)
        )
        hx = splitmix64_mix(ecode ^ 0xA16E8A51C3D70001)
        sum_e = (sum_e + hx) & MASK64
        xor_e = (xor_e ^ rotl64(hx, 19)) & MASK64

    sum_p = 0
    xor_p = 0
    for x in range(n):
        xx = _op(x, x)
        for y in range(n):
            p = _op(x, y)
            q = _op(y, x)
            yy = _op(y, y)
            pbits = (
                (1 if p == q else 0)
                | (2 if p == x else 0)
                | (4 if p == y else 0)
                | (8 if _op(p, x) == _op(x, q) else 0)
                | (16 if _op(p, p) == p else 0)
                | (32 if _op(p, y) == _op(x, yy) else 0)
                | (64 if _op(xx, y) == _op(x, p) else 0)
                | (128 if _op(q, x) == y else 0)
            )
            hp = splitmix64_mix(((pbits << 8) ^ n) ^ 0x51A9F3E722B40002)
            sum_p = (sum_p + hp) & MASK64
            xor_p = (xor_p ^ rotl64(hp, 23)) & MASK64

    sig_lo = splitmix64_mix((sum_e ^ rotl64(sum_p, 13) ^ (n << 56)) ^ 0x11110000A16E0001)
    sig_hi = splitmix64_mix((xor_e ^ rotl64(xor_p, 29) ^ sum_e) ^ 0x22220000A16E0002)
    if sig_lo == 0 and sig_hi == 0:
        sig_lo = 1
    return (sig_lo, sig_hi)


def perm16_pack(tbl16: Sequence[int]) -> int:
    assert len(tbl16) == 16
    w = 0
    for i, v in enumerate(tbl16):
        w |= (int(v) & 15) << (i << 2)
    return w & MASK64


def perm16_unpack(f_word: int) -> Tuple[int, ...]:
    return tuple((f_word >> (i << 2)) & 15 for i in range(16))


def perm16_struct_sig(f_word: int) -> Tuple[int, int]:
    """Structural 128-bit signature of a 4-bit bijection `f in S_16`.

    Bit-identical to `perm16_struct_sig` in `r2_hunt_c_alien.hip`.
    """
    sum_c = 0
    xor_c = 0
    for x in range(16):
        fx = (f_word >> (x << 2)) & 15
        cur = fx
        clen = 1
        while cur != x and clen < 16:
            cur = (f_word >> (cur << 2)) & 15
            clen += 1
        hdist = popcount32(x ^ fx)
        wx = popcount32(x)
        wfx = popcount32(fx)
        wdelta = (wfx - wx) + 4
        ffx = (f_word >> (fx << 2)) & 15
        fcomp = (f_word >> ((x ^ 15) << 2)) & 15
        flags = (
            (1 if fx == x else 0)
            | (2 if ffx == x else 0)
            | (4 if fcomp == (fx ^ 15) else 0)
            | (8 if wfx == wx else 0)
            | (16 if ((wfx ^ wx) & 1) == 0 else 0)
        )
        code = (clen << 20) | (hdist << 16) | (wdelta << 12) | (wx << 8) | flags
        hc = splitmix64_mix(code ^ 0x51600000B3A70001)
        sum_c = (sum_c + hc) & MASK64
        xor_c = (xor_c ^ rotl64(hc, 17)) & MASK64

    sig_lo = splitmix64_mix(sum_c ^ rotl64(xor_c, 11) ^ 0x2222000051600001)
    sig_hi = splitmix64_mix(xor_c ^ rotl64(sum_c, 27) ^ 0x2222000051600002)
    if sig_lo == 0 and sig_hi == 0:
        sig_lo = 1
    return (sig_lo, sig_hi)


def eca_lift32_center(rule8: int) -> int:
    """Lift an 8-bit Wolfram ECA rule `(b3, b2, b1)` to its 32-bit Radius-2 LUT `(b4,b3,b2,b1,b0)`."""
    r = rule8 & 0xFF
    out = 0
    for k in range(32):
        idx3 = (k >> 1) & 7
        if (r >> idx3) & 1:
            out |= 1 << k
    return out & MASK32


def eca_lift32_left(rule8: int) -> int:
    """Lift an 8-bit Wolfram ECA rule into `(b4, b3, b2)` of a 32-bit Radius-2 LUT."""
    r = rule8 & 0xFF
    out = 0
    for k in range(32):
        idx3 = (k >> 2) & 7
        if (r >> idx3) & 1:
            out |= 1 << k
    return out & MASK32


def eca_lift32_right(rule8: int) -> int:
    """Lift an 8-bit Wolfram ECA rule into `(b2, b1, b0)` of a 32-bit Radius-2 LUT."""
    r = rule8 & 0xFF
    out = 0
    for k in range(32):
        idx3 = k & 7
        if (r >> idx3) & 1:
            out |= 1 << k
    return out & MASK32


def classical_ht_lookup(ht_pairs: Sequence[Tuple[int, int]], sig_lo: int, sig_hi: int) -> bool:
    """Exact linear-probing lookup matching `classical_ht_contains` in `r2_hunt_c_alien.hip`."""
    if sig_lo == 0 and sig_hi == 0:
        return False
    slot = (sig_lo ^ (sig_lo >> 32)) & HUNT_C_CLASSICAL_HT_MASK
    for _ in range(32):
        k_lo, k_hi = ht_pairs[slot]
        if k_lo == 0 and k_hi == 0:
            return False
        if k_lo == sig_lo and k_hi == sig_hi:
            return True
        slot = (slot + 1) & HUNT_C_CLASSICAL_HT_MASK
    return False


class LoadedConstC(NamedTuple):
    raw_bytes: bytes
    file_blake3: bytes
    corpus_sha256_lo: int
    corpus_sha256_hi: int
    classical_entries_loaded: int
    prover_banks: Tuple[Tuple[bytes, Tuple[int, ...], bytes, Tuple[int, ...]], ...]
    falsifier_banks: Tuple[Tuple[bytes, Tuple[int, ...], bytes, Tuple[int, ...]], ...]
    classical_ht: Tuple[Tuple[int, int], ...]
    eca_lifted_center: Tuple[int, ...]


def load_const_c(path: Path) -> LoadedConstC:
    """Parse and validate `E:\\math-big-bang-v2\\hunts_r2\\const\\hunt_c_const.bin`."""
    import sys

    repo_root = Path(__file__).resolve().parent.parent.parent
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))
    from gpu_runtime import blake3_hash

    raw = path.read_bytes()
    if len(raw) < ST_CONST_HEADER.size:
        raise ValueError(f"hunt_c_const.bin too short: {len(raw)}")
    (
        magic,
        ver,
        num_banks,
        ht_slots,
        cl_loaded,
        p_off,
        f_off,
        ht_off,
        eca_off,
        sha_lo,
        sha_hi,
        total_bytes,
    ) = ST_CONST_HEADER.unpack_from(raw, 0)
    if magic != HUNT_C_CONST_MAGIC or ver != HUNT_C_CONST_VERSION:
        raise ValueError(f"Bad hunt_c_const.bin magic/version: {magic:#x} v{ver}")
    if num_banks != HUNT_C_NUM_WEIGHT_BANKS or ht_slots != HUNT_C_CLASSICAL_HT_SLOTS:
        raise ValueError(f"Unexpected banks/ht_slots: {num_banks}/{ht_slots}")
    if total_bytes != len(raw):
        raise ValueError(f"Length mismatch: header={total_bytes} actual={len(raw)}")

    def _parse_banks(base_off: int) -> Tuple[Tuple[bytes, Tuple[int, ...], bytes, Tuple[int, ...]], ...]:
        banks: List[Tuple[bytes, Tuple[int, ...], bytes, Tuple[int, ...]]] = []
        for b in range(num_banks):
            o = base_off + b * HUNT_C_WEIGHT_BANK_BYTES
            w1 = raw[o : o + 512]
            b1 = struct.unpack_from("<32i", raw, o + 512)
            w2 = raw[o + 640 : o + 1152]
            b2 = struct.unpack_from("<16i", raw, o + 1152)
            banks.append((w1, b1, w2, b2))
        return tuple(banks)

    p_banks = _parse_banks(p_off)
    f_banks = _parse_banks(f_off)

    ht_list: List[Tuple[int, int]] = []
    for i in range(ht_slots):
        lo, hi = struct.unpack_from("<QQ", raw, ht_off + i * 16)
        ht_list.append((lo, hi))

    eca_list = [struct.unpack_from("<Q", raw, eca_off + i * 8)[0] & MASK32 for i in range(256)]

    return LoadedConstC(
        raw_bytes=raw,
        file_blake3=blake3_hash(raw),
        corpus_sha256_lo=sha_lo,
        corpus_sha256_hi=sha_hi,
        classical_entries_loaded=cl_loaded,
        prover_banks=p_banks,
        falsifier_banks=f_banks,
        classical_ht=tuple(ht_list),
        eca_lifted_center=tuple(eca_list),
    )
