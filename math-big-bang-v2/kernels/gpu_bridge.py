"""Zero-float Cert-Plane GPU Bridge & Bit-Identical CPU Replay (`kernels/gpu_bridge.py`).

Clean-Sheet Master Plan v3.3 (Phase 2B — SILICON-GENESIS).
Launches the 3 unbundled `gfx1100` zero-FP/zero-spill `.hsaco` modules stored strictly under
`E:\\math-big-bang-v2\\hsaco\\` via `gpu_runtime.HipModuleRunner`, provides 100% bit-exact
CPU reference replay for all 3 modules, and compiles Boruvka `EProof` tapes + mandatory
`SEMANTIC_ORACLE_GATE.md` `ANTI-VAC-EPROOF-1..4` `Spec(bad) -> Empty` theorems to Ring-2
`.slab` artifacts verified across opposite L3 CCXs (`siv3_check_gcc_o2.exe == siv3.exe`).

Hard Cert-Plane Laws:
  * Strictly ZERO floats, ZERO `/`, ZERO `pow`, ZERO `getattr`/`eval`, ZERO `float`/`math`.
  * Never loads `amdhip64_6.dll` on module import (delegated lazily to `gpu_runtime.HipModuleRunner`).
  * Never imports `atlas.posthoc_tags`, `proposers.train`, `tests.oracles`, `flint`, or `sympy`.
"""

from __future__ import annotations

import ctypes
import os
import struct
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, NamedTuple, Optional, Sequence, Tuple

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from units import builder_v3 as B  # noqa: E402
from units import slir_v3 as M  # noqa: E402
from units import silvm_asm as S  # noqa: E402

# ---------------------------------------------------------------------------
# Frozen Paths, Binary ABI Formats, Constants & Integer Tables
# ---------------------------------------------------------------------------

HSACO_DIR: Path = Path(r"E:\math-big-bang-v2\hsaco")
HSACO_GENESIS: Path = HSACO_DIR.joinpath("bb3_genesis.hsaco")
HSACO_EGRAPH: Path = HSACO_DIR.joinpath("bb3_egraph.hsaco")
HSACO_LATTICE: Path = HSACO_DIR.joinpath("bb3_lattice_bridge.hsaco")

C99_RING2_BIN: Path = Path(r"E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe")
RUST_RING2_BIN: Path = Path(r"E:\math-big-bang-v2\cargo-target\release\siv3.exe")

MASK32: int = 0xFFFFFFFF
MASK64: int = 0xFFFFFFFFFFFFFFFF

# Struct formats (strictly little-endian, integer-only, zero floats)
FMT_PROPOSAL_SLOT: str = "<QQIBBBBIIQQIIQ"           # 64 B
FMT_PROPOSAL_HDR: str = "<8sQII32sQ"                  # 64 B
FMT_AISLOT: str = "<32s16QQQIIIIIIIIHHHH32sQ"         # 256 B
FMT_MTRAJ_HDR: str = "<8sIIQQQIIQ72s"                 # 128 B
FMT_MTRAJ_REC: str = "<QQII32s32sQIIiHBBQQ"           # 128 B
FMT_MPAY_HDR: str = "<4sIIHBB"                        # 16 B
FMT_GENESIS_CAND: str = "<QIIBBHIIIIIII16QQQ64s"      # 256 B
FMT_ARCHIVE_SCORE: str = "<QIIIIIIIIIIQQ"             # 64 B
FMT_PCBO_CONCEPT: str = "<QQIIII"                     # 32 B
FMT_EGRAPH_RULE: str = "<8I"                          # 32 B
FMT_EPROOF_HDR: str = "<8Q"                           # 64 B
FMT_EPROOF_STEP: str = "<4Q"                          # 32 B

# Precompiled literal struct codecs (required by Tier-1 AST literal-format check)
ST_PROPOSAL_SLOT = struct.Struct("<QQIBBBBIIQQIIQ")
ST_PROPOSAL_HDR = struct.Struct("<8sQII32sQ")
ST_AISLOT = struct.Struct("<32s16QQQIIIIIIIIHHHH32sQ")
ST_GENESIS_CAND = struct.Struct("<QIIBBHIIIIIII16QQQ64s")
ST_ARCHIVE_SCORE = struct.Struct("<QIIIIIIIIIIQQ")
ST_PCBO_CONCEPT = struct.Struct("<QQIIII")
ST_EGRAPH_RULE = struct.Struct("<8I")
ST_EPROOF_HDR = struct.Struct("<8Q")
ST_EPROOF_STEP = struct.Struct("<4Q")
ST_U32_128 = struct.Struct("<128I")
ST_U32_368 = struct.Struct("<368I")

SIZE_PROPOSAL_SLOT: int = 64
SIZE_AISLOT: int = 256
AISLOT_COUNT: int = 16384
AISLOT_IMAGE_BYTES: int = AISLOT_COUNT * SIZE_AISLOT  # 4,194,304 B (4 MiB)
SIZE_GENESIS_CAND: int = 256
SIZE_ARCHIVE_SCORE: int = 64
SIZE_PCBO_CONCEPT: int = 32
SIZE_EGRAPH_PROBLEM: int = 4096
SIZE_EPROOF_TAPE: int = 2048

# Family IDs
FAMILY_TYPED_STRUCT: int = 0
FAMILY_TRACE: int = 1
FAMILY_CA_LOCAL: int = 2
FAMILY_INET_LOCAL: int = 3
FAMILY_PL_DYADIC: int = 4

# GenesisCandidate flag bits
FL_GPSYNC_T1: int = 1 << 0
FL_GPSYNC_T2: int = 1 << 1
FL_MODEL_GE2: int = 1 << 2
FL_REVERSIBLE: int = 1 << 3
FL_CONFLUENT: int = 1 << 4
FL_SAT_GE_64: int = 1 << 5
FL_GATE_T_DYN: int = 1 << 6

# ArchiveScoreRec archive_mask bits
ARCH_IN_S: int = 1 << 0
ARCH_IN_T: int = 1 << 1
ARCH_IN_P: int = 1 << 2
ARCH_GATE_T: int = 1 << 3
ARCH_NULL_REJ: int = 1 << 4

# E-Graph constants matching kernels/bb3_egraph.hip
EG_MAX_NODES: int = 128
EG_MAX_RULES: int = 32
EG_MAX_CSR: int = 368
EG_MAX_STEPS: int = 62

OP_CSR_BIT: int = 1 << 11
KIND_VAR: int = 0
KIND_CONST: int = 1
KIND_UNARY: int = 2
KIND_BIN_NONCOMM: int = 3
KIND_BIN_ASSOC: int = 4
KIND_BIN_AC: int = 5
KIND_PARTIAL: int = 6
KIND_WIRE_TUPLE: int = 7
CSR_AC_BAG: int = 0
CSR_HYPEREDGE: int = 1
CSR_ASSOC_CHAIN: int = 2

RULE_DIRECT_EQ: int = 1
RULE_ASSOC_REASSOC: int = 2
RULE_AC_MULTISET: int = 3
RULE_PARTIAL_GUARD: int = 4
RULE_HYPEREDGE: int = 5

STEP_REFL: int = 1
STEP_RULE_INST: int = 3
STEP_ASSOC_REASSOC: int = 4
STEP_AC_MULTISET: int = 5
STEP_CONG_ORDERED: int = 6
STEP_PARTIAL_GUARD: int = 7

TAPE_NOT_PROVED: int = 0
TAPE_PROVED: int = 1
TAPE_REJECT_GUARD: int = 2
TAPE_REJECT_SORT: int = 3
TAPE_REJECT_WIRE: int = 5
TAPE_MAGIC: int = 0x0001334652504500

# Frozen 65-entry pure-integer nearest-rounded 1024 * log2(1 + i/64) table (`spec/DISCOVERY_V3.md` §5.2)
LOG2_LUT_Q10: Tuple[int, ...] = (
    0, 23, 45, 68, 90, 111, 132, 153, 174, 194, 214, 234, 254, 273, 292, 311,
    330, 348, 366, 384, 402, 419, 436, 454, 470, 487, 504, 520, 536, 552, 568, 584,
    599, 614, 629, 644, 659, 674, 689, 703, 717, 731, 745, 759, 773, 787, 800, 813,
    827, 840, 853, 866, 879, 891, 904, 916, 929, 941, 953, 965, 977, 989, 1001, 1012,
    1024,
)


def ilog2_q10(x: int) -> int:
    """Frozen pure-integer Q10 base-2 logarithm (bit-identical to `bb3_lattice_bridge.hip`)."""
    xv = int(x) & MASK64
    if xv == 0:
        return 0
    bl = xv.bit_length()
    lz = 64 - bl
    int_part = (63 - lz) << 10
    norm = (xv << lz) & MASK64
    idx = (norm >> 57) & 63
    sub = (norm >> 49) & 255
    lo = LOG2_LUT_Q10[idx]
    hi = LOG2_LUT_Q10[idx + 1]
    frac = lo + (((hi - lo) * sub) >> 8)
    return int_part + frac


def _build_log2_fact_q10() -> Tuple[int, ...]:
    out: List[int] = [0]
    acc = 0
    for m in range(1, 1025):
        acc += ilog2_q10(m)
        out.append(acc)
    return tuple(out)


LOG2_FACT_Q10: Tuple[int, ...] = _build_log2_fact_q10()


def log2_binom_q10(n: int, k: int) -> int:
    """Frozen pure-integer Q10 log2(C(n, k)) for 0 <= k <= n <= 1024."""
    if n < 0 or n > 1024 or k < 0 or k > n:
        raise ValueError(f"log2_binom_q10 out of bounds: n={n}, k={k}")
    return LOG2_FACT_Q10[n] - LOG2_FACT_Q10[k] - LOG2_FACT_Q10[n - k]


# ---------------------------------------------------------------------------
# Pure-Integer Bitwise & Signed Helpers Matching HIP Exactly
# ---------------------------------------------------------------------------

def _pop32(x: int) -> int:
    return (int(x) & MASK32).bit_count()


def _pop64(x: int) -> int:
    return (int(x) & MASK64).bit_count()


def _ctz32(x: int) -> int:
    xv = int(x) & MASK32
    if xv == 0:
        return 32
    return (xv & -xv).bit_length() - 1


def _i32(x: int) -> int:
    xv = int(x) & MASK32
    return xv - 0x100000000 if (xv & 0x80000000) else xv


def _sm64_mix(z: int) -> int:
    return GR.splitmix64_mix(z)


def _rem3(x: int) -> int:
    xv = int(x) & MASK32
    q = ((xv * 0xAAAAAAAB) >> 33) & MASK32
    return (xv - q * 3) & MASK32


def _rem5(x: int) -> int:
    xv = int(x) & MASK32
    q = ((xv * 0xCCCCCCCD) >> 34) & MASK32
    return (xv - q * 5) & MASK32


def _rem7_u16(x: int) -> int:
    v = int(x) & 0xFFFF
    q = ((v * 0x92492493) >> 34) & MASK32
    r = (v - q * 7) & MASK32
    return (r - 7) if r >= 7 else r


def _rem9_u16(x: int) -> int:
    v = int(x) & 0xFFFF
    q = ((v * 0x38E38E39) >> 33) & MASK32
    r = (v - q * 9) & MASK32
    return (r - 9) if r >= 9 else r


def _mod_u14(x: int, m: int) -> int:
    if m <= 1:
        return 0
    if (m & (m - 1)) == 0:
        return int(x) & (m - 1)
    r = int(x) & 0x3FFFFFFF
    for bit in range(16, -1, -1):
        sub = m << bit
        if r >= sub:
            r -= sub
    return r


def _mod_small(x: int, m: int) -> int:
    if m <= 1:
        return 0
    r = int(x) & 63
    for bit in range(5, -1, -1):
        sub = m << bit
        if r >= sub:
            r -= sub
    return r


def _get2(tab: int, idx: int) -> int:
    return (tab >> (idx << 1)) & 3


def _get3(tab: int, idx: int) -> int:
    return (tab >> (idx * 3)) & 7


def _get4(tab: int, idx: int) -> int:
    return (tab >> (idx << 2)) & 15


def _set2(tab: int, idx: int, val: int) -> int:
    sh = idx << 1
    return ((tab & (~(3 << sh) & MASK64)) | ((val & 3) << sh)) & MASK64


def _set3(tab: int, idx: int, val: int) -> int:
    sh = idx * 3
    return ((tab & (~(7 << sh) & MASK64)) | ((val & 7) << sh)) & MASK64


def _set4(tab: int, idx: int, val: int) -> int:
    sh = idx << 2
    return ((tab & (~(15 << sh) & MASK64)) | ((val & 15) << sh)) & MASK64


def _swap3(tab: int, i: int, j: int) -> int:
    vi = _get3(tab, i)
    vj = _get3(tab, j)
    return _set3(_set3(tab, i, vj), j, vi)


def _swap4(tab: int, i: int, j: int) -> int:
    vi = _get4(tab, i)
    vj = _get4(tab, j)
    return _set4(_set4(tab, i, vj), j, vi)


AISLOT_FLAG_OCCUPIED: int = 1 << 5


def _next_pow2(n: int) -> int:
    p = 1
    while p < n:
        p <<= 1
    return p


# ---------------------------------------------------------------------------
# Probe Bank Builders (`AnchorBits = L0 || L2` & `DynamicBits = L1 || L3`)
# ---------------------------------------------------------------------------

def build_anchor_probes() -> Tuple[bytes, Tuple[int, ...]]:
    """Build immutable 512-word `AnchorBits` probe bank solely from BLAKE3_derive('SG3:ANCHOR', i)."""
    words: List[int] = []
    raw_chunks: List[bytes] = []
    for i in range(512):
        d = GR.blake3_derive_key("SG3:ANCHOR", struct.pack("<Q", i), 32)
        w = int.from_bytes(d[:8], "little")
        words.append(w)
        raw_chunks.append(d[:8])
    probe_cid = GR.blake3_derive_key("SG3:ANCHOR_SET", b"".join(raw_chunks), 32)
    return probe_cid, tuple(words)


def build_dynamic_probes(cegar_seeds: Sequence[int] = ()) -> Tuple[bytes, Tuple[int, ...]]:
    """Build append-only 512-word `DynamicBits` probe bank (`L1` CEGAR || `L3` perm-ARX)."""
    words: List[int] = []
    raw_chunks: List[bytes] = []
    c_len = len(cegar_seeds)
    for i in range(512):
        if i < 256 and i < c_len:
            payload = struct.pack("<QQ", i, int(cegar_seeds[i]) & MASK64)
        else:
            payload = struct.pack("<QQ", i, 0)
        d = GR.blake3_derive_key("SG3:DYNAMIC", payload, 32)
        w = int.from_bytes(d[:8], "little")
        words.append(w)
        raw_chunks.append(d[:8])
    probe_cid = GR.blake3_derive_key("SG3:DYN_SET", b"".join(raw_chunks), 32)
    return probe_cid, tuple(words)


# ---------------------------------------------------------------------------
# Struct Pack / Unpack Helpers (Shared ABI with `atlas/` & `proposers/`)
# ---------------------------------------------------------------------------

def pack_proposal_slot(
    proposal_id: int,
    parent_slot_hash: int,
    epoch: int,
    family_id: int,
    stratum: int,
    op_mode: int,
    flags: int,
    def_mask: int,
    param_shape: int,
    seed_mix: int,
    target_anchor_mask: int = 0,
    priority_q10: int = 1024,
    budget_steps: int = 64,
) -> bytes:
    return ST_PROPOSAL_SLOT.pack(
        proposal_id & MASK64,
        parent_slot_hash & MASK64,
        epoch & MASK32,
        family_id & 0xFF,
        stratum & 0xFF,
        op_mode & 0xFF,
        flags & 0xFF,
        def_mask & MASK32,
        param_shape & MASK32,
        seed_mix & MASK64,
        target_anchor_mask & MASK64,
        priority_q10 & MASK32,
        budget_steps & MASK32,
        0,
    )


def compute_proposal_batch_cid(
    batch_epoch: int, slot_count: int, buffer_idx: int, slots_bytes: bytes
) -> Tuple[bytes, bytes]:
    """Return `(batch_cid_32B, full_header_64B)` per `spec/PROPOSAL_RING.md` §2."""
    prefix = struct.pack("<8sQII", b"PRING3\x01\x00", batch_epoch & MASK64, slot_count & MASK32, buffer_idx & MASK32)
    batch_cid = GR.blake3_derive_key("SG3:PROPOSAL_BATCH", prefix + slots_bytes, 32)
    header = ST_PROPOSAL_HDR.pack(
        b"PRING3\x01\x00",
        batch_epoch & MASK64,
        slot_count & MASK32,
        buffer_idx & MASK32,
        batch_cid,
        batch_epoch & MASK64,
    )
    return batch_cid, header


def compute_neginv_lsh16(semsig_16: Sequence[int]) -> Tuple[int, ...]:
    """Compute pairwise-XOR `NegInv_LSH[0..15]` (`spec/DISCOVERY_V3.md` §2)."""
    out: List[int] = []
    for b in range(16):
        wb = int(semsig_16[b]) & MASK64
        wn = int(semsig_16[(b + 1) & 15]) & MASK64
        salt = (0x9E3779B97F4A7C15 * (b + 1)) & MASK64
        out.append(_sm64_mix((wb ^ wn) ^ salt))
    return tuple(out)


def unpack_genesis_candidate(raw256: bytes) -> Dict[str, object]:
    """Unpack one 256-byte `GenesisCandidate` record into a pure-integer dictionary."""
    vals = ST_GENESIS_CAND.unpack(raw256)
    return {
        "canon_key": vals[0],
        "work_id": vals[1],
        "local_idx": vals[2],
        "family_id": vals[3],
        "stratum": vals[4],
        "flags": vals[5],
        "def_mask": vals[6],
        "param_shape": vals[7],
        "dyn_desc": vals[8],
        "sat_popcount": vals[9],
        "raw_complexity_q10": vals[10],
        "eff_depth_q10": vals[11],
        "gpsync_lag_qmin": vals[12],
        "semsig": tuple(vals[13:29]),
        "anchor_lsh64": vals[29],
        "neg_inv_lsh0": vals[30],
        "payload": vals[31],
        "payload_u64": struct.unpack("<8Q", vals[31]),
    }


def unpack_archive_score(raw64: bytes) -> Dict[str, int]:
    vals = ST_ARCHIVE_SCORE.unpack(raw64)
    return {
        "canon_key": vals[0],
        "work_id": vals[1],
        "local_idx": vals[2],
        "info_bits_q10": vals[3],
        "mdl_score_q10": vals[4],
        "bridge_flow_q10": vals[5],
        "eff_depth_q10": vals[6],
        "archive_s_bin": vals[7],
        "archive_mask": vals[8],
        "pareto_rank": vals[9],
        "dyn_desc": vals[10],
        "neg_inv_lsh_fold": vals[11],
        "score_hash64": vals[12],
    }


# ---------------------------------------------------------------------------
# Result Types
# ---------------------------------------------------------------------------

class GenesisResult(NamedTuple):
    candidates_bytes: bytes
    candidates_blake3: str
    emitted_count: int
    total_evaluated: int
    gpsync_t2_passed: int
    retry_count: int
    sublaunch_count: int
    sync_decisions: Tuple[GR.SyncDecision, ...]


class EGraphResult(NamedTuple):
    tapes_bytes: bytes
    tapes_blake3: str
    problem_count: int
    proved_count: int


class PcboResult(NamedTuple):
    concepts_bytes: bytes
    concepts_blake3: str
    total_concepts: int
    levels_completed: int
    retry_count: int


class ScoreResult(NamedTuple):
    scores_bytes: bytes
    scores_blake3: str
    count: int
    archive_s_count: int
    archive_t_count: int
    archive_p_count: int


# ---------------------------------------------------------------------------
# Part 1: `bb3_genesis` — Exact CPU Reference Replay & RX 7900 XTX Runner
# ---------------------------------------------------------------------------

def _load_ai_parent(
    ai_slots: bytes,
    ai_slot_count: int,
    slot_hash: int,
    family_id: int,
    stratum: int,
) -> Tuple[bool, int, int, int, int]:
    if not ai_slots or ai_slot_count <= 0:
        return (False, 0, 0, 0, 0)
    idx = _mod_u14(slot_hash, ai_slot_count)
    base = idx * SIZE_AISLOT
    w25 = int.from_bytes(ai_slots[base + 200 : base + 208], "little")
    w26 = int.from_bytes(ai_slots[base + 208 : base + 216], "little")
    p_fam = w26 & 0xFFFF
    p_aflags = (w26 >> 16) & 0xFFFF
    if (p_aflags & AISLOT_FLAG_OCCUPIED) == 0:
        return (False, 0, 0, 0, 0)
    p_pshape = w25 & MASK32
    p_strat = (p_pshape >> 28) & 3
    if p_fam != family_id or p_strat != stratum:
        return (False, 0, 0, 0, 0)
    p1 = int.from_bytes(ai_slots[base + 216 : base + 224], "little")
    p2 = int.from_bytes(ai_slots[base + 224 : base + 232], "little")
    p3 = int.from_bytes(ai_slots[base + 232 : base + 240], "little")
    return (True, p1, p2, p3, p_pshape)


def _eval_transducer_12(
    q_cnt: int,
    dir_flag: int,
    t_b0: int,
    t_b1: int,
    o_b0: int,
    o_b1: int,
    x_in: int,
    vis_mask: int,
) -> Tuple[int, int]:
    q = 0
    y = 0
    vis_mask |= 1
    for i in range(12):
        bit_pos = i if dir_flag == 0 else (11 - i)
        b = (x_in >> bit_pos) & 1
        ob = ((o_b0 >> q) & 1) if b == 0 else ((o_b1 >> q) & 1)
        qn = _get4(t_b0, q) if b == 0 else _get4(t_b1, q)
        qn = _mod_small(qn, q_cnt)
        y |= ob << bit_pos
        q = qn
        vis_mask |= 1 << q
    return (y, vis_mask)


def _eval_eca8_ring(eca: int, st: int) -> int:
    l_v = ((st << 1) & MASK64) | (st >> 63)
    r_v = (st >> 1) | ((st << 63) & MASK64)
    nl = (~l_v) & MASK64
    ns = (~st) & MASK64
    nr = (~r_v) & MASK64
    f_v = 0
    if eca & (1 << 0):
        f_v |= nl & ns & nr
    if eca & (1 << 1):
        f_v |= nl & ns & r_v
    if eca & (1 << 2):
        f_v |= nl & st & nr
    if eca & (1 << 3):
        f_v |= nl & st & r_v
    if eca & (1 << 4):
        f_v |= l_v & ns & nr
    if eca & (1 << 5):
        f_v |= l_v & ns & r_v
    if eca & (1 << 6):
        f_v |= l_v & st & nr
    if eca & (1 << 7):
        f_v |= l_v & st & r_v
    return f_v & MASK64


def inet_pair_idx(a: int, b: int, n: int) -> int:
    """Symmetric upper-triangular active-pair index matching `bb3_genesis.hip`."""
    if a > b:
        a, b = b, a
    return ((a * (2 * n - a + 1)) >> 1) + (b - a)


def inet_mk_tok(d: int, a: int, b: int) -> int:
    if a > b:
        a, b = b, a
    return ((d & 3) << 6) | ((a & 7) << 3) | (b & 7)


def _inet_push(net: int, d: int, x: int, y: int) -> Tuple[int, bool]:
    tok = inet_mk_tok(d, x, y)
    for s in range(8):
        sh = s << 3
        if ((net >> sh) & 0xFF) == 0:
            return ((net | (tok << sh)) & MASK64, True)
    return (net, False)


def inet_simulate(
    rtable: int,
    n: int,
    init_net: int,
    pick_hi: bool,
) -> Tuple[bool, int, int, int, int]:
    """Genuine 8-slot active-pair reduction simulator matching `bb3_genesis.hip` bit-for-bit."""
    net = init_net & MASK64
    used = 0
    steps = 0
    nf_sum = 0
    nf_cnt = 0

    for _ in range(24):
        if net == 0:
            return (True, steps, used, nf_sum, nf_cnt)
        slot = 8
        for k in range(8):
            s = (7 - k) if pick_hi else k
            if ((net >> (s << 3)) & 0xFF) != 0:
                slot = s
                break
        if slot >= 8:
            break
        sh = slot << 3
        tok = (net >> sh) & 0xFF
        net &= (~(0xFF << sh)) & MASK64
        d = (tok >> 6) & 3
        a = (tok >> 3) & 7
        b = tok & 7
        if a >= n or b >= n or d == 0:
            return (False, steps, used, nf_sum, nf_cnt)
        pi = inet_pair_idx(a, b, n)
        if pi >= 16:
            return (False, steps, used, nf_sum, nf_cnt)
        act = _get4(rtable, pi)
        if act >= 5:
            return (False, steps, used, nf_sum, nf_cnt)
        used |= 1 << act
        steps += 1
        aux_a = 0 if (a + 1 == n) else (a + 1)
        aux_b = 0 if (b + 1 == n) else (b + 1)

        if act == 0:
            if a != b and d > 1:
                net, ok = _inet_push(net, d - 1, aux_a, aux_b)
                if not ok:
                    return (False, steps, used, nf_sum, nf_cnt)
            else:
                nf_sum = (nf_sum + _sm64_mix((a << 8) | b | (act << 16))) & MASK64
                nf_cnt += 1
        elif act == 1:
            if a == b:
                net, ok = _inet_push(net, d, a, b)
                if not ok:
                    return (False, steps, used, nf_sum, nf_cnt)
            elif d > 1:
                net, ok1 = _inet_push(net, d - 1, a, aux_b)
                if not ok1:
                    return (False, steps, used, nf_sum, nf_cnt)
                net, ok2 = _inet_push(net, d - 1, b, aux_a)
                if not ok2:
                    return (False, steps, used, nf_sum, nf_cnt)
            else:
                nf_sum = (nf_sum + _sm64_mix((a << 8) | b | (act << 16))) & MASK64
                nf_cnt += 1
        elif act == 2:
            if a != b and d > 1:
                net, ok = _inet_push(net, d - 1, a, aux_b)
                if not ok:
                    return (False, steps, used, nf_sum, nf_cnt)
            else:
                nf_sum = (nf_sum + _sm64_mix((a << 8) | b | (act << 16))) & MASK64
                nf_cnt += 1
        elif act == 3:
            if a == b:
                net, ok1 = _inet_push(net, d, a, b)
                if not ok1:
                    return (False, steps, used, nf_sum, nf_cnt)
                net, ok2 = _inet_push(net, d, a, b)
                if not ok2:
                    return (False, steps, used, nf_sum, nf_cnt)
            elif d > 1:
                net, ok1 = _inet_push(net, d - 1, a, a)
                if not ok1:
                    return (False, steps, used, nf_sum, nf_cnt)
                net, ok2 = _inet_push(net, d - 1, b, b)
                if not ok2:
                    return (False, steps, used, nf_sum, nf_cnt)
            else:
                net, ok = _inet_push(net, 1, a, a)
                if not ok:
                    return (False, steps, used, nf_sum, nf_cnt)
        else:
            if a == b:
                net, ok = _inet_push(net, d, a, b)
                if not ok:
                    return (False, steps, used, nf_sum, nf_cnt)
            else:
                net, ok = _inet_push(net, d, aux_a, aux_b)
                if not ok:
                    return (False, steps, used, nf_sum, nf_cnt)

    return (net == 0, steps, used, nf_sum, nf_cnt)


def _eval_cand_op(
    family_id: int,
    stratum: int,
    param_shape: int,
    p1: int,
    p2: int,
    p3: int,
    x: int,
    y: int,
) -> int:
    if family_id == 0:
        if stratum == 3:
            return _get3(p1, (x ^ y) & 7)
        n = 4 if stratum == 1 else 3
        a = (x & 3) if n == 4 else _rem3(x & 15)
        b = (y & 3) if n == 4 else _rem3(y & 15)
        v1 = _get2(p1, a * n + b)
        v2 = _get2(p2, a * n + b)
        ua = (p3 >> (a << 1)) & 3
        return (v1 ^ (v2 << 2) ^ (ua << 4)) & 63
    if family_id == 1:
        if stratum == 0:
            return _get2(p1, (x ^ (y << 1)) & 7)
        if stratum == 1:
            q_cnt = (param_shape >> 16) & 0xFF
            if q_cnt < 2 or q_cnt > 8:
                q_cnt = 2
            q = _mod_small(y & 15, q_cnt)
            o0 = p3 & 0xFFFF
            o1 = (p3 >> 16) & 0xFFFF
            out4 = 0
            for t in range(4):
                b = (x >> t) & 1
                ob = ((o0 >> q) & 1) if b == 0 else ((o1 >> q) & 1)
                qn = _get4(p1, q) if b == 0 else _get4(p2, q)
                q = _mod_small(qn, q_cnt)
                out4 |= ob << t
            return out4 | (q << 4)
        if stratum == 2:
            a = _rem3(x & 15)
            b = _rem3(y & 15)
            tv = _get2(p1, a * 3 + b)
            wv = _get2(p2, a * 3 + b)
            return tv | (wv << 2)
        return _get3(p1, (x ^ y) & 7)
    if family_id == 2:
        if stratum == 0:
            return (p1 >> ((x ^ y) & 7)) & 1
        if stratum == 1:
            return (p1 >> ((x & 7) | ((y & 1) << 3))) & 1
        if stratum == 2:
            return _get4(p1, (x ^ y) & 15)
        return _get3(p1, (x ^ y) & 7)
    if family_id == 3:
        n = 3 + stratum
        a = _mod_small(x & 15, n)
        b = _mod_small(y & 15, n)
        pi = inet_pair_idx(a, b, n)
        return _get4(p1, pi) if pi < 16 else 0
    ap = (p1 & 7) - 3
    an = ((p1 >> 4) & 7) - 3
    sr = (p1 >> 8) & 3
    bp = (((p1 >> 12) & 15) - 7) * 32
    bn = (((p1 >> 16) & 15) - 7) * 32
    th = (((p1 >> 20) & 7) - 3) * 32
    xv = (((x ^ (y << 2)) & 127) - 64) * 4
    yv = (((xv * ap) >> sr) + bp) if xv >= th else (((xv * an) >> sr) + bn)
    return (yv + 1024) & 0x7FF


def _cpu_genesis_one_work(
    seed: int,
    epoch: int,
    kernel_id: int,
    work_id: int,
    proposals: bytes,
    proposal_count: int,
    ai_slots: bytes,
    ai_slot_count: int,
    anchor_probes: Sequence[int],
    dynamic_probes: Sequence[int],
    filter_mode: int,
) -> Tuple[Optional[bytes], bool]:
    """Bit-exact CPU equivalent of one `bb3_genesis_generate` thread."""
    rng = GR.sg3_rng_seed(seed, epoch, kernel_id, work_id)

    family_id = 0
    stratum = 0
    op_mode = 0
    def_mask = 0xFFFFFFFF
    parent_h1 = 0
    parent_h2 = 0
    if proposal_count > 0 and work_id < proposal_count:
        off = work_id * SIZE_PROPOSAL_SLOT
        ps = ST_PROPOSAL_SLOT.unpack_from(proposals, off)
        parent_h1 = ps[1]
        family_id = _rem5(ps[3])
        stratum = ps[4] & 3
        op_mode = ps[5]
        def_mask = ps[7]
        seed_mix = ps[9]
        parent_h2 = ps[10]
        rng = (rng ^ _sm64_mix(seed_mix ^ parent_h1 ^ ((op_mode << 56) & MASK64))) & MASK64
    else:
        stratum = work_id & 3
        family_id = _rem5(work_id >> 2)

    if filter_mode != 0:
        op_mode = 0

    def _next_r() -> int:
        nonlocal rng
        rng = (rng + 0x9E3779B97F4A7C15) & MASK64
        return _sm64_mix(rng)

    r0 = _next_r()
    r1 = _next_r()
    r2 = _next_r()
    r3 = _next_r()
    r4 = _next_r()

    has_par1 = False
    par1_p1 = par1_p2 = par1_p3 = par1_ps = 0
    has_par2 = False
    par2_p1 = par2_p2 = par2_p3 = par2_ps = 0
    if 1 <= op_mode <= 4 and ai_slot_count > 0:
        has_par1, par1_p1, par1_p2, par1_p3, par1_ps = _load_ai_parent(
            ai_slots, ai_slot_count, parent_h1, family_id, stratum
        )
        if op_mode == 3 and has_par1:
            has_par2, par2_p1, par2_p2, par2_p3, par2_ps = _load_ai_parent(
                ai_slots, ai_slot_count, parent_h2, family_id, stratum
            )
    if not has_par1:
        op_mode = 0

    p0 = p1 = p2 = p3 = p4 = p5 = p6 = p7 = 0
    flags = 0
    param_shape = 0
    dyn_desc = 0
    raw_comp_q10 = 1024
    eff_depth_q10 = 2048
    lag_qmin = 0
    inv_lo = 0
    soft_fitness_q10 = 0
    trace_acc0 = 0
    trace_acc1 = 0

    if family_id == 0:
        if stratum == 3:
            n = 8
            perm = r1 & 0xFFFFFF
            if op_mode == 1:
                perm = _set3(par1_p1 & 0xFFFFFF, r0 & 7, (r0 >> 8) & 7)
            elif op_mode == 2:
                perm = _swap3(par1_p1 & 0xFFFFFF, r0 & 7, (r0 >> 8) & 7)
            elif op_mode == 3 and has_par2:
                perm = 0
                for x in range(8):
                    v = _get3(par1_p1, x) if ((r0 >> x) & 1) else _get3(par2_p1, x)
                    perm = _set3(perm, x, v)
            elif op_mode == 4:
                perm = par1_p1 & 0xFFFFFF
                seen = 0
                dup_x = 8
                for x in range(8):
                    y = _get3(perm, x)
                    if seen & (1 << y):
                        if dup_x == 8:
                            dup_x = x
                    seen |= 1 << y
                if dup_x < 8 and seen != 0xFF:
                    miss = _ctz32((~seen) & 0xFF)
                    perm = _set3(perm, dup_x, miss)
                else:
                    bad_x = 8
                    for x in range(8):
                        if _pop32(x) != _pop32(_get3(perm, x)):
                            bad_x = x
                            break
                    if bad_x < 8:
                        target_w = _pop32(bad_x)
                        swap_j = r0 & 7
                        for j in range(8):
                            if j != bad_x and _pop32(_get3(perm, j)) == target_w and _pop32(j) != target_w:
                                swap_j = j
                                break
                        perm = _swap3(perm, bad_x, swap_j)
                    else:
                        perm = _swap3(perm, r0 & 7, (r0 >> 8) & 7)
            if filter_mode == 2:
                perm = (perm ^ r2) & 0xFFFFFF

            used = cons_cnt = invol_cnt = nonid = nonlin = moved_cnt = 0
            p_zero = _get3(perm, 0)
            for x in range(8):
                y = _get3(perm, x)
                used |= 1 << y
                if _pop32(x) == _pop32(y):
                    cons_cnt += 1
                if _get3(perm, y) == x:
                    invol_cnt += 1
                if y != x:
                    nonid = 1
                    moved_cnt += 1
                if 0 < x < 7:
                    y1 = _get3(perm, x ^ 1)
                    if (y ^ y1 ^ p_zero) != _get3(perm, 1):
                        nonlin = 1
                trace_acc0 = _sm64_mix(trace_acc0 ^ (((y + 1) << (x * 7)) & MASK64))
            bij = 1 if used == 0xFF else 0
            cons = 1 if cons_cnt == 8 else 0
            invol = 1 if invol_cnt == 8 else 0
            distinct_cnt = _pop32(used)
            gate_ok = 1 if (bij and nonid and (cons or (invol and nonlin))) else 0

            if distinct_cnt >= 2:
                inv_lo |= 1 << 0
                flags |= FL_MODEL_GE2 | FL_GPSYNC_T1
            if bij and nonid:
                inv_lo |= 1 << 5
                flags |= FL_REVERSIBLE
            if bij and cons and nonid:
                inv_lo |= 1 << 13
            if bij and invol and nonid:
                inv_lo |= 1 << 14
            if bij and nonlin:
                inv_lo |= 1 << 8
            if gate_ok:
                flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN

            soft_fitness_q10 = (distinct_cnt << 6) + (cons_cnt << 5) + (invol_cnt << 5) + (64 if nonid else 0) + (64 if nonlin else 0)
            param_shape = 1 | (1 << 8) | (n << 16) | (3 << 24) | (3 << 28)
            p0 = (n | (1 << 8) | (3 << 16) | (3 << 24) | (3 << 28)) | (inv_lo << 32)
            p1 = perm
            p2 = used | (distinct_cnt << 16) | (moved_cnt << 24)
            sym_bin = (bij << 3) | (cons << 2) | (invol << 1) | nonlin
            orb_cls = 2 if (invol and nonid) else (3 if bij else 1)
            quot_id = (1 + (cons << 1) + nonlin) if gate_ok else 0
            dyn_desc = sym_bin | (orb_cls << 8) | (quot_id << 16) | (gate_ok << 24)
            raw_comp_q10 = 1536
            eff_depth_q10 = (1024 + ((1 - cons) << 8) + ((1 - invol) << 8)) if gate_ok else 2816
            lag_qmin = 1 << 16
        else:
            n = 4 if stratum == 1 else 3
            sorts = 2 if stratum == 2 else 1
            ops = 3 if stratum == 2 else 2
            if stratum == 2:
                def_mask = 0xFFFFFFFE
                inv_lo |= 1 << 12
            tab1 = tab2 = utab = 0
            n2 = n * n

            if op_mode == 0:
                for a in range(n):
                    uv = ((r2 >> (a << 1)) & 3) if n == 4 else _rem3((r2 >> (a * 3)) & 7)
                    utab |= uv << (a << 1)
                for idx in range(n2):
                    raw1 = (r1 >> (idx * 3)) & 7
                    raw2 = (r3 >> (idx * 3)) & 7
                    v1 = (raw1 & 3) if n == 4 else _rem3(raw1)
                    v2 = (raw2 & 3) if n == 4 else _rem3(raw2)
                    tab1 |= v1 << (idx << 1)
                    tab2 |= v2 << (idx << 1)
            elif op_mode == 1:
                tab1, tab2, utab = par1_p1, par1_p2, par1_p3 & 0xFFFF
                which = _rem3(r0 & 0xFF)
                val = ((r0 >> 16) & 3) if n == 4 else _rem3((r0 >> 16) & 15)
                if which == 0:
                    idx = ((r0 >> 8) & 15) if n == 4 else _rem9_u16(r0 >> 8)
                    tab1 = _set2(tab1, idx, val)
                elif which == 1:
                    idx = ((r0 >> 8) & 15) if n == 4 else _rem9_u16(r0 >> 8)
                    tab2 = _set2(tab2, idx, val)
                else:
                    idx = ((r0 >> 8) & 3) if n == 4 else _rem3((r0 >> 8) & 15)
                    utab = _set2(utab, idx, val) & MASK32
            elif op_mode == 2:
                tab1, tab2, utab = par1_p1, par1_p2, par1_p3 & 0xFFFF
                i1 = (r0 & 15) if n == 4 else _rem9_u16(r0)
                i2 = ((r0 >> 8) & 15) if n == 4 else _rem9_u16(r0 >> 8)
                v1, v2 = _get2(tab1, i1), _get2(tab1, i2)
                tab1 = _set2(_set2(tab1, i1, v2), i2, v1)
                ua_i = ((r0 >> 16) & 3) if n == 4 else _rem3((r0 >> 16) & 15)
                ua_v = ((r0 >> 24) & 3) if n == 4 else _rem3((r0 >> 24) & 15)
                utab = _set2(utab, ua_i, ua_v) & MASK32
            elif op_mode == 3 and has_par2:
                tab1 = par1_p1 if (r0 & 1) else par2_p1
                tab2 = par1_p2 if (r0 & 2) else par2_p2
                utab = (par1_p3 if (r0 & 4) else par2_p3) & 0xFFFF
            else:
                tab1, tab2, utab = par1_p1, par1_p2, par1_p3 & 0xFFFF
                mode = r0 & 3
                if mode == 0:
                    fixed = False
                    for a in range(n):
                        if fixed:
                            break
                        for b in range(a + 1, n):
                            if _get2(tab1, a * n + b) != _get2(tab1, b * n + a):
                                tab1 = _set2(tab1, b * n + a, _get2(tab1, a * n + b))
                                fixed = True
                                break
                    if not fixed:
                        idx = ((r0 >> 8) & 15) if n == 4 else _rem9_u16(r0 >> 8)
                        val = ((r0 >> 16) & 3) if n == 4 else _rem3((r0 >> 16) & 15)
                        tab1 = _set2(tab1, idx, val)
                elif mode == 1:
                    fixed = False
                    for a in range(n):
                        if fixed:
                            break
                        ua = (utab >> (a << 1)) & 3
                        if ua >= n:
                            ua = 0
                        for b in range(n):
                            ub = (utab >> (b << 1)) & 3
                            if ub >= n:
                                ub = 0
                            ab = _get2(tab1, a * n + b)
                            if ab != _get2(tab1, ub * n + ua):
                                tab1 = _set2(tab1, ub * n + ua, ab)
                                fixed = True
                                break
                    if not fixed:
                        idx = ((r0 >> 8) & 3) if n == 4 else _rem3((r0 >> 8) & 15)
                        val = ((r0 >> 16) & 3) if n == 4 else _rem3((r0 >> 16) & 15)
                        utab = _set2(utab, idx, val) & MASK32
                else:
                    fixed = False
                    for a in range(n):
                        if fixed:
                            break
                        for b in range(n):
                            if fixed:
                                break
                            ab = _get2(tab1, a * n + b)
                            for c in range(n):
                                bc = _get2(tab1, b * n + c)
                                lhs = _get2(tab1, ab * n + c)
                                rhs = _get2(tab1, a * n + bc)
                                if lhs != rhs:
                                    tab1 = _set2(tab1, ab * n + c, rhs)
                                    fixed = True
                                    break
                    if not fixed:
                        idx = ((r0 >> 8) & 15) if n == 4 else _rem9_u16(r0 >> 8)
                        val = ((r0 >> 16) & 3) if n == 4 else _rem3((r0 >> 16) & 15)
                        tab1 = _set2(tab1, idx, val)

            if filter_mode == 2:
                s1 = s2 = su = 0
                for a in range(n):
                    if n == 4:
                        uv = ((utab >> (a << 1)) ^ (r4 >> (a << 1))) & 3
                    else:
                        uv = _rem3(((utab >> (a << 1)) & 3) + ((r4 >> (a * 3)) & 7))
                    su |= uv << (a << 1)
                for idx in range(n2):
                    v1 = _get2(tab1, idx)
                    v2 = _get2(tab2, idx)
                    if n == 4:
                        v1 = (v1 ^ ((r2 >> (idx << 1)) & 3)) & 3
                        v2 = (v2 ^ ((r3 >> (idx << 1)) & 3)) & 3
                    else:
                        v1 = _rem3(v1 + ((r2 >> (idx * 3)) & 7))
                        v2 = _rem3(v2 + ((r3 >> (idx * 3)) & 7))
                    s1 |= v1 << (idx << 1)
                    s2 |= v2 << (idx << 1)
                tab1, tab2, utab = s1 & MASK64, s2 & MASK64, su & MASK32

            if n == 3:
                for a in range(3):
                    if ((utab >> (a << 1)) & 3) >= 3:
                        utab = _set2(utab, a, 0) & MASK32
                for idx in range(9):
                    if _get2(tab1, idx) >= 3:
                        tab1 = _set2(tab1, idx, 0)
                    if _get2(tab2, idx) >= 3:
                        tab2 = _set2(tab2, idx, 0)

            out_mask = 0
            assoc = comm = idem = selfdist = distrib = exch = contrap = latin = 1
            has_unit = 0
            assoc_ok = comm_ok = contrap_ok = exch_ok = 0
            full_n = (1 << n) - 1
            for a in range(n):
                row_m = col_m = 0
                is_e = 1
                ua = (utab >> (a << 1)) & 3
                if _get2(tab1, a * n + a) != a:
                    idem = 0
                for b in range(n):
                    ab = _get2(tab1, a * n + b)
                    ba = _get2(tab1, b * n + a)
                    ub = (utab >> (b << 1)) & 3
                    out_mask |= 1 << ab
                    row_m |= 1 << ab
                    col_m |= 1 << ba
                    if ab == ba:
                        comm_ok += 1
                    else:
                        comm = 0
                    if ab != b or ba != b:
                        is_e = 0
                    if ab == _get2(tab1, ub * n + ua):
                        contrap_ok += 1
                    else:
                        contrap = 0
                    for c in range(n):
                        bc = _get2(tab1, b * n + c)
                        if _get2(tab1, ab * n + c) == _get2(tab1, a * n + bc):
                            assoc_ok += 1
                        else:
                            assoc = 0
                        ac = _get2(tab1, a * n + c)
                        if _get2(tab1, a * n + bc) != _get2(tab1, ab * n + ac):
                            selfdist = 0
                        if _get2(tab1, a * n + bc) == _get2(tab1, b * n + ac):
                            exch_ok += 1
                        else:
                            exch = 0
                        t2_ab = _get2(tab2, a * n + b)
                        t2_ac = _get2(tab2, a * n + c)
                        if _get2(tab2, a * n + bc) != _get2(tab1, t2_ab * n + t2_ac):
                            distrib = 0
                if row_m != full_n or col_m != full_n:
                    latin = 0
                if is_e:
                    has_unit = 1

            impl_res = 1
            u_bij = 0
            u_invol = 1
            u_nonid = 0
            top = n - 1
            for a in range(n):
                ua = (utab >> (a << 1)) & 3
                u_bij |= 1 << ua
                if ((utab >> (ua << 1)) & 3) != a:
                    u_invol = 0
                if ua != a:
                    u_nonid = 1
                if _get2(tab1, a * n + a) != top:
                    impl_res = 0
                if _get2(tab1, top * n + a) != a:
                    impl_res = 0
                for b in range(n):
                    if a != b and _get2(tab1, a * n + b) == top and _get2(tab1, b * n + a) == top:
                        impl_res = 0
            u_is_perm = 1 if u_bij == full_n else 0
            out_pop = _pop32(out_mask)
            nonconst = 1 if out_pop >= 2 else 0
            if nonconst:
                inv_lo |= 1 << 0
                flags |= FL_MODEL_GE2 | FL_GPSYNC_T1
            if assoc:
                inv_lo |= 1 << 1
            if comm:
                inv_lo |= 1 << 2
            if idem:
                inv_lo |= 1 << 3
            if has_unit:
                inv_lo |= 1 << 4
            if latin:
                inv_lo |= 1 << 5
            if selfdist:
                inv_lo |= 1 << 6
            if impl_res:
                inv_lo |= 1 << 7
            if out_pop == n:
                inv_lo |= 1 << 8
            if u_is_perm and u_nonid:
                inv_lo |= 1 << 9
            if exch:
                inv_lo |= 1 << 10
            if distrib:
                inv_lo |= 1 << 11
            if contrap and u_nonid:
                inv_lo |= 1 << 13
            if u_invol and u_nonid and u_is_perm:
                inv_lo |= 1 << 14

            bin_laws = (
                assoc + comm + idem + has_unit + latin + selfdist + exch + distrib
                + (contrap & u_nonid) + impl_res
            )
            gate_ok = 1 if (nonconst and (bin_laws >= 3 or (bin_laws >= 2 and u_is_perm and u_nonid and out_pop == n))) else 0
            if gate_ok:
                flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN

            best_trip = assoc_ok if assoc_ok > exch_ok else exch_ok
            best_pair = comm_ok if comm_ok > contrap_ok else contrap_ok
            soft_fitness_q10 = (best_trip << 4) + (best_pair << 4) + (bin_laws << 7) + (96 if (u_is_perm & u_nonid) else 0) + (out_pop << 5)
            param_shape = sorts | (ops << 8) | (n << 16) | (stratum << 24) | (stratum << 28)
            p0 = (n | (ops << 8) | (sorts << 16) | (stratum << 24) | (stratum << 28)) | (inv_lo << 32)
            p1 = tab1 & MASK64
            p2 = tab2 & MASK64
            p3 = utab & MASK64
            trace_acc0 = _sm64_mix(p1 ^ ((p2 << 1) & MASK64) ^ ((utab << 33) & MASK64))
            trace_acc1 = _sm64_mix(((inv_lo << 32) & MASK64) ^ out_mask ^ n)
            sym_bin = (comm << 3) | (assoc << 2) | (impl_res << 1) | (latin | selfdist)
            orb_cls = (1 + (bin_laws & 7)) if gate_ok else 0
            quot_id = (1 + (bin_laws & 15)) if gate_ok else 0
            dyn_desc = sym_bin | (orb_cls << 8) | (quot_id << 16) | (gate_ok << 24)
            raw_comp_q10 = (n * 512) + (ops * 256)
            eff_depth_q10 = (1024 + (n * 128)) if gate_ok else (3072 + (n * 256))
            lag_qmin = n << 16

    elif family_id == 1:
        if stratum == 0:
            k_in, k_out, q_cnt = 3, 2, 1
            tbl16 = r1 & 0xFFFF
            if op_mode == 1:
                tbl16 = _set2(par1_p1 & 0xFFFF, r0 & 7, (r0 >> 8) & 3) & 0xFFFF
            elif op_mode == 2:
                i1, i2 = r0 & 7, (r0 >> 8) & 7
                v1, v2 = _get2(par1_p1, i1), _get2(par1_p1, i2)
                tbl16 = _set2(_set2(par1_p1 & 0xFFFF, i1, v2), i2, v1) & 0xFFFF
            elif op_mode == 3 and has_par2:
                t = 0
                for x in range(8):
                    t = _set2(t, x, _get2(par1_p1, x) if ((r0 >> x) & 1) else _get2(par2_p1, x))
                tbl16 = t & 0xFFFF
            elif op_mode == 4:
                t = par1_p1 & 0xFFFF
                fixed = False
                for x in range(8):
                    if fixed:
                        break
                    y = _get2(t, x)
                    xrot = ((x << 1) & 6) | ((x >> 2) & 1)
                    xswp = (x & 4) | ((x & 1) << 1) | ((x >> 1) & 1)
                    if y != _get2(t, xrot):
                        t = _set2(t, xrot, y)
                        fixed = True
                    elif y != _get2(t, xswp):
                        t = _set2(t, xswp, y)
                        fixed = True
                if not fixed:
                    seen = 0
                    for x in range(8):
                        seen |= 1 << _get2(t, x)
                    if seen != 0xF:
                        miss = _ctz32((~seen) & 0xF)
                        t = _set2(t, r0 & 7, miss)
                    else:
                        i1, i2 = r0 & 7, (r0 >> 8) & 7
                        v1, v2 = _get2(t, i1), _get2(t, i2)
                        t = _set2(_set2(t, i1, v2), i2, v1)
                tbl16 = t & 0xFFFF
            if filter_mode == 2:
                tbl16 = (tbl16 ^ (r2 & 0xFFFF)) & 0xFFFF

            sym_cnt = mono_cnt = out_seen = 0
            for x in range(8):
                y = (tbl16 >> (x << 1)) & 3
                out_seen |= 1 << y
                xrot = ((x << 1) & 6) | ((x >> 2) & 1)
                xswp = (x & 4) | ((x & 1) << 1) | ((x >> 1) & 1)
                if y == ((tbl16 >> (xrot << 1)) & 3):
                    sym_cnt += 1
                if y == ((tbl16 >> (xswp << 1)) & 3):
                    sym_cnt += 1
                for b in range(3):
                    if ((x >> b) & 1) == 0:
                        y_hi = (tbl16 >> ((x | (1 << b)) << 1)) & 3
                        if y_hi >= y:
                            mono_cnt += 1
                trace_acc0 = _sm64_mix(trace_acc0 ^ (((y + 1) << (x * 6)) & MASK64))
            sym_in = 1 if sym_cnt == 16 else 0
            surj_cnt = _pop32(out_seen)
            surj4 = 1 if surj_cnt == 4 else 0
            mono_all = 1 if mono_cnt == 12 else 0
            nonconst = 1 if surj_cnt >= 2 else 0
            gate_ok = 1 if (sym_in and surj4) else 0

            if nonconst:
                inv_lo |= 1 << 0
                flags |= FL_MODEL_GE2 | FL_GPSYNC_T1
            if sym_in:
                inv_lo |= 1 << 2
            if surj4:
                inv_lo |= 1 << 1
            if mono_all:
                inv_lo |= 1 << 3
            if gate_ok:
                flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN

            soft_fitness_q10 = (sym_cnt << 5) + (surj_cnt << 7) + (mono_cnt << 4)
            param_shape = k_in | (k_out << 8) | (q_cnt << 16) | (0 << 24) | (0 << 28)
            p0 = param_shape | (inv_lo << 32)
            p1 = tbl16
            dyn_desc = (
                ((sym_in << 2) | (surj4 << 1) | mono_all)
                | (((2 + mono_all) if gate_ok else 1) << 8)
                | (((2 + mono_all) if gate_ok else 0) << 16)
                | (gate_ok << 24)
            )
            raw_comp_q10 = 1280
            eff_depth_q10 = (1024 + ((12 - mono_cnt) << 5)) if gate_ok else 2560
            lag_qmin = 1 << 16
        elif stratum == 1:
            k_in, k_out = 1, 1
            dir_flag = r0 & 1
            q_cnt = 2 + _rem7_u16(r0 >> 1)
            t_b0 = t_b1 = o_b0 = o_b1 = 0
            if op_mode == 0:
                for q in range(q_cnt):
                    qn0 = _mod_small((r1 >> (q << 2)) & 15, q_cnt)
                    qn1 = _mod_small((r2 >> (q << 2)) & 15, q_cnt)
                    t_b0 |= qn0 << (q << 2)
                    t_b1 |= qn1 << (q << 2)
                qmask = (1 << q_cnt) - 1
                o_b0 = r3 & qmask
                o_b1 = (r3 >> 16) & qmask
            else:
                q_cnt = (par1_ps >> 16) & 0xFF
                if q_cnt < 2 or q_cnt > 8:
                    q_cnt = 5
                dir_flag = (par1_ps >> 24) & 1
                qmask = (1 << q_cnt) - 1
                t_b0, t_b1 = par1_p1, par1_p2
                o_b0 = par1_p3 & qmask
                o_b1 = (par1_p3 >> 16) & qmask
                if op_mode == 1:
                    q = _mod_small((r0 >> 4) & 31, q_cnt)
                    w = (r0 >> 10) & 3
                    nv = _mod_small((r0 >> 14) & 31, q_cnt)
                    if w == 0:
                        t_b0 = _set4(t_b0, q, nv)
                    elif w == 1:
                        t_b1 = _set4(t_b1, q, nv)
                    elif w == 2:
                        o_b0 ^= 1 << q
                    else:
                        o_b1 ^= 1 << q
                elif op_mode == 2:
                    q1 = _mod_small((r0 >> 4) & 31, q_cnt)
                    q2 = _mod_small((r0 >> 10) & 31, q_cnt)
                    nv = _mod_small((r0 >> 16) & 31, q_cnt)
                    if r0 & 1:
                        t_b0 = _set4(t_b0, q1, nv)
                    else:
                        t_b1 = _set4(t_b1, q1, nv)
                    if r0 & 2:
                        o_b0 ^= 1 << q2
                    else:
                        o_b1 ^= 1 << q2
                elif op_mode == 3 and has_par2 and (((par2_ps >> 16) & 0xFF) == q_cnt):
                    t_b0 = par1_p1 if (r0 & 1) else par2_p1
                    t_b1 = par1_p2 if (r0 & 2) else par2_p2
                    o_b0 = (par1_p3 if (r0 & 4) else par2_p3) & qmask
                    o_b1 = ((par1_p3 if (r0 & 8) else par2_p3) >> 16) & qmask
                else:
                    if (o_b0 & 1) != 0:
                        o_b0 &= ~1 & MASK32
                    elif _get4(t_b0, 0) != 0:
                        t_b0 = _set4(t_b0, 0, 0)
                    else:
                        q = _mod_small((r0 >> 4) & 31, q_cnt)
                        nv = _mod_small((r0 >> 12) & 31, q_cnt)
                        if r0 & 1:
                            t_b0 = _set4(t_b0, q, nv)
                            o_b0 ^= 1 << q
                        else:
                            t_b1 = _set4(t_b1, q, nv)
                            o_b1 ^= 1 << q
            if filter_mode == 2:
                s0 = s1 = 0
                for q in range(q_cnt):
                    s0 |= _mod_small(_get4(t_b0, q) ^ ((r2 >> (q << 2)) & 15), q_cnt) << (q << 2)
                    s1 |= _mod_small(_get4(t_b1, q) ^ ((r3 >> (q << 2)) & 15), q_cnt) << (q << 2)
                qmask = (1 << q_cnt) - 1
                t_b0, t_b1 = s0 & MASK64, s1 & MASK64
                o_b0 = (o_b0 ^ (r4 & MASK32)) & qmask
                o_b1 = (o_b1 ^ ((r4 >> 16) & MASK32)) & qmask

            vis_all = 0
            y0, vis_all = _eval_transducer_12(q_cnt, dir_flag, t_b0, t_b1, o_b0, o_b1, 0, vis_all)
            y1, vis_all = _eval_transducer_12(q_cnt, dir_flag, t_b0, t_b1, o_b0, o_b1, 1, vis_all)
            hom_bits = exact_pairs = 0
            pairs10 = ((1, 1), (1, 2), (3, 5), (7, 11), (13, 29), (41, 67), (99, 157), (211, 331), (17, 255), (85, 170))
            for k, (ak, bk) in enumerate(pairs10):
                ya, vis_all = _eval_transducer_12(q_cnt, dir_flag, t_b0, t_b1, o_b0, o_b1, ak, vis_all)
                yb, vis_all = _eval_transducer_12(q_cnt, dir_flag, t_b0, t_b1, o_b0, o_b1, bk, vis_all)
                yab, vis_all = _eval_transducer_12(q_cnt, dir_flag, t_b0, t_b1, o_b0, o_b1, ak + bk, vis_all)
                diff = (yab ^ ((ya + yb) & 0xFFF)) & 0xFFF
                hom_bits += 12 - _pop32(diff)
                if diff == 0:
                    exact_pairs += 1
                trace_acc0 = _sm64_mix(trace_acc0 ^ ((yab << (k * 4)) & MASK64))
            q_reach = _pop32(vis_all)
            nontriv = 1 if (y1 > 2 and (y1 & (y1 - 1)) != 0) else 0
            exact_add = 1 if (y0 == 0 and exact_pairs == 10 and q_reach >= 2 and nontriv) else 0
            nonconst = 1 if (q_reach >= 2 and y1 != y0) else 0

            if nonconst:
                inv_lo |= 1 << 0
                flags |= FL_MODEL_GE2 | FL_GPSYNC_T1
            if exact_add:
                inv_lo |= (1 << 1) | (1 << 3)
                flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN | FL_REVERSIBLE

            raw_fit = (128 if y0 == 0 else 0) + (hom_bits << 3) + (q_reach << 5)
            soft_fitness_q10 = raw_fit if nontriv else (raw_fit >> 1)
            param_shape = k_in | (k_out << 8) | (q_cnt << 16) | (dir_flag << 24) | (1 << 28)
            p0 = param_shape | (inv_lo << 32)
            p1, p2 = t_b0 & MASK64, t_b1 & MASK64
            p3 = (o_b0 | (o_b1 << 16) | ((y1 & 0xFFFF) << 32) | (q_reach << 48)) & MASK64
            trace_acc1 = _sm64_mix(p1 ^ p2 ^ p3)
            sym_bin = (exact_add << 2) | (dir_flag << 1) | (1 if q_reach >= 3 else 0)
            dyn_desc = sym_bin | ((y1 & 15) << 8) | ((q_reach if exact_add else 0) << 16) | (exact_add << 24)
            raw_comp_q10 = 1024 + (q_cnt * 128)
            eff_depth_q10 = (1024 + (q_reach * 64)) if exact_add else (3072 + (q_cnt * 128))
            lag_qmin = q_reach << 16
        elif stratum == 2:
            k_in, k_out, q_cnt = 4, 2, 3
            t_tbl = w_tbl = 0
            if op_mode == 0:
                for idx in range(9):
                    tv = _rem3((r1 >> (idx * 3)) & 7)
                    wv = _rem3((r2 >> (idx * 3)) & 7)
                    t_tbl |= tv << (idx << 1)
                    w_tbl |= wv << (idx << 1)
            elif op_mode == 1:
                t_tbl, w_tbl = par1_p1 & 0x3FFFF, par1_p2 & 0x3FFFF
                idx = _rem9_u16(r0)
                val = _rem3((r0 >> 8) & 15)
                if r0 & 0x1000:
                    t_tbl = _set2(t_tbl, idx, val)
                else:
                    w_tbl = _set2(w_tbl, idx, val)
            elif op_mode == 2:
                t_tbl, w_tbl = par1_p1 & 0x3FFFF, par1_p2 & 0x3FFFF
                idx = _rem9_u16(r0)
                t_tbl = _set2(t_tbl, idx, _rem3((r0 >> 8) & 15))
                w_tbl = _set2(w_tbl, idx, _rem3((r0 >> 12) & 15))
            elif op_mode == 3 and has_par2:
                for idx in range(9):
                    pick = (r0 >> idx) & 1
                    t_tbl = _set2(t_tbl, idx, _get2(par1_p1 if pick else par2_p1, idx))
                    w_tbl = _set2(w_tbl, idx, _get2(par1_p2 if pick else par2_p2, idx))
            else:
                t_tbl, w_tbl = par1_p1 & 0x3FFFF, par1_p2 & 0x3FFFF
                fixed = False
                for a in range(3):
                    if fixed:
                        break
                    for b in range(3):
                        idx = a * 3 + b
                        s = (a - 1) + (b - 1)
                        tv = _get2(t_tbl, idx) - 1
                        wv = _get2(w_tbl, idx) - 1
                        if 2 * tv + wv != s:
                            cand_t = _rem3(r0 & 15) - 1
                            cand_w = s - 2 * cand_t
                            if cand_w < -1 or cand_w > 1:
                                cand_t = 1 if s >= 1 else (-1 if s <= -1 else 0)
                                cand_w = s - 2 * cand_t
                            t_tbl = _set2(t_tbl, idx, cand_t + 1)
                            w_tbl = _set2(w_tbl, idx, cand_w + 1)
                            fixed = True
                            break
                if not fixed:
                    idx = _rem9_u16(r0 >> 8)
                    t_tbl = _set2(t_tbl, idx, _rem3((r0 >> 16) & 15))

            if filter_mode == 2:
                st = sw = 0
                for idx in range(9):
                    st = _set2(st, idx, _rem3(_get2(t_tbl, idx) + ((r3 >> (idx * 3)) & 7)))
                    sw = _set2(sw, idx, _rem3(_get2(w_tbl, idx) + ((r4 >> (idx * 3)) & 7)))
                t_tbl, w_tbl = st, sw
            for idx in range(9):
                if _get2(t_tbl, idx) >= 3:
                    t_tbl = _set2(t_tbl, idx, 0)
                if _get2(w_tbl, idx) >= 3:
                    w_tbl = _set2(w_tbl, idx, 0)

            cons_ok = sym_ok = ext_ok = t_mask = w_mask = 0
            for a in range(3):
                for b in range(3):
                    idx = a * 3 + b
                    et, ew = _get2(t_tbl, idx), _get2(w_tbl, idx)
                    t_mask |= 1 << et
                    w_mask |= 1 << ew
                    s = (a - 1) + (b - 1)
                    tv, wv = et - 1, ew - 1
                    if 2 * tv + wv == s:
                        cons_ok += 1
                    if et == _get2(t_tbl, b * 3 + a) and ew == _get2(w_tbl, b * 3 + a):
                        sym_ok += 1
                    if (s == 2 and tv == 1 and wv == 0) or (s == -2 and tv == -1 and wv == 0):
                        ext_ok += 1
                    trace_acc0 = _sm64_mix(trace_acc0 ^ (((et | (ew << 2)) << (idx * 4)) & MASK64))
            t_pop, w_pop = _pop32(t_mask), _pop32(w_mask)
            nonconst = 1 if (t_pop >= 2 or w_pop >= 2) else 0
            gate_ok = 1 if (cons_ok == 9 and ext_ok == 2 and (t_mask & 5) == 5 and w_pop >= 2) else 0

            if nonconst:
                inv_lo |= 1 << 0
                flags |= FL_MODEL_GE2 | FL_GPSYNC_T1
            if cons_ok == 9:
                inv_lo |= 1 << 1
            if gate_ok:
                inv_lo |= (1 << 2) | (1 << 4)
                flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN | FL_CONFLUENT

            soft_fitness_q10 = (cons_ok * 80) + (sym_ok << 4) + (ext_ok << 6) + ((t_pop + w_pop) << 5)
            param_shape = k_in | (k_out << 8) | (q_cnt << 16) | (0 << 24) | (2 << 28)
            p0 = param_shape | (inv_lo << 32)
            p1, p2 = t_tbl & MASK64, w_tbl & MASK64
            p3 = cons_ok | (ext_ok << 8) | (sym_ok << 16)
            trace_acc1 = _sm64_mix(p1 ^ ((p2 << 20) & MASK64))
            dyn_desc = (
                ((gate_ok << 2) | ((1 if cons_ok == 9 else 0) << 1) | nonconst)
                | ((3 if gate_ok else 1) << 8)
                | ((3 if gate_ok else 0) << 16)
                | (gate_ok << 24)
            )
            raw_comp_q10 = 1536
            eff_depth_q10 = 1024 if gate_ok else 3072
            lag_qmin = 1 | (3 << 16)
        else:
            k_in, k_out, q_cnt = 3, 3, 1
            perm = r1 & 0xFFFFFF
            if op_mode == 1:
                perm = _set3(par1_p1 & 0xFFFFFF, r0 & 7, (r0 >> 8) & 7)
            elif op_mode == 2:
                perm = _swap3(par1_p1 & 0xFFFFFF, r0 & 7, (r0 >> 8) & 7)
            elif op_mode == 3 and has_par2:
                perm = 0
                for x in range(8):
                    perm = _set3(perm, x, _get3(par1_p1, x) if ((r0 >> x) & 1) else _get3(par2_p1, x))
            elif op_mode == 4:
                perm = par1_p1 & 0xFFFFFF
                seen = 0
                dup_x = 8
                for x in range(8):
                    y = _get3(perm, x)
                    if seen & (1 << y):
                        if dup_x == 8:
                            dup_x = x
                    seen |= 1 << y
                if dup_x < 8 and seen != 0xFF:
                    perm = _set3(perm, dup_x, _ctz32((~seen) & 0xFF))
                else:
                    perm = _swap3(perm, r0 & 7, (r0 >> 8) & 7)
            if filter_mode == 2:
                perm = (perm ^ r2) & 0xFFFFFF

            used = cons_cnt = invol_cnt = nonid = 0
            for x in range(8):
                y = _get3(perm, x)
                used |= 1 << y
                if _pop32(x) == _pop32(y):
                    cons_cnt += 1
                if _get3(perm, y) == x:
                    invol_cnt += 1
                if y != x:
                    nonid = 1
                trace_acc0 = _sm64_mix(trace_acc0 ^ (((y + 1) << (x * 6)) & MASK64))
            bij = 1 if used == 0xFF else 0
            cons = 1 if cons_cnt == 8 else 0
            invol = 1 if invol_cnt == 8 else 0
            gate_ok = 1 if (bij and nonid and (cons or invol)) else 0
            if _pop32(used) >= 2:
                inv_lo |= 1
                flags |= FL_MODEL_GE2 | FL_GPSYNC_T1
            if gate_ok:
                inv_lo |= 1 << 13
                flags |= FL_REVERSIBLE | FL_GPSYNC_T2 | FL_GATE_T_DYN
            soft_fitness_q10 = (_pop32(used) << 6) + (cons_cnt << 5) + (invol_cnt << 5)
            param_shape = k_in | (k_out << 8) | (q_cnt << 16) | (0 << 24) | (3 << 28)
            p0 = param_shape | (inv_lo << 32)
            p1 = perm
            dyn_desc = ((bij << 2) | (cons << 1) | invol) | ((2 if bij else 1) << 8) | ((2 if gate_ok else 0) << 16) | (gate_ok << 24)
            raw_comp_q10 = 1536
            eff_depth_q10 = 1280 if gate_ok else 2816
            lag_qmin = 1 << 16

    elif family_id == 2:
        rule_type = stratum
        rule_word = 0
        is_rev = is_cons = non_triv = gate_ok = 0
        if rule_type == 0:
            eca = r0 & 0xFF
            if op_mode in (1, 4):
                eca = (par1_p1 & 0xFF) ^ (1 << (r0 & 7))
            elif op_mode == 2:
                eca = (par1_p1 & 0xFF) ^ (1 << (r0 & 7)) ^ (1 << ((r0 >> 8) & 7))
            elif op_mode == 3 and has_par2:
                eca = ((par1_p1 & 0x0F) | (par2_p1 & 0xF0)) & 0xFF
            if filter_mode == 2:
                eca = (eca ^ (r2 & 0xFF)) & 0xFF
            rule_word = eca
            cons_steps = 0
            st_end = 0
            triv_shift = 1 if eca in (0, 255, 0xAA, 0xCC, 0xF0, 0x55, 0x33, 0x0F) else 0
            for t in range(2):
                st0 = 0x0000000100010001 if t == 0 else 0x13579BDF2468ACE0
                st = st0
                pc0 = _pop64(st0)
                for _ in range(16):
                    st = _eval_eca8_ring(eca, st)
                    if _pop64(st) == pc0:
                        cons_steps += 1
                    trace_acc0 = _sm64_mix(trace_acc0 ^ st)
                if st != st0 and st != 0 and st != MASK64:
                    non_triv = 1
                st_end = st
            is_cons = 1 if cons_steps == 32 else 0
            gate_ok = 1 if (non_triv and is_cons and not triv_shift) else 0
            soft_fitness_q10 = (cons_steps << 4) + (128 if non_triv else 0) + (0 if triv_shift else 128)
            p2, p3 = cons_steps, st_end
        elif rule_type == 1:
            r16 = r0 & 0xFFFF
            if op_mode == 1:
                r16 = (par1_p1 & 0xFFFF) ^ (1 << (r0 & 15))
            elif op_mode == 2:
                r16 = (par1_p1 & 0xFFFF) ^ (1 << (r0 & 15)) ^ (1 << ((r0 >> 8) & 15))
            elif op_mode == 3 and has_par2:
                r16 = ((par1_p1 & 0x00FF) | (par2_p1 & 0xFF00)) & 0xFFFF
            elif op_mode == 4:
                r16 = par1_p1 & 0xFFFF
                fixed = False
                for k in range(8):
                    if ((r16 >> k) & 1) == ((r16 >> (k + 8)) & 1):
                        r16 ^= 1 << (k + 8)
                        fixed = True
                        break
                if not fixed:
                    r16 ^= 1 << (r0 & 7)
            if filter_mode == 2:
                r16 = (r16 ^ (r2 & 0xFFFF)) & 0xFFFF
            rule_word = r16
            lo8 = r16 & 0xFF
            hi8 = (r16 >> 8) & 0xFF
            inj_cnt = _pop32((lo8 ^ hi8) & 0xFF)
            triv_lo = 1 if lo8 in (0, 255, 0xAA, 0xCC, 0xF0, 0x55, 0x33, 0x0F) else 0
            st0, prev0 = 0x0000000100010001, 0x8000000000000010
            st, prev = st0, prev0
            for _ in range(16):
                f0 = _eval_eca8_ring(lo8, st)
                f1 = _eval_eca8_ring(hi8, st)
                nxt = ((f0 & (~prev & MASK64)) | (f1 & prev)) & MASK64
                prev, st = st, nxt
                trace_acc0 = _sm64_mix(trace_acc0 ^ st)
            if st != st0 and st != 0 and st != MASK64:
                non_triv = 1
            if inj_cnt == 8:
                bs, bnext = prev, st
                for _ in range(16):
                    f0 = _eval_eca8_ring(lo8, bs)
                    bprev = (f0 ^ bnext) & MASK64
                    bnext, bs = bs, bprev
                if bs == prev0 and bnext == st0:
                    is_rev = 1
            gate_ok = 1 if (is_rev and non_triv and not triv_lo) else 0
            soft_fitness_q10 = (inj_cnt << 6) + (128 if non_triv else 0) + (0 if triv_lo else 128)
            p2, p3 = prev, st
        elif rule_type == 2:
            mtab = r1
            if op_mode == 1:
                mtab = _set4(par1_p1, r0 & 15, (r0 >> 8) & 15)
            elif op_mode == 2:
                mtab = _swap4(par1_p1, r0 & 15, (r0 >> 8) & 15)
            elif op_mode == 3 and has_par2:
                mtab = (par1_p1 & 0x00000000FFFFFFFF) | (par2_p1 & 0xFFFFFFFF00000000)
            elif op_mode == 4:
                mtab = par1_p1
                seen = 0
                dup_x = 16
                for x in range(16):
                    y = _get4(mtab, x)
                    if seen & (1 << y):
                        if dup_x == 16:
                            dup_x = x
                    seen |= 1 << y
                if dup_x < 16 and seen != 0xFFFF:
                    mtab = _set4(mtab, dup_x, _ctz32((~seen) & 0xFFFF))
                else:
                    mtab = _swap4(mtab, r0 & 15, (r0 >> 8) & 15)
            if filter_mode == 2:
                mtab = (mtab ^ r2) & MASK64
            rule_word = mtab
            inv_mtab = used = cons_cnt = 0
            for x in range(16):
                y = _get4(mtab, x)
                used |= 1 << y
                inv_mtab = _set4(inv_mtab, y, x)
                if _pop32(x) == _pop32(y):
                    cons_cnt += 1
                if y != x:
                    non_triv = 1
            img_sz = _pop32(used)
            is_cons = 1 if cons_cnt == 16 else 0
            st0 = 0x123456789ABCDEF0
            st = st0
            for step in range(16):
                cur = ((st >> 2) | ((st << 62) & MASK64)) if (step & 1) else st
                nxt = 0
                for blk in range(16):
                    nib = (cur >> (blk << 2)) & 15
                    nxt |= _get4(mtab, nib) << (blk << 2)
                st = (((nxt << 2) & MASK64) | (nxt >> 62)) if (step & 1) else nxt
                trace_acc0 = _sm64_mix(trace_acc0 ^ st)
            st_fwd = st
            if used == 0xFFFF:
                for rstep in range(16, 0, -1):
                    step = rstep - 1
                    cur = ((st >> 2) | ((st << 62) & MASK64)) if (step & 1) else st
                    prv = 0
                    for blk in range(16):
                        nib = (cur >> (blk << 2)) & 15
                        prv |= _get4(inv_mtab, nib) << (blk << 2)
                    st = (((prv << 2) & MASK64) | (prv >> 62)) if (step & 1) else prv
                if st == st0 and st_fwd != st0:
                    is_rev = 1
            gate_ok = 1 if (is_rev and non_triv) else 0
            soft_fitness_q10 = (img_sz << 5) + (cons_cnt << 4) + (64 if non_triv else 0)
            p2 = inv_mtab if used == 0xFFFF else 0
            p3 = st_fwd
        else:
            btab = r1 & 0xFFFFFF
            if op_mode == 1:
                btab = _set3(par1_p1 & 0xFFFFFF, r0 & 7, (r0 >> 8) & 7)
            elif op_mode == 2:
                btab = _swap3(par1_p1 & 0xFFFFFF, r0 & 7, (r0 >> 8) & 7)
            elif op_mode == 3 and has_par2:
                btab = (par1_p1 & 0xFFF) | (par2_p1 & 0xFFF000)
            elif op_mode == 4:
                btab = par1_p1 & 0xFFFFFF
                seen = 0
                dup_x = 8
                for x in range(8):
                    y = _get3(btab, x)
                    if seen & (1 << y):
                        if dup_x == 8:
                            dup_x = x
                    seen |= 1 << y
                if dup_x < 8 and seen != 0xFF:
                    btab = _set3(btab, dup_x, _ctz32((~seen) & 0xFF))
                else:
                    btab = _swap3(btab, r0 & 7, (r0 >> 8) & 7)
            if filter_mode == 2:
                btab = (btab ^ r2) & 0xFFFFFF
            rule_word = btab
            used = cons_cnt = 0
            for x in range(8):
                y = _get3(btab, x)
                used |= 1 << y
                if _pop32(x) == _pop32(y):
                    cons_cnt += 1
                if y != x:
                    non_triv = 1
                trace_acc0 = _sm64_mix(trace_acc0 ^ (((y + 1) << (x * 6)) & MASK64))
            is_rev = 1 if (used == 0xFF and non_triv) else 0
            is_cons = 1 if cons_cnt == 8 else 0
            gate_ok = 1 if (is_rev and non_triv) else 0
            soft_fitness_q10 = (_pop32(used) << 6) + (cons_cnt << 5)
            p2, p3 = used, trace_acc0

        if non_triv:
            inv_lo |= 1
            flags |= FL_MODEL_GE2 | FL_GPSYNC_T1
        if is_rev and non_triv:
            inv_lo |= (1 << 1) | (1 << 13)
            flags |= FL_REVERSIBLE
        if is_cons and non_triv:
            inv_lo |= 1 << 2
        if gate_ok:
            flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN
        param_shape = 64 | (rule_type << 8) | ((2 if is_rev else 1) << 16) | (stratum << 24) | (stratum << 28)
        p0 = param_shape | (inv_lo << 32)
        p1 = rule_word & MASK64
        trace_acc1 = _sm64_mix(p1 ^ (p3 & MASK64))
        sym_bin = (is_rev << 2) | (is_cons << 1) | non_triv
        orb_cls = (3 + is_rev + is_cons) if gate_ok else (1 if non_triv else 0)
        quot_id = (2 + is_cons) if gate_ok else 0
        dyn_desc = sym_bin | (orb_cls << 8) | (quot_id << 16) | (gate_ok << 24)
        raw_comp_q10 = 1536 if rule_type == 2 else 1280
        eff_depth_q10 = (1024 if is_cons else 1280) if gate_ok else 3072
        lag_qmin = (1 if is_rev else 2) << 16

    elif family_id == 3:
        num_agents = 3 + stratum
        n_pairs = min(16, (num_agents * (num_agents + 1)) >> 1)
        rtable = 0
        if op_mode == 0:
            for p in range(n_pairs):
                act = _rem5(((r1 >> (p * 3)) & 7) ^ ((r2 >> (p << 1)) & 3))
                rtable |= act << (p << 2)
        elif op_mode == 1:
            pi = _mod_small(r0 & 63, n_pairs)
            nv = _rem5((r0 >> 8) & 15)
            rtable = _set4(par1_p1, pi, nv)
        elif op_mode == 2:
            p_a = _mod_small(r0 & 63, n_pairs)
            p_b = _mod_small((r0 >> 8) & 63, n_pairs)
            rtable = _swap4(par1_p1, p_a, p_b)
        elif op_mode == 3 and has_par2:
            for p in range(n_pairs):
                rtable = _set4(rtable, p, _get4(par1_p1 if ((r0 >> p) & 1) else par2_p1, p))
        else:
            rtable = par1_p1
            fixed = False
            for a in range(num_agents):
                pi = inet_pair_idx(a, a, num_agents)
                if pi < n_pairs and _get4(rtable, pi) >= 3:
                    rtable = _set4(rtable, pi, 0 if (r0 & 1) else 2)
                    fixed = True
                    break
            if not fixed:
                pi = _mod_small((r0 >> 4) & 63, n_pairs)
                rtable = _set4(rtable, pi, _rem5((r0 >> 12) & 15))
        if filter_mode == 2:
            sr = 0
            for p in range(n_pairs):
                sr = _set4(sr, p, _rem5(_get4(rtable, p) + ((r3 >> (p * 3)) & 7)))
            rtable = sr
        for p in range(n_pairs):
            if _get4(rtable, p) >= 5:
                rtable = _set4(rtable, p, _rem5(_get4(rtable, p)))

        net1 = inet_mk_tok(2, 0, 1) | (inet_mk_tok(2, 1, 2) << 8) | (inet_mk_tok(2, 0, 2) << 16)
        net2 = inet_mk_tok(2, 1, 1) | (inet_mk_tok(2, 0, num_agents - 1) << 8) | (inet_mk_tok(2, 2, num_agents - 1) << 16)
        t1L, s1L, u1L, nf1L, c1L = inet_simulate(rtable, num_agents, net1, False)
        t1R, s1R, u1R, nf1R, c1R = inet_simulate(rtable, num_agents, net1, True)
        t2L, s2L, u2L, nf2L, c2L = inet_simulate(rtable, num_agents, net2, False)
        t2R, s2R, u2R, nf2R, c2R = inet_simulate(rtable, num_agents, net2, True)

        term_cnt = int(t1L) + int(t1R) + int(t2L) + int(t2R)
        conf1 = 1 if (t1L and t1R and nf1L == nf1R and c1L == c1R) else 0
        conf2 = 1 if (t2L and t2R and nf2L == nf2R and c2L == c2R) else 0
        confluent = 1 if (conf1 and conf2) else 0
        used_acts = u1L | u2L
        has_3acts = 1 if ((used_acts & 7) == 7) else 0
        tot_steps = s1L + s2L

        eraser_id = 0xFF
        best_er_score = 0
        for e in range(num_agents):
            er_ok = some_er = 0
            for x in range(num_agents):
                pi = inet_pair_idx(e, x, num_agents)
                act = _get4(rtable, pi) if pi < n_pairs else 5
                if act in (0, 2):
                    er_ok += 1
                if x != e and act == 2:
                    some_er = 1
            if er_ok > best_er_score:
                best_er_score = er_ok
            if er_ok == num_agents and some_er and eraser_id == 0xFF:
                eraser_id = e
        has_gd = 0
        for g in range(num_agents):
            if has_gd:
                break
            pg = inet_pair_idx(g, g, num_agents)
            if pg < n_pairs and _get4(rtable, pg) == 0:
                for d in range(num_agents):
                    if d != g:
                        pd = inet_pair_idx(g, d, num_agents)
                        if pd < n_pairs and _get4(rtable, pd) == 1:
                            has_gd = 1
                            break
        non_triv = 1 if (_pop32(used_acts) >= 2 and rtable != 0) else 0
        gate_ok = 1 if (confluent and has_3acts and eraser_id < num_agents and has_gd and tot_steps >= 6) else 0

        if non_triv:
            inv_lo |= 1
            flags |= FL_MODEL_GE2 | FL_GPSYNC_T1
        if confluent:
            inv_lo |= 1 << 4
        if gate_ok:
            inv_lo |= 1 << 1
            flags |= FL_CONFLUENT | FL_GPSYNC_T2 | FL_GATE_T_DYN

        soft_fitness_q10 = (term_cnt << 6) + ((conf1 + conf2) << 7) + (_pop32(used_acts & 7) << 6) + (best_er_score << 5) + (96 if has_gd else 0)
        param_shape = num_agents | (2 << 8) | (16 << 16) | (stratum << 24) | (stratum << 28)
        p0 = param_shape | (inv_lo << 32)
        p1 = rtable & MASK64
        p2 = (tot_steps | (used_acts << 16) | ((eraser_id & 0xFF) << 24) | ((nf1L & MASK32) << 32)) & MASK64
        p3 = nf2L & MASK64
        trace_acc0 = _sm64_mix(nf1L ^ nf2L ^ ((tot_steps << 40) & MASK64))
        trace_acc1 = _sm64_mix(p1 ^ ((used_acts << 32) & MASK64))
        sym_bin = (confluent << 2) | (has_3acts << 1) | has_gd
        orb_cls = (2 + (num_agents & 3)) if gate_ok else 0
        quot_id = num_agents if gate_ok else 0
        dyn_desc = sym_bin | (orb_cls << 8) | (quot_id << 16) | (gate_ok << 24)
        raw_comp_q10 = 1024 + (num_agents * 192)
        eff_depth_q10 = (1024 + (num_agents * 96)) if gate_ok else 3072
        lag_qmin = num_agents << 16

    else:
        dim_d = 1 + stratum
        ap_u = r0 & 7
        an_u = (r0 >> 3) & 7
        sr = (r0 >> 6) & 3
        bp_u = (r0 >> 8) & 15
        bn_u = (r0 >> 12) & 15
        th_u = (r0 >> 16) & 7
        cc_u = (r0 >> 19) & 7
        if op_mode >= 1:
            ap_u = par1_p1 & 7
            an_u = (par1_p1 >> 4) & 7
            sr = (par1_p1 >> 8) & 3
            bp_u = (par1_p1 >> 12) & 15
            bn_u = (par1_p1 >> 16) & 15
            th_u = (par1_p1 >> 20) & 7
            cc_u = (par1_p1 >> 24) & 7
            if op_mode == 1:
                f = _rem7_u16(r1)
                if f == 0:
                    ap_u = r0 & 7
                elif f == 1:
                    an_u = (r0 >> 3) & 7
                elif f == 2:
                    sr = (r0 >> 6) & 3
                elif f == 3:
                    bp_u = (r0 >> 8) & 15
                elif f == 4:
                    bn_u = (r0 >> 12) & 15
                elif f == 5:
                    th_u = (r0 >> 16) & 7
                else:
                    cc_u = (r0 >> 19) & 7
            elif op_mode == 2:
                ap_u = r0 & 7
                bp_u = (r0 >> 8) & 15
            elif op_mode == 3 and has_par2:
                an_u = (par2_p1 >> 4) & 7
                bn_u = (par2_p1 >> 16) & 15
                cc_u = (par2_p1 >> 24) & 7
            else:
                if th_u != 3:
                    th_u = 3
                elif an_u != ap_u:
                    an_u = ap_u
                elif bn_u != (14 - bp_u) and bp_u <= 14:
                    bn_u = 14 - bp_u
                else:
                    cc_u = (r0 >> 19) & 7
        if filter_mode == 2:
            ap_u = (ap_u ^ (r2 & 7)) & 7
            an_u = (an_u ^ ((r2 >> 3) & 7)) & 7
            sr = (sr ^ ((r2 >> 6) & 3)) & 3
            bp_u = (bp_u ^ ((r2 >> 8) & 15)) & 15
            bn_u = (bn_u ^ ((r2 >> 12) & 15)) & 15
            th_u = (th_u ^ ((r2 >> 16) & 7)) & 7
            cc_u = (cc_u ^ ((r2 >> 19) & 7)) & 7

        ap, an = ap_u - 3, an_u - 3
        bp, bn = (bp_u - 7) * 32, (bn_u - 7) * 32
        th, cc = (th_u - 3) * 32, cc_u - 3

        sym_hits = 0
        for xv in (32, 64, 96, 128, 192, 256):
            yp = (((xv * ap) >> sr) + bp) if xv >= th else (((xv * an) >> sr) + bn)
            yn = ((((-xv) * ap) >> sr) + bp) if (-xv) >= th else ((((-xv) * an) >> sr) + bn)
            if yp + yn == 0:
                sym_hits += 1
        sym_ok = 1 if sym_hits == 6 else 0

        bounded = 1
        periodic_cnt = 0
        vis_x0_bits = 0
        fx0 = fx1 = fx2 = fx3 = 0
        for tr in range(2):
            x0, x1, x2, x3 = (64, -32, 48, -16) if tr == 0 else (-48, 80, -16, 32)
            h8 = h9 = h10 = h11 = h12 = h13 = 0
            p_ok = 0
            for step in range(24):
                nx0 = _i32(((x0 * ap) >> sr) + bp) if x0 >= th else _i32(((x0 * an) >> sr) + bn)
                nx1 = _i32(((x1 * cc) >> sr) ^ (nx0 >> 1)) if dim_d >= 2 else 0
                nx2 = _i32(_i32(x2 + nx0) >> 1) if dim_d >= 3 else 0
                nx3 = _i32(x3 - (nx2 >> 1)) if dim_d >= 4 else 0
                if (
                    nx0 < -512 or nx0 > 512 or nx1 < -512 or nx1 > 512
                    or nx2 < -512 or nx2 > 512 or nx3 < -512 or nx3 > 512
                ):
                    bounded = 0
                x0, x1, x2, x3 = nx0, nx1, nx2, nx3
                vis_x0_bits |= 1 << ((x0 + 512) & 63)
                st_code = (
                    ((x0 + 2048) & 0xFFFF)
                    | (((x1 + 2048) & 0xFFFF) << 16)
                    | (((x2 + 2048) & 0xFFFF) << 32)
                    | (((x3 + 2048) & 0xFFFF) << 48)
                ) & MASK64
                if step == 8:
                    h8 = st_code
                elif step == 9:
                    h9 = st_code
                elif step == 10:
                    h10 = st_code
                elif step == 11:
                    h11 = st_code
                elif step == 12:
                    h12 = st_code
                elif step == 13:
                    h13 = st_code
                if 11 <= step <= 23:
                    if (
                        (step >= 11 and st_code == h8) or (step >= 12 and st_code == h9)
                        or (step >= 13 and st_code == h10) or (step >= 14 and st_code == h11)
                        or (step >= 15 and st_code == h12) or (step >= 16 and st_code == h13)
                    ):
                        p_ok = 1
                trace_acc0 = _sm64_mix(trace_acc0 ^ st_code)
            periodic_cnt += p_ok
            fx0, fx1, fx2, fx3 = x0, x1, x2, x3

        vis_cnt = _pop64(vis_x0_bits)
        non_triv = 1 if vis_cnt >= 3 else 0
        gate_ok = 1 if (bounded and sym_ok and periodic_cnt == 2 and vis_cnt >= 6 and sr >= 1 and ap != 0 and bp != 0) else 0

        if non_triv and bounded:
            inv_lo |= 1
            flags |= FL_MODEL_GE2 | FL_GPSYNC_T1
        if gate_ok:
            inv_lo |= (1 << 1) | (1 << 2)
            flags |= FL_GPSYNC_T2 | FL_GATE_T_DYN

        soft_fitness_q10 = (sym_hits << 6) + (256 if bounded else 0) + (periodic_cnt << 7) + (vis_cnt << 4)
        param_shape = dim_d | (1 << 8) | (1 << 16) | (2 << 24) | (stratum << 28)
        p0 = param_shape | (inv_lo << 32)
        p1 = (
            ap_u | (an_u << 4) | (sr << 8) | (bp_u << 12) | (bn_u << 16)
            | (th_u << 20) | (cc_u << 24) | (periodic_cnt << 32)
        ) & MASK64
        p2 = (
            ((fx0 + 2048) & 0xFFFF)
            | (((fx1 + 2048) & 0xFFFF) << 16)
            | (((fx2 + 2048) & 0xFFFF) << 32)
            | (((fx3 + 2048) & 0xFFFF) << 48)
        ) & MASK64
        trace_acc1 = _sm64_mix(p1 ^ p2)
        sym_bin = (bounded << 2) | (sym_ok << 1) | (1 if periodic_cnt == 2 else 0)
        orb_cls = (1 + dim_d) if gate_ok else 0
        quot_id = (1 + dim_d) if gate_ok else 0
        dyn_desc = sym_bin | (orb_cls << 8) | (quot_id << 16) | (gate_ok << 24)
        raw_comp_q10 = 1024 + (dim_d * 256)
        eff_depth_q10 = (1024 + (dim_d * 128)) if gate_ok else 3072
        lag_qmin = 1 | (dim_d << 16)

    p6 = soft_fitness_q10 & MASK64
    inv_hi = _sm64_mix(trace_acc0 ^ trace_acc1 ^ (p1 & MASK64)) & MASK32
    p7 = (inv_lo | (inv_hi << 32)) & MASK64

    canon_key = _sm64_mix((family_id << 56) ^ (param_shape << 24) ^ def_mask)
    canon_key = _sm64_mix(canon_key ^ (p0 & MASK64))
    canon_key = _sm64_mix(canon_key ^ (p1 & MASK64))
    canon_key = _sm64_mix(canon_key ^ (p2 & MASK64))
    canon_key = _sm64_mix(canon_key ^ (p3 & MASK64))
    canon_key = _sm64_mix(canon_key ^ p7)

    t2_passed = bool(flags & FL_GPSYNC_T2)
    if (flags & FL_MODEL_GE2) == 0:
        return None, t2_passed

    # Real 4-lane SemSig-v3 (1024 bits = L0 || L2 || L1 || L3) matching bb3_genesis.hip bit-for-bit
    spec_fixed = spec_comm = spec_img = 0
    for x in range(8):
        vxx = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, x, x)
        if (vxx & 7) == x:
            spec_fixed += 1
        spec_img |= 1 << (vxx & 15)
        v01 = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, x, (x + 1) & 7)
        v10 = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, (x + 1) & 7, x)
        if v01 == v10:
            spec_comm += 1
    spec_img_pop = _pop32(spec_img)

    semsig: List[int] = [0] * 16
    sat_pop = 0
    anchor_lsh = 0
    for b in range(16):
        word = 0
        pbank = anchor_probes if b < 8 else dynamic_probes
        base_i = (b << 6) if b < 8 else ((b - 8) << 6)
        for k in range(64):
            pr = pbank[base_i + k]
            a = pr & 15
            c_arg = (pr >> 4) & 15
            d_arg = (pr >> 8) & 15
            if b < 4:
                pmode = (pr >> 12) & 3
                v_ab = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, a, c_arg)
                if pmode == 0:
                    v_ba = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, c_arg, a)
                    bit = 1 if v_ab == v_ba else 0
                elif pmode == 1:
                    v_bc = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, c_arg, d_arg)
                    lhs = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, v_ab, d_arg)
                    rhs = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, a, v_bc)
                    bit = 1 if lhs == rhs else 0
                elif pmode == 2:
                    v_inv = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, v_ab, c_arg)
                    bit = 1 if (v_inv & 7) == (a & 7) else 0
                else:
                    v_cd = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, d_arg, a)
                    bit = (v_ab ^ v_cd) & 1
            elif b < 8:
                st = a
                s2 = 0
                for step in range(4):
                    drv = (pr >> (12 + step * 4)) & 15
                    st = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, st, drv)
                    if step == 1:
                        s2 = st
                bit = 1 if (((st ^ (s2 >> 1) ^ ((pr >> 28) & MASK32)) & 1) == 0) else 0
            elif b < 12:
                gbit = (def_mask >> ((pr >> 16) & 31)) & 1
                v1 = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, a, c_arg)
                v2 = _eval_cand_op(family_id, stratum, param_shape, p1, p2, p3, c_arg, d_arg)
                if (pr >> 12) & 1:
                    pred = 1 if (_pop32(v1 & 7) == _pop32(a & 7)) else 0
                else:
                    pred = 1 if (((v1 ^ v2) & 1) == ((pr >> 13) & 1)) else 0
                bit = gbit & pred
            else:
                sel = (pr >> 12) & 3
                if sel == 0:
                    bit = 1 if spec_img_pop > (pr & 7) else 0
                elif sel == 1:
                    bit = 1 if spec_comm >= ((pr >> 3) & 7) else 0
                elif sel == 2:
                    bit = (inv_lo >> ((pr >> 6) & 15)) & 1
                else:
                    bit = ((spec_fixed + spec_img_pop + (dyn_desc & 15)) ^ ((pr >> 16) & MASK32)) & 1
            if bit:
                word |= 1 << k
        semsig[b] = word
        sat_pop += _pop64(word)
        if b < 8:
            sh = (b * 7) & 63
            rot = word if sh == 0 else (((word << sh) & MASK64) | (word >> (64 - sh)))
            anchor_lsh ^= rot

    if sat_pop >= 64:
        flags |= FL_SAT_GE_64
    neg_inv0 = _sm64_mix((semsig[0] ^ semsig[1]) ^ 0x9E3779B97F4A7C15)
    payload_bytes = struct.pack(
        "<8Q",
        p0 & MASK64, p1 & MASK64, p2 & MASK64, p3 & MASK64,
        p4 & MASK64, p5 & MASK64, p6 & MASK64, p7 & MASK64,
    )
    rec = ST_GENESIS_CAND.pack(
        canon_key, work_id & MASK32, 0,
        family_id & 0xFF, stratum & 0xFF, flags & 0xFFFF,
        def_mask & MASK32, param_shape & MASK32, dyn_desc & MASK32,
        sat_pop & MASK32, raw_comp_q10 & MASK32, eff_depth_q10 & MASK32, lag_qmin & MASK32,
        *semsig, anchor_lsh & MASK64, neg_inv0 & MASK64, payload_bytes,
    )
    return rec, t2_passed

def cpu_genesis_run(
    seed: int,
    epoch: int,
    work_start: int,
    work_count: int,
    *,
    kernel_id: int = 1,
    proposals: bytes = b"",
    ai_slots: bytes = b"",
    anchor_probes: Optional[Sequence[int]] = None,
    dynamic_probes: Optional[Sequence[int]] = None,
    filter_mode: int = 0,
) -> GenesisResult:
    """Bit-exact pure-integer CPU reference replay of `bb3_genesis.hsaco`."""
    if anchor_probes is None:
        _, anchor_probes = build_anchor_probes()
    if dynamic_probes is None:
        _, dynamic_probes = build_dynamic_probes()
    prop_cnt = len(proposals) // SIZE_PROPOSAL_SLOT if proposals else 0
    ai_cnt = len(ai_slots) // SIZE_AISLOT if ai_slots else 0

    recs: List[Tuple[int, int, int, bytes]] = []
    t2_cnt = 0
    for gid in range(work_count):
        wid = work_start + gid
        rec, t2 = _cpu_genesis_one_work(
            seed, epoch, kernel_id, wid,
            proposals, prop_cnt, ai_slots, ai_cnt,
            anchor_probes, dynamic_probes, filter_mode,
        )
        if t2:
            t2_cnt += 1
        if rec is not None:
            ck, wid_r, lidx = struct.unpack_from("<QII", rec, 0)
            recs.append((ck, wid_r, lidx, rec))
    recs.sort(key=lambda t: (t[0], t[1], t[2]))
    out_bytes = b"".join(t[3] for t in recs)
    return GenesisResult(
        candidates_bytes=out_bytes,
        candidates_blake3=GR.blake3_hash(out_bytes).hex(),
        emitted_count=len(recs),
        total_evaluated=work_count,
        gpsync_t2_passed=t2_cnt,
        retry_count=0,
        sublaunch_count=1,
        sync_decisions=(),
    )


def bb3_genesis_run(
    runner: GR.HipModuleRunner,
    seed: int,
    epoch: int,
    work_start: int,
    work_count: int,
    *,
    kernel_id: int = 1,
    proposals: bytes = b"",
    ai_slots: bytes = b"",
    anchor_probes: Optional[Sequence[int]] = None,
    dynamic_probes: Optional[Sequence[int]] = None,
    filter_mode: int = 0,
    physical_chunk: Optional[int] = None,
    init_cap: Optional[int] = None,
    synthetic_sync_ns: Optional[Sequence[int]] = None,
) -> GenesisResult:
    """Launch `bb3_genesis.hsaco` on RX 7900 XTX with overflow retry, chunk invariance & GPU sort."""
    if anchor_probes is None:
        _, anchor_probes = build_anchor_probes()
    if dynamic_probes is None:
        _, dynamic_probes = build_dynamic_probes()

    anchor_bytes = struct.pack("<512Q", *anchor_probes)
    dyn_bytes = struct.pack("<512Q", *dynamic_probes)
    d_anchor = runner.upload_bytes(anchor_bytes)
    d_dyn = runner.upload_bytes(dyn_bytes)

    prop_cnt = len(proposals) // SIZE_PROPOSAL_SLOT if proposals else 0
    ai_cnt = len(ai_slots) // SIZE_AISLOT if ai_slots else 0
    d_props = runner.upload_bytes(proposals) if prop_cnt > 0 else ctypes.c_void_p(0)
    d_ai = runner.upload_bytes(ai_slots) if ai_cnt > 0 else ctypes.c_void_p(0)
    d_counters = runner.zeros(16)

    cur_cap = max(1, int(init_cap)) if init_cap is not None else max(64, int(work_count))
    cur_chunk = max(1, int(physical_chunk)) if physical_chunk is not None else max(1, int(work_count))
    retry_count = 0
    sublaunch_count = 0
    decisions: List[GR.SyncDecision] = []
    synth_idx = 0
    d_out: Optional[ctypes.c_void_p] = None

    try:
        while True:
            if d_out is not None:
                runner.free(d_out)
                d_out = None
            n_pow2 = _next_pow2(cur_cap)
            d_out = runner.zeros(n_pow2 * SIZE_GENESIS_CAND)
            runner.memset_async(d_counters, 0, 16)
            runner.sync_stream()

            # Execute physical sub-launches over [work_start, work_start + work_count)
            # Adaptive halving on >400 ms changes ONLY physical step size, NEVER logical work_id!
            pos = int(work_start)
            end = pos + int(work_count)
            while pos < end:
                step = cur_chunk if (end - pos) >= cur_chunk else (end - pos)
                dec = runner.launch(
                    "bb3_genesis_generate",
                    step,
                    [
                        GR.u64(seed),
                        GR.u64(epoch),
                        GR.u64(kernel_id),
                        GR.u32(pos),
                        GR.u32(step),
                        d_props,
                        GR.u32(prop_cnt),
                        d_ai,
                        GR.u32(ai_cnt),
                        d_anchor,
                        d_dyn,
                        GR.u32(cur_cap),
                        GR.u32(filter_mode),
                        d_out,
                        d_counters,
                    ],
                    block_x=256,
                    current_chunk=cur_chunk,
                )
                sublaunch_count += 1
                if synthetic_sync_ns is not None and synth_idx < len(synthetic_sync_ns):
                    dec = runner.sync_tracker.record_sync(synthetic_sync_ns[synth_idx], current_chunk=cur_chunk)
                    synth_idx += 1
                decisions.append(dec)
                if dec.halve_physical_sublaunch and cur_chunk > 1:
                    cur_chunk = dec.suggested_chunk
                pos += step

            ctr_raw = runner.download_bytes(d_counters, 16)
            emitted_total, overflow_cnt, total_eval, t2_passed = struct.unpack("<4I", ctr_raw)
            if overflow_cnt == 0:
                break
            # Clean VRAM reset + capacity doubling retry!
            retry_count += 1
            cur_cap = max(cur_cap * 2, 2)

        # Canonical on-GPU Bitonic Sort by (canon_key, work_id, local_idx)
        emitted_cnt = emitted_total
        if emitted_cnt > 1:
            sort_n = _next_pow2(emitted_cnt)
            if sort_n > emitted_cnt:
                runner.launch(
                    "bb3_genesis_init_sentinels",
                    sort_n - emitted_cnt,
                    [d_out, GR.u32(emitted_cnt), GR.u32(sort_n)],
                    block_x=256,
                )
            # Capture bitonic sort stages into a single hipGraphLaunch for minimal fence overhead!
            def _record_sort(r: GR.HipModuleRunner) -> None:
                k_stage = 2
                while k_stage <= sort_n:
                    j_step = k_stage >> 1
                    while j_step > 0:
                        r.enqueue_kernel(
                            "bb3_genesis_sort_step",
                            sort_n,
                            [d_out, GR.u32(sort_n), GR.u32(k_stage), GR.u32(j_step)],
                            block_x=256,
                        )
                        j_step >>= 1
                    k_stage <<= 1

            gexec = runner.capture_graph(_record_sort)
            try:
                gexec.launch()
            finally:
                gexec.close()

        out_bytes = runner.download_bytes(d_out, emitted_cnt * SIZE_GENESIS_CAND) if emitted_cnt > 0 else b""
        return GenesisResult(
            candidates_bytes=out_bytes,
            candidates_blake3=GR.blake3_hash(out_bytes).hex(),
            emitted_count=emitted_cnt,
            total_evaluated=total_eval,
            gpsync_t2_passed=t2_passed,
            retry_count=retry_count,
            sublaunch_count=sublaunch_count,
            sync_decisions=tuple(decisions),
        )
    finally:
        if d_out is not None:
            runner.free(d_out)
        runner.free(d_counters)
        if prop_cnt > 0:
            runner.free(d_props)
        if ai_cnt > 0:
            runner.free(d_ai)
        runner.free(d_dyn)
        runner.free(d_anchor)


# ---------------------------------------------------------------------------
# Part 2: `bb3_egraph` — Problem Builder, Exact CPU Replay & RX 7900 XTX Runner
# ---------------------------------------------------------------------------

def pack_enode(
    op_kind: int,
    op_sym: int,
    *,
    is_csr: int = 0,
    sort_id: int = 0,
    def_guard: int = 0,
    flags: int = 0,
    child0: int = 0,
    child1: int = 0,
) -> Tuple[int, int]:
    """Pack a 60-bit split-SoA E-node into `(lo: u32, hi: u32)`."""
    op12 = ((is_csr & 1) << 11) | ((op_kind & 7) << 8) | (op_sym & 0xFF)
    hi = ((op12 & 0xFFF) << 16) | ((sort_id & 0xF) << 12) | ((def_guard & 0xF) << 8) | (flags & 0xFF)
    lo = (child0 & 0xFFFF) | ((child1 & 0xFFFF) << 16)
    return (lo & MASK32, hi & MASK32)


def pack_egraph_rule(
    rule_id: int,
    rule_kind: int,
    lhs_sort: int,
    rhs_sort: int,
    req_def_mask: int,
    lhs_node: int,
    rhs_node: int,
    wire_flags: int = 3,
) -> Tuple[int, ...]:
    lhs_op_sort = (lhs_sort & 0xF) << 12
    rhs_op_sort = (rhs_sort & 0xF) << 12
    return (
        rule_id & MASK32,
        rule_kind & MASK32,
        lhs_op_sort & MASK32,
        rhs_op_sort & MASK32,
        req_def_mask & MASK32,
        lhs_node & MASK32,
        rhs_node & MASK32,
        wire_flags & MASK32,
    )


def pack_egraph_problem(
    enodes: Sequence[Tuple[int, int]],
    rules: Sequence[Tuple[int, ...]],
    csr_pool: Sequence[int],
    query_lhs: int,
    query_rhs: int,
    *,
    def_mask_proven: int = 0,
    flags: int = 3,
    max_iters: int = 16,
) -> bytes:
    """Serialize one `EGraphProblem` into exact `4096 B` little-endian binary ABI."""
    if len(enodes) > EG_MAX_NODES:
        raise ValueError(f"enodes len {len(enodes)} > {EG_MAX_NODES}")
    if len(rules) > EG_MAX_RULES:
        raise ValueError(f"rules len {len(rules)} > {EG_MAX_RULES}")
    if len(csr_pool) > EG_MAX_CSR:
        raise ValueError(f"csr_pool len {len(csr_pool)} > {EG_MAX_CSR}")

    hdr = struct.pack(
        "<16I",
        len(enodes), len(rules), len(csr_pool), max_iters,
        query_lhs, query_rhs, def_mask_proven & MASK32, flags & MASK32,
        0, 0, 0, 0, 0, 0, 0, 0,
    )
    lo_arr = [enodes[i][0] if i < len(enodes) else 0 for i in range(EG_MAX_NODES)]
    hi_arr = [enodes[i][1] if i < len(enodes) else 0 for i in range(EG_MAX_NODES)]
    rule_chunks = [
        ST_EGRAPH_RULE.pack(*rules[i]) if i < len(rules) else (b"\x00" * 32)
        for i in range(EG_MAX_RULES)
    ]
    csr_offs = [0] * EG_MAX_NODES
    csr_arr = [csr_pool[i] & MASK32 if i < len(csr_pool) else 0 for i in range(EG_MAX_CSR)]
    out = (
        hdr
        + ST_U32_128.pack(*lo_arr)
        + ST_U32_128.pack(*hi_arr)
        + b"".join(rule_chunks)
        + ST_U32_128.pack(*csr_offs)
        + ST_U32_368.pack(*csr_arr)
    )
    assert len(out) == SIZE_EGRAPH_PROBLEM
    return out


def _enode_op(hi: int) -> int:
    return (hi >> 16) & 0xFFF


def _enode_kind(hi: int) -> int:
    return (hi >> 24) & 7


def _enode_is_csr(hi: int) -> int:
    return (hi >> 27) & 1


def _enode_sort(hi: int) -> int:
    return (hi >> 12) & 0xF


def _enode_guard(hi: int) -> int:
    return (hi >> 8) & 0xF


def _enode_flags(hi: int) -> int:
    return hi & 0xFF


def _guard_mask(gid: int) -> int:
    return 0 if gid == 0 else (1 << (gid - 1))


def _cpu_egraph_one(prob_raw: bytes) -> bytes:
    """Bit-exact CPU equivalent of one Wave32 `bb3_egraph_saturate` workgroup."""
    hdr = struct.unpack_from("<16I", prob_raw, 0)
    num_nodes = min(hdr[0], EG_MAX_NODES)
    num_rules = min(hdr[1], EG_MAX_RULES)
    csr_len = min(hdr[2], EG_MAX_CSR)
    max_iters = min(hdr[3], 32)
    ql, qr, def_mask_proven, pflags = hdr[4], hdr[5], hdr[6], hdr[7]

    orig_lo = list(ST_U32_128.unpack_from(prob_raw, 64))
    orig_hi = list(ST_U32_128.unpack_from(prob_raw, 64 + 512))
    rules = [ST_EGRAPH_RULE.unpack_from(prob_raw, 64 + 1024 + i * 32) for i in range(num_rules)]
    csr_pool = list(ST_U32_368.unpack_from(prob_raw, 64 + 1024 + 1024 + 512))

    uf_parent = list(range(num_nodes))
    pf_parent = list(range(num_nodes))
    pf_kind = [0] * num_nodes
    pf_rule = [0] * num_nodes
    pf_src = list(range(num_nodes))
    pf_dst = list(range(num_nodes))

    def uf_find(x: int) -> int:
        cur = x
        for _ in range(EG_MAX_NODES):
            p = uf_parent[cur]
            if p == cur:
                return cur
            cur = p
        return cur

    def pf_reroot(x: int) -> None:
        chain: List[int] = []
        cur = x
        while len(chain) < EG_MAX_NODES:
            chain.append(cur)
            p = pf_parent[cur]
            if p == cur:
                break
            cur = p
        for i in range(len(chain), 1, -1):
            ch = chain[i - 2]
            par = chain[i - 1]
            pf_parent[par] = ch
            pf_kind[par] = pf_kind[ch]
            pf_rule[par] = pf_rule[ch]
            pf_src[par] = pf_dst[ch]
            pf_dst[par] = pf_src[ch]
        pf_parent[x] = x
        pf_kind[x] = 0
        pf_rule[x] = 0
        pf_src[x] = x
        pf_dst[x] = x

    def extract_assoc(node_idx: int, target_sym: int) -> List[int]:
        hi, lo = orig_hi[node_idx], orig_lo[node_idx]
        if _enode_is_csr(hi) and _enode_kind(hi) == CSR_ASSOC_CHAIN:
            off, cnt = lo & 0xFFFF, (lo >> 16) & 0xFFFF
            if cnt > 32 or off + cnt > csr_len:
                return []
            return [uf_find(csr_pool[off + k]) if csr_pool[off + k] < num_nodes else csr_pool[off + k] for k in range(cnt)]
        c0, c1 = lo & 0xFFFF, (lo >> 16) & 0xFFFF
        out: List[int] = []
        for ch in (c0, c1):
            if ch < num_nodes and (not _enode_is_csr(orig_hi[ch])) and _enode_kind(orig_hi[ch]) == KIND_BIN_ASSOC and (_enode_op(orig_hi[ch]) & 0xFF) == target_sym:
                a, b = orig_lo[ch] & 0xFFFF, (orig_lo[ch] >> 16) & 0xFFFF
                out.append(uf_find(a) if a < num_nodes else a)
                out.append(uf_find(b) if b < num_nodes else b)
            else:
                out.append(uf_find(ch) if ch < num_nodes else ch)
        return out

    def extract_ac(node_idx: int, target_sym: int) -> List[int]:
        hi, lo = orig_hi[node_idx], orig_lo[node_idx]
        raw: List[int] = []
        if _enode_is_csr(hi) and _enode_kind(hi) == CSR_AC_BAG:
            off, cnt = lo & 0xFFFF, (lo >> 16) & 0xFFFF
            if cnt > 32 or off + cnt > csr_len:
                return []
            for k in range(cnt):
                ent = csr_pool[off + k]
                cid = ent & 0xFFFF
                mul = (ent >> 16) & 0xFFFF
                if mul == 0:
                    mul = 1
                r = uf_find(cid) if cid < num_nodes else cid
                raw.append((r & 0xFFFF) | (mul << 16))
        else:
            c0, c1 = lo & 0xFFFF, (lo >> 16) & 0xFFFF
            for ch in (c0, c1):
                if ch < num_nodes and (not _enode_is_csr(orig_hi[ch])) and _enode_kind(orig_hi[ch]) == KIND_BIN_AC and (_enode_op(orig_hi[ch]) & 0xFF) == target_sym:
                    a, b = orig_lo[ch] & 0xFFFF, (orig_lo[ch] >> 16) & 0xFFFF
                    raw.append(((uf_find(a) if a < num_nodes else a) & 0xFFFF) | (1 << 16))
                    raw.append(((uf_find(b) if b < num_nodes else b) & 0xFFFF) | (1 << 16))
                else:
                    raw.append(((uf_find(ch) if ch < num_nodes else ch) & 0xFFFF) | (1 << 16))
        raw.sort(key=lambda v: v & 0xFFFF)
        out: List[int] = []
        for ent in raw:
            cid, mul = ent & 0xFFFF, (ent >> 16) & 0xFFFF
            if out and (out[-1] & 0xFFFF) == cid:
                pm = (out[-1] >> 16) & 0xFFFF
                out[-1] = cid | (((pm + mul) & 0xFFFF) << 16)
            else:
                out.append(cid | (mul << 16))
        return out

    reject_code = 0
    total_unions = 0
    sat_iters = 0
    ulog: List[Tuple[int, int, int, int]] = []

    for it in range(max_iters):
        pend: List[Tuple[int, int, int, int]] = []
        for rl in rules:
            rule_id, rkind, lhs_os, rhs_os, req_dm, na, nb, _wfl = rl
            if rkind in (RULE_DIRECT_EQ, RULE_PARTIAL_GUARD):
                if na < num_nodes and nb < num_nodes:
                    sa = _enode_sort(orig_hi[na])
                    sb = _enode_sort(orig_hi[nb])
                    ls = (lhs_os >> 12) & 0xF
                    rs = (rhs_os >> 12) & 0xF
                    req = req_dm | _guard_mask(_enode_guard(orig_hi[na])) | _guard_mask(_enode_guard(orig_hi[nb]))
                    if sa != sb or sa != ls or sb != rs:
                        if TAPE_REJECT_SORT > reject_code:
                            reject_code = TAPE_REJECT_SORT
                    elif (def_mask_proven & req) != req:
                        if TAPE_REJECT_GUARD > reject_code:
                            reject_code = TAPE_REJECT_GUARD
                    elif uf_find(na) != uf_find(nb):
                        sk = STEP_PARTIAL_GUARD if rkind == RULE_PARTIAL_GUARD else STEP_RULE_INST
                        if len(pend) < EG_MAX_NODES:
                            pend.append((na, nb, sk, rule_id))
            elif rkind == RULE_HYPEREDGE:
                if na < num_nodes and nb < num_nodes:
                    hia, hib = orig_hi[na], orig_hi[nb]
                    loa, lob = orig_lo[na], orig_lo[nb]
                    if _enode_is_csr(hia) and _enode_is_csr(hib) and _enode_kind(hia) == CSR_HYPEREDGE and _enode_kind(hib) == CSR_HYPEREDGE and _enode_sort(hia) == _enode_sort(hib):
                        offa, lena = loa & 0xFFFF, (loa >> 16) & 0xFFFF
                        offb, lenb = lob & 0xFFFF, (lob >> 16) & 0xFFFF
                        wire_ok = (lena == lenb and lena >= 2 and offa + lena <= csr_len and offb + lenb <= csr_len)
                        if wire_ok:
                            for w in range(lena):
                                wa, wb = csr_pool[offa + w], csr_pool[offb + w]
                                if w >= 2:
                                    wa = uf_find(wa) if wa < num_nodes else wa
                                    wb = uf_find(wb) if wb < num_nodes else wb
                                if wa != wb:
                                    wire_ok = False
                                    break
                        if not wire_ok:
                            if TAPE_REJECT_WIRE > reject_code:
                                reject_code = TAPE_REJECT_WIRE
                        elif uf_find(na) != uf_find(nb):
                            if len(pend) < EG_MAX_NODES:
                                pend.append((na, nb, STEP_CONG_ORDERED, rule_id))
                    else:
                        if TAPE_REJECT_WIRE > reject_code:
                            reject_code = TAPE_REJECT_WIRE

        # Phase B structural congruence / AC / Assoc / HyperEdge
        for i in range(num_nodes):
            if len(pend) >= EG_MAX_NODES:
                break
            hi_i, lo_i = orig_hi[i], orig_lo[i]
            g_i = _guard_mask(_enode_guard(hi_i))
            if (def_mask_proven & g_i) != g_i:
                continue
            for j in range(i + 1, num_nodes):
                if len(pend) >= EG_MAX_NODES:
                    break
                if uf_find(i) == uf_find(j):
                    continue
                hi_j, lo_j = orig_hi[j], orig_lo[j]
                if _enode_sort(hi_i) != _enode_sort(hi_j):
                    continue
                g_j = _guard_mask(_enode_guard(hi_j))
                if (def_mask_proven & g_j) != g_j or _enode_guard(hi_i) != _enode_guard(hi_j):
                    continue
                sym_i, sym_j = _enode_op(hi_i) & 0xFF, _enode_op(hi_j) & 0xFF
                if sym_i != sym_j:
                    continue
                is_ci, is_cj = _enode_is_csr(hi_i), _enode_is_csr(hi_j)
                ki, kj = _enode_kind(hi_i), _enode_kind(hi_j)
                mk = 0
                ac_i = (is_ci and ki == CSR_AC_BAG) or ((not is_ci) and ki == KIND_BIN_AC)
                ac_j = (is_cj and kj == CSR_AC_BAG) or ((not is_cj) and kj == KIND_BIN_AC)
                if ac_i and ac_j and (pflags & 1):
                    ba = extract_ac(i, sym_i)
                    bb = extract_ac(j, sym_j)
                    if ba and ba == bb:
                        mk = STEP_AC_MULTISET
                elif (
                    ((is_ci and ki == CSR_ASSOC_CHAIN) or ((not is_ci) and ki == KIND_BIN_ASSOC))
                    and ((is_cj and kj == CSR_ASSOC_CHAIN) or ((not is_cj) and kj == KIND_BIN_ASSOC))
                    and (pflags & 2)
                ):
                    ca = extract_assoc(i, sym_i)
                    cb = extract_assoc(j, sym_j)
                    if ca and ca == cb:
                        mk = STEP_ASSOC_REASSOC
                elif is_ci and is_cj and ki == CSR_HYPEREDGE and kj == CSR_HYPEREDGE:
                    off_i, len_i = lo_i & 0xFFFF, (lo_i >> 16) & 0xFFFF
                    off_j, len_j = lo_j & 0xFFFF, (lo_j >> 16) & 0xFFFF
                    if len_i == len_j and len_i >= 2 and off_i + len_i <= csr_len and off_j + len_j <= csr_len:
                        ina, outa = csr_pool[off_i], csr_pool[off_i + 1]
                        inb, outb = csr_pool[off_j], csr_pool[off_j + 1]
                        if ina == inb and outa == outb and (2 + ina + outa) == len_i:
                            eq = True
                            for w in range(ina + outa):
                                wi, wj = csr_pool[off_i + 2 + w], csr_pool[off_j + 2 + w]
                                ri = uf_find(wi) if wi < num_nodes else wi
                                rj = uf_find(wj) if wj < num_nodes else wj
                                if ri != rj:
                                    eq = False
                                    break
                            if eq:
                                mk = STEP_CONG_ORDERED
                elif (not is_ci) and (not is_cj) and ki == kj and ki >= 2 and _enode_flags(hi_i) == _enode_flags(hi_j):
                    c0i, c1i = lo_i & 0xFFFF, (lo_i >> 16) & 0xFFFF
                    c0j, c1j = lo_j & 0xFFFF, (lo_j >> 16) & 0xFFFF
                    r0i = uf_find(c0i) if c0i < num_nodes else c0i
                    r0j = uf_find(c0j) if c0j < num_nodes else c0j
                    r1i = uf_find(c1i) if c1i < num_nodes else c1i
                    r1j = uf_find(c1j) if c1j < num_nodes else c1j
                    if r0i == r0j and r1i == r1j:
                        mk = STEP_CONG_ORDERED
                if mk:
                    pend.append((i, j, mk, 0))

        iter_unions = 0
        for na, nb, sk, rid in pend:
            ra, rb = uf_find(na), uf_find(nb)
            if ra != rb:
                if ra < rb:
                    uf_parent[rb] = ra
                else:
                    uf_parent[ra] = rb
                pf_reroot(nb)
                pf_parent[nb] = na
                pf_kind[nb] = sk
                pf_rule[nb] = rid
                pf_src[nb] = nb
                pf_dst[nb] = na
                if len(ulog) < EG_MAX_STEPS:
                    ulog.append((na, nb, sk, rid))
                iter_unions += 1
        total_unions += iter_unions
        sat_iters = it + 1
        if iter_unions == 0:
            break

    rl = uf_find(ql) if ql < num_nodes else ql
    rr = uf_find(qr) if qr < num_nodes else qr
    steps_list: List[Tuple[int, int, int, int]] = []
    if ql < num_nodes and qr < num_nodes and rl == rr:
        if ql == qr:
            status = TAPE_PROVED
            s_id = _enode_sort(orig_hi[ql])
            steps_list.append((
                STEP_REFL | (s_id << 32),
                ql | (qr << 32),
                orig_lo[ql] | (orig_hi[ql] << 32),
                orig_lo[qr] | (orig_hi[qr] << 32),
            ))
        else:
            for na, nb, sk, rid in ulog[:EG_MAX_STEPS]:
                s_id = _enode_sort(orig_hi[na])
                g_req = _guard_mask(_enode_guard(orig_hi[na])) | _guard_mask(_enode_guard(orig_hi[nb]))
                meta = (sk & 0xFFFF) | ((rid & 0xFFFF) << 16) | ((s_id & 0xFF) << 32) | ((g_req & 0xFFFFFF) << 40)
                steps_list.append((
                    meta,
                    na | (nb << 32),
                    orig_lo[na] | (orig_hi[na] << 32),
                    orig_lo[nb] | (orig_hi[nb] << 32),
                ))
            status = TAPE_PROVED if len(steps_list) > 0 else TAPE_NOT_PROVED
    else:
        status = reject_code if reject_code != 0 else TAPE_NOT_PROVED

    tape_hdr = ST_EPROOF_HDR.pack(
        TAPE_MAGIC, status, len(steps_list), ql, qr, def_mask_proven,
        rl | (rr << 32), sat_iters | (total_unions << 32),
    )
    step_chunks = [
        ST_EPROOF_STEP.pack(*steps_list[i]) if i < len(steps_list) else (b"\x00" * 32)
        for i in range(EG_MAX_STEPS)
    ]
    out = tape_hdr + b"".join(step_chunks)
    assert len(out) == SIZE_EPROOF_TAPE
    return out


def cpu_egraph_run(problems_bytes: bytes) -> EGraphResult:
    """Bit-exact CPU reference replay of `bb3_egraph.hsaco`."""
    if len(problems_bytes) % SIZE_EGRAPH_PROBLEM != 0:
        raise ValueError("problems_bytes must be a multiple of 4096 B")
    cnt = len(problems_bytes) // SIZE_EGRAPH_PROBLEM
    tapes: List[bytes] = []
    proved = 0
    for i in range(cnt):
        t = _cpu_egraph_one(problems_bytes[i * SIZE_EGRAPH_PROBLEM : (i + 1) * SIZE_EGRAPH_PROBLEM])
        if struct.unpack_from("<Q", t, 8)[0] == TAPE_PROVED:
            proved += 1
        tapes.append(t)
    raw = b"".join(tapes)
    return EGraphResult(raw, GR.blake3_hash(raw).hex(), cnt, proved)


def bb3_egraph_run(
    runner: GR.HipModuleRunner,
    problems_bytes: bytes,
    *,
    physical_chunk: Optional[int] = None,
) -> EGraphResult:
    """Launch `bb3_egraph.hsaco` (Wave32 bank-padded LDS E-graph) on RX 7900 XTX."""
    if len(problems_bytes) % SIZE_EGRAPH_PROBLEM != 0:
        raise ValueError("problems_bytes must be a multiple of 4096 B")
    cnt = len(problems_bytes) // SIZE_EGRAPH_PROBLEM
    if cnt == 0:
        return EGraphResult(b"", GR.blake3_hash(b"").hex(), 0, 0)
    chunk = max(1, int(physical_chunk)) if physical_chunk is not None else cnt
    out_chunks: List[bytes] = []
    proved = 0
    for start, step in GR.split_logical_range(0, cnt, chunk):
        sub_in = problems_bytes[start * SIZE_EGRAPH_PROBLEM : (start + step) * SIZE_EGRAPH_PROBLEM]
        d_in = runner.upload_bytes(sub_in)
        d_out = runner.zeros(step * SIZE_EPROOF_TAPE)
        try:
            runner.launch(
                "bb3_egraph_saturate",
                step * 32,
                [d_in, GR.u32(step), d_out],
                block_x=32,
            )
            sub_out = runner.download_bytes(d_out, step * SIZE_EPROOF_TAPE)
            for k in range(step):
                if struct.unpack_from("<Q", sub_out, k * SIZE_EPROOF_TAPE + 8)[0] == TAPE_PROVED:
                    proved += 1
            out_chunks.append(sub_out)
        finally:
            runner.free(d_out)
            runner.free(d_in)
    raw = b"".join(out_chunks)
    return EGraphResult(raw, GR.blake3_hash(raw).hex(), cnt, proved)


# ---------------------------------------------------------------------------
# Part 3: `bb3_lattice_bridge` — PCbO & 3-Archive Pareto (CPU Replay & GPU)
# ---------------------------------------------------------------------------

def cpu_pcbo_run(
    attr_extents: Sequence[int],
    *,
    max_depth: int = 4,
    num_objects: int = 64,
) -> PcboResult:
    """Bit-exact CPU reference replay of Wave32 BFS `PCbO` (`bb3_pcbo_bfs_step`)."""
    num_attrs = min(64, len(attr_extents))
    exts = [int(attr_extents[k]) & MASK64 for k in range(num_attrs)]
    full_obj = ((1 << num_objects) - 1) & MASK64
    root_int = 0
    for k in range(num_attrs):
        if (full_obj & exts[k]) == full_obj:
            root_int |= 1 << k
    root = (full_obj, root_int, 0, 0, _pop64(full_obj), _pop64(root_int))
    all_concepts: List[Tuple[int, int, int, int, int, int]] = [root]
    frontier: List[Tuple[int, int, int, int, int, int]] = [root]

    levels = 0
    for _depth in range(max_depth):
        nxt: List[Tuple[int, int, int, int, int, int]] = []
        for ext, intent, min_attr, d, _, _ in frontier:
            for j in range(min_attr, num_attrs):
                if (intent >> j) & 1:
                    continue
                new_ext = ext & exts[j]
                if new_ext == 0:
                    continue
                new_int = 0
                for k in range(num_attrs):
                    if (new_ext & exts[k]) == new_ext:
                        new_int |= 1 << k
                pref = 0 if j == 0 else ((1 << j) - 1)
                if ((new_int & (~intent & MASK64)) & pref) != 0:
                    continue
                nxt.append((new_ext, new_int, j + 1, d + 1, _pop64(new_ext), _pop64(new_int)))
        if not nxt:
            break
        nxt.sort(key=lambda c: (c[0], c[1]))
        all_concepts.extend(nxt)
        frontier = nxt
        levels += 1

    raw = b"".join(ST_PCBO_CONCEPT.pack(*c) for c in all_concepts)
    return PcboResult(raw, GR.blake3_hash(raw).hex(), len(all_concepts), levels, 0)


def bb3_pcbo_run(
    runner: GR.HipModuleRunner,
    attr_extents: Sequence[int],
    *,
    max_depth: int = 4,
    num_objects: int = 64,
    init_cap: int = 1024,
) -> PcboResult:
    """Launch Wave32 BFS `PCbO` (`bb3_pcbo_bfs_step`, <= 36 VGPR, 0 LDS, 0 scratch) on RX 7900 XTX."""
    num_attrs = min(64, len(attr_extents))
    exts64 = [(int(attr_extents[k]) & MASK64) if k < num_attrs else 0 for k in range(64)]
    full_obj = ((1 << num_objects) - 1) & MASK64
    root_int = 0
    for k in range(num_attrs):
        if (full_obj & exts64[k]) == full_obj:
            root_int |= 1 << k
    root = (full_obj, root_int, 0, 0, _pop64(full_obj), _pop64(root_int))
    all_concepts: List[Tuple[int, int, int, int, int, int]] = [root]
    frontier: List[Tuple[int, int, int, int, int, int]] = [root]

    d_ext = runner.upload_bytes(struct.pack("<64Q", *exts64))
    d_cnt = runner.zeros(8)
    retry_count = 0
    levels = 0
    try:
        for _depth in range(max_depth):
            if not frontier:
                break
            f_bytes = b"".join(ST_PCBO_CONCEPT.pack(*c) for c in frontier)
            d_front = runner.upload_bytes(f_bytes)
            cur_cap = max(1, int(init_cap))
            d_next: Optional[ctypes.c_void_p] = None
            try:
                while True:
                    if d_next is not None:
                        runner.free(d_next)
                        d_next = None
                    d_next = runner.zeros(cur_cap * SIZE_PCBO_CONCEPT)
                    runner.memset_async(d_cnt, 0, 8)
                    runner.sync_stream()
                    runner.launch(
                        "bb3_pcbo_bfs_step",
                        len(frontier) * 64,
                        [
                            d_ext,
                            GR.u32(num_attrs),
                            d_front,
                            GR.u32(len(frontier)),
                            GR.u32(cur_cap),
                            d_next,
                            d_cnt,
                        ],
                        block_x=256,
                    )
                    emitted, ovf = struct.unpack("<2I", runner.download_bytes(d_cnt, 8))
                    if ovf == 0:
                        break
                    retry_count += 1
                    cur_cap = max(cur_cap * 2, 2)
                if emitted == 0:
                    break
                nxt_raw = runner.download_bytes(d_next, emitted * SIZE_PCBO_CONCEPT)
                nxt = [
                    ST_PCBO_CONCEPT.unpack_from(nxt_raw, i * SIZE_PCBO_CONCEPT)
                    for i in range(emitted)
                ]
                nxt.sort(key=lambda c: (c[0], c[1]))
                all_concepts.extend(nxt)
                frontier = nxt
                levels += 1
            finally:
                if d_next is not None:
                    runner.free(d_next)
                runner.free(d_front)
        raw = b"".join(ST_PCBO_CONCEPT.pack(*c) for c in all_concepts)
        return PcboResult(raw, GR.blake3_hash(raw).hex(), len(all_concepts), levels, retry_count)
    finally:
        runner.free(d_cnt)
        runner.free(d_ext)


def cpu_lattice_score_run(
    candidates_bytes: bytes,
    *,
    epsilon_q10: int = 16,
) -> ScoreResult:
    """Bit-exact CPU reference replay of `bb3_archive_score` + `bb3_pareto_d2_filter`."""
    if len(candidates_bytes) % SIZE_GENESIS_CAND != 0:
        raise ValueError("candidates_bytes must be a multiple of 256 B")
    cnt = len(candidates_bytes) // SIZE_GENESIS_CAND
    if cnt == 0:
        return ScoreResult(b"", GR.blake3_hash(b"").hex(), 0, 0, 0, 0)

    cands = [
        unpack_genesis_candidate(candidates_bytes[i * SIZE_GENESIS_CAND : (i + 1) * SIZE_GENESIS_CAND])
        for i in range(cnt)
    ]
    peer_lim = min(cnt, 128)
    stage1: List[List[int]] = []

    for i in range(cnt):
        me = cands[i]
        sat_pop = min(int(me["sat_popcount"]), 1024)
        info_bits_q10 = log2_binom_q10(1024, sat_pop)
        semsig = me["semsig"]
        neg_fold = 0
        for w in compute_neginv_lsh16(semsig):  # type: ignore[arg-type]
            neg_fold ^= w
        my_lsh = int(me["anchor_lsh64"])
        my_fam = int(me["family_id"])
        raw_flow = 0
        for p in range(peer_lim):
            if p == i:
                continue
            peer = cands[p]
            if int(peer["anchor_lsh64"]) == my_lsh:
                continue
            if (int(peer["flags"]) & FL_GATE_T_DYN) == 0:
                continue
            psemsig = peer["semsig"]
            shared = 0
            for b in range(8):
                shared += _pop64(int(semsig[b]) & int(psemsig[b]))  # type: ignore[index]
            if shared >= 128:
                raw_flow += 4 if int(peer["family_id"]) != my_fam else 1
        bf_q10 = 0 if raw_flow == 0 else (ilog2_q10(raw_flow + 1) << 1)
        fl = int(me["flags"])
        inv_lo = int(me["payload_u64"][7]) & MASK32  # type: ignore[index]
        law_cnt = _pop32(inv_lo)
        dyn_d = int(me["dyn_desc"])
        quot_id = (dyn_d >> 16) & 0xFF
        gate_t = 1 if ((fl & FL_GATE_T_DYN) and (fl & FL_MODEL_GE2) and sat_pop >= 64 and quot_id > 0) else 0
        gain = (
            (law_cnt * 768)
            + (quot_id * 384)
            + (1024 if (fl & FL_REVERSIBLE) else 0)
            + (1280 if (fl & FL_CONFLUENT) else 0)
            + (1024 if (fl & FL_GPSYNC_T2) else 0)
            + (ilog2_q10(info_bits_q10 + 1) >> 1)
            + (bf_q10 >> 2)
        )
        cost = (int(me["eff_depth_q10"]) >> 1) + (int(me["raw_complexity_q10"]) >> 2)
        mdl_q10 = (gain - cost) if (gate_t and gain > cost) else 0
        amask = (ARCH_IN_S if (fl & FL_MODEL_GE2) else 0) | (ARCH_GATE_T if gate_t else ARCH_NULL_REJ)
        s_bin = (my_fam << 24) | (dyn_d & 0x00FFFFFF)
        stage1.append([
            int(me["canon_key"]), int(me["work_id"]), int(me["local_idx"]),
            info_bits_q10, mdl_q10, bf_q10, int(me["eff_depth_q10"]),
            s_bin, amask, 0, dyn_d, neg_fold & MASK64, 0,
        ])

    out_chunks: List[bytes] = []
    s_cnt = t_cnt = p_cnt = 0
    for i in range(cnt):
        rec = list(stage1[i])
        my_comp = int(cands[i]["raw_complexity_q10"])
        my_fam = int(cands[i]["family_id"])
        my_strat = int(cands[i]["stratum"])
        dom_t = 0
        dom_p = 0
        if rec[8] & ARCH_GATE_T:
            for j in range(cnt):
                if j == i:
                    continue
                if (stage1[j][8] & ARCH_GATE_T) == 0:
                    continue
                if int(cands[j]["family_id"]) == my_fam and int(cands[j]["stratum"]) == my_strat:
                    j_mdl, j_dep = stage1[j][4], stage1[j][6]
                    if (j_mdl >= rec[4] + epsilon_q10 and j_dep <= rec[6]) or (
                        j_mdl >= rec[4] and j_dep + epsilon_q10 <= rec[6]
                    ):
                        dom_t += 1
                if int(cands[j]["family_id"]) == my_fam:
                    j_bf, j_cp = stage1[j][5], int(cands[j]["raw_complexity_q10"])
                    if (j_bf >= rec[5] + epsilon_q10 and j_cp <= my_comp) or (
                        j_bf >= rec[5] and j_cp + epsilon_q10 <= my_comp
                    ):
                        dom_p += 1
            if dom_t == 0:
                rec[8] |= ARCH_IN_T
            if dom_p == 0 and rec[5] > 0:
                rec[8] |= ARCH_IN_P
        else:
            dom_t = 0xFFFFFFFF
        rec[9] = dom_t
        h = _sm64_mix(rec[0] ^ (rec[1] << 32) ^ rec[2])
        h = _sm64_mix(h ^ (rec[3] | (rec[4] << 32)))
        h = _sm64_mix(h ^ (rec[5] | (rec[6] << 32)))
        h = _sm64_mix(h ^ (rec[7] | (rec[8] << 32)))
        h = _sm64_mix(h ^ (rec[9] | (rec[10] << 32)))
        rec[12] = _sm64_mix(h ^ rec[11])
        if rec[8] & ARCH_IN_S:
            s_cnt += 1
        if rec[8] & ARCH_IN_T:
            t_cnt += 1
        if rec[8] & ARCH_IN_P:
            p_cnt += 1
        out_chunks.append(ST_ARCHIVE_SCORE.pack(*rec))

    raw = b"".join(out_chunks)
    return ScoreResult(raw, GR.blake3_hash(raw).hex(), cnt, s_cnt, t_cnt, p_cnt)


def bb3_lattice_score_run(
    runner: GR.HipModuleRunner,
    candidates_bytes: bytes,
    *,
    epsilon_q10: int = 16,
) -> ScoreResult:
    """Launch `bb3_archive_score` + `bb3_pareto_d2_filter` (`<= 36` VGPR, `0` LDS) on RX 7900 XTX."""
    if len(candidates_bytes) % SIZE_GENESIS_CAND != 0:
        raise ValueError("candidates_bytes must be a multiple of 256 B")
    cnt = len(candidates_bytes) // SIZE_GENESIS_CAND
    if cnt == 0:
        return ScoreResult(b"", GR.blake3_hash(b"").hex(), 0, 0, 0, 0)

    d_cands = runner.upload_bytes(candidates_bytes)
    d_lut = runner.upload_bytes(struct.pack("<65H", *LOG2_LUT_Q10))
    d_fact = runner.upload_bytes(struct.pack("<1025I", *LOG2_FACT_Q10))
    d_s1 = runner.zeros(cnt * SIZE_ARCHIVE_SCORE)
    d_s2 = runner.zeros(cnt * SIZE_ARCHIVE_SCORE)
    try:
        runner.launch("bb3_archive_score", cnt, [d_cands, GR.u32(cnt), d_lut, d_fact, d_s1], block_x=256)
        runner.launch(
            "bb3_pareto_d2_filter",
            cnt,
            [d_cands, d_s1, d_s2, GR.u32(cnt), GR.u32(epsilon_q10)],
            block_x=256,
        )
        raw = runner.download_bytes(d_s2, cnt * SIZE_ARCHIVE_SCORE)
        s_cnt = t_cnt = p_cnt = 0
        for i in range(cnt):
            amask = struct.unpack_from("<I", raw, i * SIZE_ARCHIVE_SCORE + 36)[0]
            if amask & ARCH_IN_S:
                s_cnt += 1
            if amask & ARCH_IN_T:
                t_cnt += 1
            if amask & ARCH_IN_P:
                p_cnt += 1
        return ScoreResult(raw, GR.blake3_hash(raw).hex(), cnt, s_cnt, t_cnt, p_cnt)
    finally:
        runner.free(d_s2)
        runner.free(d_s1)
        runner.free(d_fact)
        runner.free(d_lut)
        runner.free(d_cands)


# ---------------------------------------------------------------------------
# Part 4: Self-Contained `EProofInstance`, Full-Semantic `SilVM-0`, Pure Module-A `Spec_EProof`
#         & Real Ring-2 `ANTI-VAC-EPROOF-1..4` (`Spec_EProof(bad) -> Empty`)
# ---------------------------------------------------------------------------

EPROOF_VM_MEM_WORDS: int = 256


def pack_eproof_instance_slice(problem_bytes: bytes, tape_bytes: bytes) -> Tuple[int, ...]:
    """Pack (`EGraphProblem` 4096 B, `EProofTape` 2048 B) into canonical `EProofInstance` `WordSlice`.

    Frozen `WordSlice` schema (independently decoded by clean-room `tests/oracles/oracle_part_b.py`):
      [0..9] header: [magic, status, N, R, C, S, ql, qr, def_mask_proven, prob_flags]
      [10 .. 10+N-1]          nodes: orig_lo[i] | (orig_hi[i] << 32)
      [10+N .. +4*R-1]        rules: 4 u64/rule: (rid|rkind<<32, lhs_os|rhs_os<<32, req_dm|wfl<<32, ln|rn<<32)
      [10+N+4*R .. +C-1]      csr:   csr_pool[k] (u32 zero-extended to u64)
      [10+N+4*R+C .. +4*S-1]  steps: 4 u64/step (meta_packed, nodes_packed, from_orig_packed, to_orig_packed)
    """
    if len(problem_bytes) != SIZE_EGRAPH_PROBLEM:
        raise ValueError(f"problem_bytes must be {SIZE_EGRAPH_PROBLEM} B, got {len(problem_bytes)}")
    if len(tape_bytes) != SIZE_EPROOF_TAPE:
        raise ValueError(f"tape_bytes must be {SIZE_EPROOF_TAPE} B, got {len(tape_bytes)}")
    phdr = struct.unpack_from("<16I", problem_bytes, 0)
    num_nodes = min(phdr[0], EG_MAX_NODES)
    num_rules = min(phdr[1], EG_MAX_RULES)
    csr_len = min(phdr[2], EG_MAX_CSR)
    ql_p, qr_p, defm_p, pflags = phdr[4], phdr[5], phdr[6], phdr[7]

    thdr = ST_EPROOF_HDR.unpack_from(tape_bytes, 0)
    magic, status, nsteps = thdr[0], thdr[1], min(thdr[2], EG_MAX_STEPS)
    ql_t, qr_t, defm_t = thdr[3], thdr[4], thdr[5]
    # Keep tape header fields consistent; mismatches force status=0
    if ql_t != ql_p or qr_t != qr_p or defm_t != defm_p:
        status = TAPE_NOT_PROVED

    orig_lo = ST_U32_128.unpack_from(problem_bytes, 64)
    orig_hi = ST_U32_128.unpack_from(problem_bytes, 64 + 512)
    rules = [ST_EGRAPH_RULE.unpack_from(problem_bytes, 64 + 1024 + i * 32) for i in range(num_rules)]
    csr_pool = ST_U32_368.unpack_from(problem_bytes, 64 + 1024 + 1024 + 512)

    words: List[int] = [
        magic & MASK64,
        status & MASK64,
        num_nodes & MASK64,
        num_rules & MASK64,
        csr_len & MASK64,
        nsteps & MASK64,
        ql_p & MASK64,
        qr_p & MASK64,
        defm_p & MASK64,
        pflags & MASK64,
    ]
    for i in range(num_nodes):
        words.append((orig_lo[i] & MASK32) | ((orig_hi[i] & MASK32) << 32))
    for rl in rules:
        words.append((rl[0] & MASK32) | ((rl[1] & MASK32) << 32))
        words.append((rl[2] & MASK32) | ((rl[3] & MASK32) << 32))
        words.append((rl[4] & MASK32) | ((rl[7] & MASK32) << 32))
        words.append((rl[5] & MASK32) | ((rl[6] & MASK32) << 32))
    for k in range(csr_len):
        words.append(csr_pool[k] & MASK32)
    for s in range(nsteps):
        st = ST_EPROOF_STEP.unpack_from(tape_bytes, 64 + s * 32)
        words.extend(w & MASK64 for w in st)
    return tuple(words)


def build_silvm_eproof_checker_prog() -> Tuple[int, ...]:
    """Assemble full-semantic pure-integer `SilVM-0` `EProofInstance` checker (`r0 = 1` iff valid).

    Checks ALL semantic soundness conditions (SM-09..SM-12):
      1. Header magic/status/bounds & exact slice length `10 + N + 4*R + C + 4*S`.
      2. Flat UF representative array in `mem[0..N-1]` initialized to `mem[x] = x`.
      3. Per step `s = 0..S-1`:
         - `na < N`, `nb < N`, exact node-table binding (`f_orig == node[na]`, `t_orig == node[nb]`).
         - Strict sort equality `sort(f_orig) == sort(t_orig) == step_sort` (blocks SM-11 cross-sort).
         - Strict `DefMask` guards on `req_def_mask`, `f_orig`, `t_orig` (blocks SM-11 `1/0`).
         - `STEP_REFL (1)`: `na == nb`.
         - `STEP_RULE_INST (3)` / `STEP_PARTIAL_GUARD (7)`: concrete Rule-Table lookup matching
           `(rule_id, rule_kind, sort, req_def_mask, unordered (na, nb))`.
         - `STEP_ASSOC_REASSOC (4)`: `(prob_flags & 2) != 0`, identical `op_sym`/`def_guard`,
           strict left-to-right ordered chain equality of `rep`-resolved leaves (blocks SM-10 `ab=ba`).
         - `STEP_AC_MULTISET (5)`: `(prob_flags & 1) != 0`, identical `op_sym`/`def_guard`,
           exact per-element multiplicity equality `forall c < N, mult(na, c) == mult(nb, c)`
           plus all leaf IDs `< N` and non-empty (blocks SM-09 `xx=x` set-dedup).
         - `STEP_CONG_ORDERED (6)`: identical `op_sym`/`def_guard`/`is_csr`/`op_kind`;
           for `CSR_HYPEREDGE`: exact `len_a == len_b >= 2`, `in_a == in_b`, `out_a == out_b`,
           `2 + in + out == len`, strict positional wire equality `rep(w_a) == rep(w_b)` (+
           `RULE_HYPEREDGE` lookup if `rule_id != 0`; blocks SM-12 swapped Fredkin wires);
           for direct `kind >= 2`: `rule_id == 0`, `flags_a == flags_b`, `rep(c0_a)==rep(c0_b)`,
           `rep(c1_a)==rep(c1_b)`.
         - Flat UF union: `lo = min(rep[na], rep[nb])`, `hi = max(...)`, replace `hi -> lo` in `mem[0..N-1]`.
      4. Final entitlement: `mem[ql] == mem[qr]`.
    """
    asm = S.SilVMAssembler()
    # Fixed register map (16 regs: r0..r15)
    r0 = asm.alloc("r0")     # final return & scratch
    r1 = asm.alloc("r1")     # constant 1
    r2 = asm.alloc("r2")     # constant 0
    r3 = asm.alloc("r3")     # scratch a
    r4 = asm.alloc("r4")     # scratch b
    r5 = asm.alloc("r5")     # scratch c
    r6 = asm.alloc("r6")     # scratch d
    r7 = asm.alloc("r7")     # scratch e
    r8 = asm.alloc("r8")     # scratch f
    r9 = asm.alloc("r9")     # scratch g
    r10 = asm.alloc("r10")   # scratch h
    r11 = asm.alloc("r11")   # scratch i
    r12 = asm.alloc("r12")   # scratch j
    r13 = asm.alloc("r13")   # scratch k
    r14 = asm.alloc("r14")   # cond / carry
    r15 = asm.alloc("r15")   # addr scratch

    # Scratchpad memory slots (mem[0..127]=UF rep, mem[128..159]=bufA, mem[160..191]=bufB)
    M_N, M_R, M_C, M_S = 192, 193, 194, 195
    M_QL, M_QR, M_DEFM, M_PFLAGS = 196, 197, 198, 199
    M_RBASE, M_CBASE, M_SBASE, M_STEP = 200, 201, 202, 203
    M_META, M_NA, M_NB, M_FORIG, M_TORIG = 204, 205, 206, 207, 208
    M_SORT, M_RID, M_SK, M_SYM = 209, 210, 211, 212
    M_LA, M_LB, M_C_IDX, M_ACC = 213, 214, 215, 216
    M_WANT_RK = 217

    def ld_m(rd: int, slot: int) -> None:
        asm.movi(r15, slot)
        asm.load_mem(rd, r15)

    def st_m(slot: int, rs: int) -> None:
        asm.movi(r15, slot)
        asm.store_mem(r15, rs)

    def br_ne(a: int, b: int, lbl: str) -> None:
        asm.bit_xor(r14, a, b)
        asm.br_if(r14, lbl)

    def br_ge(a: int, b: int, lbl: str) -> None:
        # branch if a >= b  <=>  !(a < b)
        asm.lt(r14, a, b)
        asm.bit_xor(r14, r14, r1)
        asm.br_if(r14, lbl)

    def br_gt(a: int, b: int, lbl: str) -> None:
        # branch if a > b  <=>  b < a
        asm.lt(r14, b, a)
        asm.br_if(r14, lbl)

    def add_u(rd: int, a: int, b: int) -> None:
        asm.add_carry(rd, r14, a, b, r2)

    def sub_u(rd: int, a: int, b: int) -> None:
        asm.sub_borrow(rd, r14, a, b, r2)

    asm.movi(r0, 0)
    asm.movi(r1, 1)
    asm.movi(r2, 0)

    # Check mem_len >= 256 and len_in >= 10
    asm.len_mem(r3)
    asm.movi(r4, EPROOF_VM_MEM_WORDS)
    asm.lt(r14, r3, r4)
    asm.br_if(r14, "fail")

    asm.len_in(r3)
    asm.movi(r4, 10)
    asm.lt(r14, r3, r4)
    asm.br_if(r14, "fail")

    # Header[0]: magic == TAPE_MAGIC
    asm.movi(r15, 0)
    asm.load_in(r3, r15)
    asm.mov64(r4, TAPE_MAGIC, r5)
    br_ne(r3, r4, "fail")

    # Header[1]: status == 1
    asm.movi(r15, 1)
    asm.load_in(r3, r15)
    br_ne(r3, r1, "fail")

    # Load Header[2..9] into M_N..M_PFLAGS
    for idx, slot in ((2, M_N), (3, M_R), (4, M_C), (5, M_S), (6, M_QL), (7, M_QR), (8, M_DEFM), (9, M_PFLAGS)):
        asm.movi(r15, idx)
        asm.load_in(r3, r15)
        st_m(slot, r3)

    # Bounds: 1 <= N <= 128, R <= 32, C <= 368, 1 <= S <= 62, ql < N, qr < N
    ld_m(r3, M_N)
    asm.eq(r14, r3, r2)
    asm.br_if(r14, "fail")
    asm.movi(r4, EG_MAX_NODES)
    br_gt(r3, r4, "fail")

    ld_m(r4, M_R)
    asm.movi(r5, EG_MAX_RULES)
    br_gt(r4, r5, "fail")

    ld_m(r5, M_C)
    asm.movi(r6, EG_MAX_CSR)
    br_gt(r5, r6, "fail")

    ld_m(r6, M_S)
    asm.eq(r14, r6, r2)
    asm.br_if(r14, "fail")
    asm.movi(r7, EG_MAX_STEPS)
    br_gt(r6, r7, "fail")

    ld_m(r7, M_QL)
    br_ge(r7, r3, "fail")
    ld_m(r7, M_QR)
    br_ge(r7, r3, "fail")

    # Compute bases: r_base = 10 + N, c_base = r_base + 4*R, s_base = c_base + C, end = s_base + 4*S == len_in
    asm.movi(r7, 10)
    add_u(r7, r7, r3)      # r_base
    st_m(M_RBASE, r7)
    asm.movi(r8, 2)
    asm.shl(r9, r4, r8)    # 4*R
    add_u(r7, r7, r9)      # c_base
    st_m(M_CBASE, r7)
    add_u(r7, r7, r5)      # s_base
    st_m(M_SBASE, r7)
    asm.shl(r9, r6, r8)    # 4*S
    add_u(r7, r7, r9)      # total expected len
    asm.len_in(r9)
    br_ne(r7, r9, "fail")

    # Init flat UF: mem[x] = x for x = 0..N-1
    asm.movi(r4, 0)
    asm.label("uf_init")
    br_ge(r4, r3, "uf_init_done")
    asm.store_mem(r4, r4)
    add_u(r4, r4, r1)
    asm.br_if(r1, "uf_init")
    asm.label("uf_init_done")

    # Step loop: step = 0..S-1
    st_m(M_STEP, r2)
    asm.label("step_loop")
    ld_m(r3, M_STEP)
    ld_m(r4, M_S)
    br_ge(r3, r4, "steps_done")

    # Load step[s] = (meta, nodes, f_orig, t_orig)
    ld_m(r5, M_SBASE)
    asm.movi(r6, 2)
    asm.shl(r6, r3, r6)
    add_u(r5, r5, r6)
    asm.load_in(r6, r5)
    st_m(M_META, r6)
    add_u(r5, r5, r1)
    asm.load_in(r7, r5)    # nodes
    add_u(r5, r5, r1)
    asm.load_in(r8, r5)    # f_orig
    st_m(M_FORIG, r8)
    add_u(r5, r5, r1)
    asm.load_in(r9, r5)    # t_orig
    st_m(M_TORIG, r9)

    # Unpack na, nb; check na < N, nb < N
    asm.movi(r10, MASK32)
    asm.bit_and(r11, r7, r10)  # na
    st_m(M_NA, r11)
    asm.movi(r10, 32)
    asm.shr(r12, r7, r10)      # nb
    st_m(M_NB, r12)
    ld_m(r3, M_N)
    br_ge(r11, r3, "fail")
    br_ge(r12, r3, "fail")

    # Node-table binding: f_orig == inp[10 + na] && t_orig == inp[10 + nb]
    asm.movi(r10, 10)
    add_u(r4, r10, r11)
    asm.load_in(r4, r4)
    br_ne(r4, r8, "fail")
    add_u(r4, r10, r12)
    asm.load_in(r4, r4)
    br_ne(r4, r9, "fail")

    # Extract f_hi (r8>>32), t_hi (r9>>32)
    asm.movi(r10, 32)
    asm.shr(r8, r8, r10)   # f_hi
    asm.shr(r9, r9, r10)   # t_hi

    # Strict sort equality: sort(f_hi) == sort(t_hi) == step_sort (meta[39:32])
    asm.movi(r10, 12)
    asm.shr(r3, r8, r10)
    asm.movi(r4, 0xF)
    asm.bit_and(r3, r3, r4)   # sort(f)
    asm.shr(r5, r9, r10)
    asm.bit_and(r5, r5, r4)   # sort(t)
    br_ne(r3, r5, "fail")
    asm.movi(r10, 32)
    asm.shr(r5, r6, r10)
    asm.movi(r4, 0xFF)
    asm.bit_and(r5, r5, r4)   # step_sort
    br_ne(r3, r5, "fail")
    st_m(M_SORT, r3)

    # Strict DefMask checks: req_mask (meta>>40), guard(f_hi), guard(t_hi)
    ld_m(r11, M_DEFM)
    asm.movi(r10, 40)
    asm.shr(r3, r6, r10)
    asm.bit_and(r4, r11, r3)
    br_ne(r4, r3, "fail")

    # guard(f_hi)
    asm.movi(r10, 8)
    asm.shr(r3, r8, r10)
    asm.movi(r4, 0xF)
    asm.bit_and(r3, r3, r4)
    asm.eq(r14, r3, r2)
    asm.br_if(r14, "fg_ok")
    sub_u(r3, r3, r1)
    asm.shl(r3, r1, r3)
    asm.bit_and(r4, r11, r3)
    br_ne(r4, r3, "fail")
    asm.label("fg_ok")

    # guard(t_hi)
    asm.movi(r10, 8)
    asm.shr(r3, r9, r10)
    asm.movi(r4, 0xF)
    asm.bit_and(r3, r3, r4)
    asm.eq(r14, r3, r2)
    asm.br_if(r14, "tg_ok")
    sub_u(r3, r3, r1)
    asm.shl(r3, r1, r3)
    asm.bit_and(r4, r11, r3)
    br_ne(r4, r3, "fail")
    asm.label("tg_ok")

    # Extract step_kind = meta & 0xFFFF, step_rule_id = (meta >> 16) & 0xFFFF, sym = (f_hi >> 16) & 0xFF
    asm.movi(r4, 0xFFFF)
    asm.bit_and(r3, r6, r4)
    st_m(M_SK, r3)
    asm.movi(r10, 16)
    asm.shr(r5, r6, r10)
    asm.bit_and(r5, r5, r4)
    st_m(M_RID, r5)
    asm.shr(r5, r8, r10)
    asm.movi(r4, 0xFF)
    asm.bit_and(r5, r5, r4)
    st_m(M_SYM, r5)

    # Dispatch step_kind
    asm.movi(r4, STEP_REFL)
    asm.eq(r14, r3, r4)
    asm.br_if(r14, "do_refl")
    asm.movi(r4, STEP_RULE_INST)
    asm.eq(r14, r3, r4)
    asm.br_if(r14, "do_rule_direct")
    asm.movi(r4, STEP_PARTIAL_GUARD)
    asm.eq(r14, r3, r4)
    asm.br_if(r14, "do_rule_partial")
    asm.movi(r4, STEP_ASSOC_REASSOC)
    asm.eq(r14, r3, r4)
    asm.br_if(r14, "do_assoc")
    asm.movi(r4, STEP_AC_MULTISET)
    asm.eq(r14, r3, r4)
    asm.br_if(r14, "do_ac")
    asm.movi(r4, STEP_CONG_ORDERED)
    asm.eq(r14, r3, r4)
    asm.br_if(r14, "do_cong")
    asm.br_if(r1, "fail")

    # --- STEP_REFL: na == nb ---
    asm.label("do_refl")
    ld_m(r3, M_NA)
    ld_m(r4, M_NB)
    br_ne(r3, r4, "fail")
    asm.br_if(r1, "step_ok_union")

    # --- STEP_RULE_INST / STEP_PARTIAL_GUARD / RULE_HYPEREDGE rule-table scan ---
    asm.label("do_rule_direct")
    asm.movi(r3, RULE_DIRECT_EQ)
    st_m(M_WANT_RK, r3)
    asm.br_if(r1, "scan_rules")

    asm.label("do_rule_partial")
    asm.movi(r3, RULE_PARTIAL_GUARD)
    st_m(M_WANT_RK, r3)

    asm.label("scan_rules")
    # Scan r = 0..R-1 for rule matching (M_RID, M_WANT_RK, M_SORT, M_DEFM, unordered(M_NA, M_NB))
    asm.movi(r3, 0)         # r = 0
    ld_m(r4, M_R)
    ld_m(r5, M_RBASE)
    asm.label("rscan_loop")
    br_ge(r3, r4, "fail")
    asm.movi(r6, 2)
    asm.shl(r6, r3, r6)
    add_u(r6, r5, r6)       # addr of rule r
    asm.load_in(r7, r6)     # w0: rid | rkind<<32
    add_u(r6, r6, r1)
    asm.load_in(r8, r6)     # w1: lhs_os | rhs_os<<32
    add_u(r6, r6, r1)
    asm.load_in(r9, r6)     # w2: req_dm | wflags<<32
    add_u(r6, r6, r1)
    asm.load_in(r10, r6)    # w3: ln | rn<<32

    asm.movi(r11, MASK32)
    asm.bit_and(r12, r7, r11)   # rid
    ld_m(r13, M_RID)
    br_ne(r12, r13, "rscan_next")
    asm.movi(r12, 32)
    asm.shr(r12, r7, r12)       # rkind
    ld_m(r13, M_WANT_RK)
    br_ne(r12, r13, "rscan_next")

    # Sort check: lhs_sort == rhs_sort == M_SORT
    ld_m(r13, M_SORT)
    asm.movi(r12, 12)
    asm.shr(r12, r8, r12)
    asm.movi(r6, 0xF)
    asm.bit_and(r12, r12, r6)
    br_ne(r12, r13, "rscan_next")
    asm.movi(r12, 44)
    asm.shr(r12, r8, r12)
    asm.bit_and(r12, r12, r6)
    br_ne(r12, r13, "rscan_next")

    # DefMask check: (defm & req_dm) == req_dm
    asm.bit_and(r12, r9, r11)   # req_dm
    ld_m(r13, M_DEFM)
    asm.bit_and(r6, r13, r12)
    br_ne(r6, r12, "rscan_next")

    # Node endpoints: (ln==na && rn==nb) || (ln==nb && rn==na)
    asm.bit_and(r12, r10, r11)  # ln
    asm.movi(r6, 32)
    asm.shr(r13, r10, r6)       # rn
    ld_m(r6, M_NA)
    ld_m(r7, M_NB)
    asm.bit_xor(r8, r12, r6)
    asm.bit_xor(r9, r13, r7)
    asm.bit_or(r8, r8, r9)
    asm.eq(r14, r8, r2)
    asm.br_if(r14, "step_ok_union")
    asm.bit_xor(r8, r12, r7)
    asm.bit_xor(r9, r13, r6)
    asm.bit_or(r8, r8, r9)
    asm.eq(r14, r8, r2)
    asm.br_if(r14, "step_ok_union")

    asm.label("rscan_next")
    add_u(r3, r3, r1)
    asm.br_if(r1, "rscan_loop")

    # --- STEP_ASSOC_REASSOC (SM-10: strictly ordered left-to-right chain!) ---
    asm.label("do_assoc")
    ld_m(r3, M_PFLAGS)
    asm.movi(r4, 2)
    asm.bit_and(r3, r3, r4)
    asm.eq(r14, r3, r2)
    asm.br_if(r14, "fail")
    # Same op_sym & same def_guard on f_orig, t_orig
    ld_m(r3, M_FORIG)
    ld_m(r4, M_TORIG)
    asm.movi(r5, 32)
    asm.shr(r3, r3, r5)
    asm.shr(r4, r4, r5)
    asm.movi(r5, 0x00FF0F00)  # op_sym [23:16] & guard [11:8]
    asm.bit_and(r6, r3, r5)
    asm.bit_and(r7, r4, r5)
    br_ne(r6, r7, "fail")

    # Helper macro: flatten Assoc node (orig_slot) into buf_base (128 or 160), storing length into len_slot
    def emit_flatten_assoc(orig_slot: int, buf_base: int, len_slot: int, tag: str) -> None:
        ld_m(r3, orig_slot)
        asm.movi(r4, 32)
        asm.shr(r5, r3, r4)        # hi
        asm.movi(r4, 27)
        asm.shr(r6, r5, r4)
        asm.bit_and(r6, r6, r1)    # is_csr
        asm.movi(r4, 24)
        asm.shr(r7, r5, r4)
        asm.movi(r4, 7)
        asm.bit_and(r7, r7, r4)    # kind
        asm.eq(r14, r6, r2)
        asm.br_if(r14, f"{tag}_direct")
        # CSR_ASSOC_CHAIN
        asm.movi(r4, CSR_ASSOC_CHAIN)
        br_ne(r7, r4, "fail")
        asm.movi(r4, 0xFFFF)
        asm.bit_and(r8, r3, r4)    # off
        asm.movi(r5, 16)
        asm.shr(r9, r3, r5)
        asm.bit_and(r9, r9, r4)    # cnt
        asm.eq(r14, r9, r2)
        asm.br_if(r14, "fail")
        asm.movi(r4, 32)
        br_gt(r9, r4, "fail")
        add_u(r10, r8, r9)
        ld_m(r11, M_C)
        br_gt(r10, r11, "fail")
        ld_m(r10, M_CBASE)
        ld_m(r11, M_N)
        asm.movi(r12, 0)           # k = 0
        asm.label(f"{tag}_csr_lp")
        br_ge(r12, r9, f"{tag}_csr_done")
        add_u(r13, r8, r12)
        add_u(r13, r10, r13)
        asm.load_in(r4, r13)       # cid
        br_ge(r4, r11, "fail")
        asm.load_mem(r4, r4)       # rep[cid]
        asm.movi(r5, buf_base)
        add_u(r5, r5, r12)
        asm.store_mem(r5, r4)
        add_u(r12, r12, r1)
        asm.br_if(r1, f"{tag}_csr_lp")
        asm.label(f"{tag}_csr_done")
        st_m(len_slot, r9)
        asm.br_if(r1, f"{tag}_done")

        # Direct KIND_BIN_ASSOC (depth <= 2 left-to-right!)
        asm.label(f"{tag}_direct")
        asm.movi(r4, KIND_BIN_ASSOC)
        br_ne(r7, r4, "fail")
        asm.movi(r8, 0)            # out_n = 0
        ld_m(r11, M_N)
        ld_m(r12, M_SYM)
        for ci in (0, 1):
            ld_m(r3, orig_slot)
            if ci == 1:
                asm.movi(r4, 16)
                asm.shr(r3, r3, r4)
            asm.movi(r4, 0xFFFF)
            asm.bit_and(r4, r3, r4)  # ch
            br_ge(r4, r11, "fail")
            asm.movi(r5, 10)
            add_u(r5, r5, r4)
            asm.load_in(r6, r5)      # ch_orig
            asm.movi(r5, 32)
            asm.shr(r7, r6, r5)      # ch_hi
            asm.movi(r5, 27)
            asm.shr(r9, r7, r5)
            asm.bit_and(r9, r9, r1)  # ch_is_csr
            asm.br_if(r9, f"{tag}_leaf_{ci}")
            asm.movi(r5, 24)
            asm.shr(r9, r7, r5)
            asm.movi(r5, 7)
            asm.bit_and(r9, r9, r5)  # ch_kind
            asm.movi(r5, KIND_BIN_ASSOC)
            br_ne(r9, r5, f"{tag}_leaf_{ci}")
            asm.movi(r5, 16)
            asm.shr(r9, r7, r5)
            asm.movi(r5, 0xFF)
            asm.bit_and(r9, r9, r5)  # ch_sym
            br_ne(r9, r12, f"{tag}_leaf_{ci}")
            # Expand ch into (lc0, lc1)
            asm.movi(r5, 0xFFFF)
            asm.bit_and(r9, r6, r5)  # lc0
            br_ge(r9, r11, "fail")
            asm.load_mem(r9, r9)
            asm.movi(r5, buf_base)
            add_u(r5, r5, r8)
            asm.store_mem(r5, r9)
            add_u(r8, r8, r1)
            asm.movi(r5, 16)
            asm.shr(r9, r6, r5)
            asm.movi(r5, 0xFFFF)
            asm.bit_and(r9, r9, r5)  # lc1
            br_ge(r9, r11, "fail")
            asm.load_mem(r9, r9)
            asm.movi(r5, buf_base)
            add_u(r5, r5, r8)
            asm.store_mem(r5, r9)
            add_u(r8, r8, r1)
            asm.br_if(r1, f"{tag}_cnext_{ci}")
            asm.label(f"{tag}_leaf_{ci}")
            asm.load_mem(r9, r4)
            asm.movi(r5, buf_base)
            add_u(r5, r5, r8)
            asm.store_mem(r5, r9)
            add_u(r8, r8, r1)
            asm.label(f"{tag}_cnext_{ci}")
        st_m(len_slot, r8)
        asm.label(f"{tag}_done")

    emit_flatten_assoc(M_FORIG, 128, M_LA, "ascA")
    emit_flatten_assoc(M_TORIG, 160, M_LB, "ascB")

    # Compare ordered chains bufA[0..LA-1] == bufB[0..LB-1]
    ld_m(r3, M_LA)
    ld_m(r4, M_LB)
    asm.eq(r14, r3, r2)
    asm.br_if(r14, "fail")
    br_ne(r3, r4, "fail")
    asm.movi(r5, 0)
    asm.label("asc_cmp")
    br_ge(r5, r3, "step_ok_union")
    asm.movi(r6, 128)
    add_u(r6, r6, r5)
    asm.load_mem(r7, r6)
    asm.movi(r6, 160)
    add_u(r6, r6, r5)
    asm.load_mem(r8, r6)
    br_ne(r7, r8, "fail")
    add_u(r5, r5, r1)
    asm.br_if(r1, "asc_cmp")

    # --- STEP_AC_MULTISET (SM-09: exact per-element multiplicity equality!) ---
    asm.label("do_ac")
    ld_m(r3, M_PFLAGS)
    asm.bit_and(r3, r3, r1)
    asm.eq(r14, r3, r2)
    asm.br_if(r14, "fail")
    ld_m(r3, M_FORIG)
    ld_m(r4, M_TORIG)
    asm.movi(r5, 32)
    asm.shr(r3, r3, r5)
    asm.shr(r4, r4, r5)
    asm.movi(r5, 0x00FF0F00)
    asm.bit_and(r6, r3, r5)
    asm.bit_and(r7, r4, r5)
    br_ne(r6, r7, "fail")

    # Loop c = 0..N-1: compute mult(forig, c) == mult(torig, c)
    st_m(M_C_IDX, r2)
    asm.label("ac_c_loop")
    ld_m(r3, M_C_IDX)
    ld_m(r4, M_N)
    br_ge(r3, r4, "step_ok_union")

    def emit_ac_mult(orig_slot: int, out_slot: int, tag: str) -> None:
        ld_m(r3, orig_slot)
        asm.movi(r4, 32)
        asm.shr(r5, r3, r4)        # hi
        asm.movi(r4, 27)
        asm.shr(r6, r5, r4)
        asm.bit_and(r6, r6, r1)    # is_csr
        asm.movi(r4, 24)
        asm.shr(r7, r5, r4)
        asm.movi(r4, 7)
        asm.bit_and(r7, r7, r4)    # kind
        asm.movi(r8, 0)            # mult_acc = 0
        ld_m(r10, M_C_IDX)         # target c
        ld_m(r11, M_N)
        asm.eq(r14, r6, r2)
        asm.br_if(r14, f"{tag}_dir")
        # CSR_AC_BAG
        asm.movi(r4, CSR_AC_BAG)
        br_ne(r7, r4, "fail")
        asm.movi(r4, 0xFFFF)
        asm.bit_and(r9, r3, r4)    # off
        asm.movi(r5, 16)
        asm.shr(r12, r3, r5)
        asm.bit_and(r12, r12, r4)  # cnt
        asm.eq(r14, r12, r2)
        asm.br_if(r14, "fail")
        asm.movi(r4, 32)
        br_gt(r12, r4, "fail")
        add_u(r4, r9, r12)
        ld_m(r5, M_C)
        br_gt(r4, r5, "fail")
        ld_m(r5, M_CBASE)
        asm.movi(r13, 0)           # k = 0
        asm.label(f"{tag}_csr_lp")
        br_ge(r13, r12, f"{tag}_done")
        add_u(r4, r9, r13)
        add_u(r4, r5, r4)
        asm.load_in(r6, r4)        # entry = cid:16 | mul:16
        asm.movi(r4, 0xFFFF)
        asm.bit_and(r7, r6, r4)    # cid
        br_ge(r7, r11, "fail")
        asm.load_mem(r7, r7)       # rep[cid]
        br_ne(r7, r10, f"{tag}_csr_nx")
        asm.movi(r4, 16)
        asm.shr(r6, r6, r4)
        asm.movi(r4, 0xFFFF)
        asm.bit_and(r6, r6, r4)    # mul
        asm.cmov(r6, r6, r6, r1)       # mul if mul != 0 else 1
        add_u(r8, r8, r6)
        asm.label(f"{tag}_csr_nx")
        add_u(r13, r13, r1)
        asm.br_if(r1, f"{tag}_csr_lp")

        # Direct KIND_BIN_AC
        asm.label(f"{tag}_dir")
        asm.movi(r4, KIND_BIN_AC)
        br_ne(r7, r4, "fail")
        ld_m(r12, M_SYM)
        for ci in (0, 1):
            ld_m(r3, orig_slot)
            if ci == 1:
                asm.movi(r4, 16)
                asm.shr(r3, r3, r4)
            asm.movi(r4, 0xFFFF)
            asm.bit_and(r4, r3, r4)
            br_ge(r4, r11, "fail")
            asm.movi(r5, 10)
            add_u(r5, r5, r4)
            asm.load_in(r6, r5)
            asm.movi(r5, 32)
            asm.shr(r7, r6, r5)
            asm.movi(r5, 27)
            asm.shr(r9, r7, r5)
            asm.bit_and(r9, r9, r1)
            asm.br_if(r9, f"{tag}_lf_{ci}")
            asm.movi(r5, 24)
            asm.shr(r9, r7, r5)
            asm.movi(r5, 7)
            asm.bit_and(r9, r9, r5)
            asm.movi(r5, KIND_BIN_AC)
            br_ne(r9, r5, f"{tag}_lf_{ci}")
            asm.movi(r5, 16)
            asm.shr(r9, r7, r5)
            asm.movi(r5, 0xFF)
            asm.bit_and(r9, r9, r5)
            br_ne(r9, r12, f"{tag}_lf_{ci}")
            # Expand 2 leaves
            asm.movi(r5, 0xFFFF)
            asm.bit_and(r9, r6, r5)
            br_ge(r9, r11, "fail")
            asm.load_mem(r9, r9)
            asm.eq(r14, r9, r10)
            add_u(r8, r8, r14)
            asm.movi(r5, 16)
            asm.shr(r9, r6, r5)
            asm.movi(r5, 0xFFFF)
            asm.bit_and(r9, r9, r5)
            br_ge(r9, r11, "fail")
            asm.load_mem(r9, r9)
            asm.eq(r14, r9, r10)
            add_u(r8, r8, r14)
            asm.br_if(r1, f"{tag}_nx_{ci}")
            asm.label(f"{tag}_lf_{ci}")
            asm.load_mem(r9, r4)
            asm.eq(r14, r9, r10)
            add_u(r8, r8, r14)
            asm.label(f"{tag}_nx_{ci}")

        asm.label(f"{tag}_done")
        st_m(out_slot, r8)

    emit_ac_mult(M_FORIG, M_LA, "acA")
    emit_ac_mult(M_TORIG, M_LB, "acB")
    ld_m(r3, M_LA)
    ld_m(r4, M_LB)
    br_ne(r3, r4, "fail")
    ld_m(r3, M_C_IDX)
    add_u(r3, r3, r1)
    st_m(M_C_IDX, r3)
    asm.br_if(r1, "ac_c_loop")

    # --- STEP_CONG_ORDERED (SM-12: strictly positional HyperEdge & direct congruence!) ---
    asm.label("do_cong")
    ld_m(r3, M_FORIG)
    ld_m(r4, M_TORIG)
    asm.movi(r5, 32)
    asm.shr(r6, r3, r5)      # f_hi
    asm.shr(r7, r4, r5)      # t_hi
    # Require identical op12 [27:16] & def_guard [11:8]
    asm.movi(r5, 0x0FFF0F00)
    asm.bit_and(r8, r6, r5)
    asm.bit_and(r9, r7, r5)
    br_ne(r8, r9, "fail")

    asm.movi(r5, 27)
    asm.shr(r8, r6, r5)
    asm.bit_and(r8, r8, r1)  # is_csr
    asm.movi(r5, 24)
    asm.shr(r9, r6, r5)
    asm.movi(r5, 7)
    asm.bit_and(r9, r9, r5)  # kind
    asm.eq(r14, r8, r2)
    asm.br_if(r14, "cong_direct")

    # CSR_HYPEREDGE strictly positional wire check
    asm.movi(r5, CSR_HYPEREDGE)
    br_ne(r9, r5, "fail")
    asm.movi(r5, 0xFFFF)
    asm.bit_and(r8, r3, r5)  # off_a
    asm.bit_and(r9, r4, r5)  # off_b
    asm.movi(r10, 16)
    asm.shr(r11, r3, r10)
    asm.bit_and(r11, r11, r5)  # len_a
    asm.shr(r12, r4, r10)
    asm.bit_and(r12, r12, r5)  # len_b
    br_ne(r11, r12, "fail")
    asm.movi(r5, 2)
    asm.lt(r14, r11, r5)
    asm.br_if(r14, "fail")
    ld_m(r5, M_C)
    add_u(r10, r8, r11)
    br_gt(r10, r5, "fail")
    add_u(r10, r9, r12)
    br_gt(r10, r5, "fail")

    # Check in_a==in_b, out_a==out_b, 2+in+out==len_a
    ld_m(r5, M_CBASE)
    add_u(r6, r5, r8)
    add_u(r7, r5, r9)
    asm.load_in(r10, r6)      # in_a
    asm.load_in(r12, r7)      # in_b
    br_ne(r10, r12, "fail")
    add_u(r6, r6, r1)
    add_u(r7, r7, r1)
    asm.load_in(r12, r6)      # out_a
    asm.load_in(r13, r7)      # out_b
    br_ne(r12, r13, "fail")
    add_u(r10, r10, r12)      # total_wires = in + out
    asm.movi(r13, 2)
    add_u(r13, r10, r13)
    br_ne(r13, r11, "fail")

    # Strict positional wire equality: w = 0..total_wires-1
    ld_m(r11, M_N)
    asm.movi(r12, 0)
    asm.label("wire_loop")
    br_ge(r12, r10, "wire_ok")
    add_u(r6, r6, r1)
    add_u(r7, r7, r1)
    asm.load_in(r3, r6)
    asm.load_in(r4, r7)
    br_ge(r3, r11, "fail")
    br_ge(r4, r11, "fail")
    asm.load_mem(r3, r3)
    asm.load_mem(r4, r4)
    br_ne(r3, r4, "fail")
    add_u(r12, r12, r1)
    asm.br_if(r1, "wire_loop")

    asm.label("wire_ok")
    ld_m(r3, M_RID)
    asm.eq(r14, r3, r2)
    asm.br_if(r14, "step_ok_union")
    asm.movi(r3, RULE_HYPEREDGE)
    st_m(M_WANT_RK, r3)
    asm.br_if(r1, "scan_rules")

    # Direct ordered congruence (kind >= 2, flags equal, rep(c0_a)==rep(c0_b), rep(c1_a)==rep(c1_b))
    asm.label("cong_direct")
    ld_m(r5, M_RID)
    br_ne(r5, r2, "fail")
    asm.movi(r5, 2)
    asm.lt(r14, r9, r5)
    asm.br_if(r14, "fail")
    asm.movi(r5, 0xFF)
    asm.bit_and(r8, r6, r5)
    asm.bit_and(r9, r7, r5)
    br_ne(r8, r9, "fail")
    ld_m(r11, M_N)
    asm.movi(r5, 0xFFFF)
    asm.bit_and(r8, r3, r5)  # c0a
    asm.bit_and(r9, r4, r5)  # c0b
    br_ge(r8, r11, "fail")
    br_ge(r9, r11, "fail")
    asm.load_mem(r8, r8)
    asm.load_mem(r9, r9)
    br_ne(r8, r9, "fail")
    asm.movi(r10, 16)
    asm.shr(r8, r3, r10)
    asm.bit_and(r8, r8, r5)  # c1a
    asm.shr(r9, r4, r10)
    asm.bit_and(r9, r9, r5)  # c1b
    br_ge(r8, r11, "fail")
    br_ge(r9, r11, "fail")
    asm.load_mem(r8, r8)
    asm.load_mem(r9, r9)
    br_ne(r8, r9, "fail")

    # --- Step Verified! Apply flat UF union(na, nb) across mem[0..N-1] ---
    asm.label("step_ok_union")
    ld_m(r3, M_NA)
    ld_m(r4, M_NB)
    asm.load_mem(r5, r3)     # ra
    asm.load_mem(r6, r4)     # rb
    asm.lt(r14, r5, r6)
    asm.cmov(r7, r14, r5, r6)  # lo = min(ra, rb)
    asm.cmov(r8, r14, r6, r5)  # hi = max(ra, rb)
    ld_m(r9, M_N)
    asm.movi(r10, 0)
    asm.label("uf_upd")
    br_ge(r10, r9, "uf_upd_done")
    asm.load_mem(r11, r10)
    asm.eq(r14, r11, r8)
    asm.cmov(r11, r14, r7, r11)
    asm.store_mem(r10, r11)
    add_u(r10, r10, r1)
    asm.br_if(r1, "uf_upd")
    asm.label("uf_upd_done")

    ld_m(r3, M_STEP)
    add_u(r3, r3, r1)
    st_m(M_STEP, r3)
    asm.br_if(r1, "step_loop")

    # Final query entitlement check: mem[ql] == mem[qr]
    asm.label("steps_done")
    ld_m(r3, M_QL)
    ld_m(r4, M_QR)
    asm.load_mem(r5, r3)
    asm.load_mem(r6, r4)
    br_ne(r5, r6, "fail")

    asm.movi(r0, 1)
    asm.halt()

    asm.label("fail")
    asm.movi(r0, 0)
    asm.halt()
    return asm.assemble()


# ---------------------------------------------------------------------------
# Pure Mathematical Module-A `Spec_EProof` DEFs (ZERO SilVM-0 Inside Spec!)
# Shared Identically Between Positive EProof Slabs & `ANTI-VAC-EPROOF-1..4`!
# ---------------------------------------------------------------------------

def _m_and(a: B.Expr, b: B.Expr) -> B.Expr:
    return B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.false_v(), b, a)


def _m_or(a: B.Expr, b: B.Expr) -> B.Expr:
    return B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), b, B.true_v(), a)


def _m_not(a: B.Expr) -> B.Expr:
    return B.bool_rec(B.lam("_", B.bool_t(), lambda _: B.bool_t()), B.true_v(), B.false_v(), a)


def _m_if(ty: B.Expr, on_f: B.Expr, on_t: B.Expr, cond: B.Expr) -> B.Expr:
    return B.bool_rec(B.lam("_", B.bool_t(), lambda _: ty), on_f, on_t, cond)


def _m_if_lazy(ty: B.Expr, fn_f: object, fn_t: object, cond: B.Expr) -> B.Expr:
    """Thunked call-by-value branch: evaluates ONLY the taken branch in `siv3_check`!"""
    return B.app(
        B.bool_rec(
            B.lam("_", B.bool_t(), lambda _: B.arrow(B.unit(), ty)),
            B.lam("_u", B.unit(), lambda _: fn_f()),  # type: ignore[operator]
            B.lam("_u", B.unit(), lambda _: fn_t()),  # type: ignore[operator]
            cond,
        ),
        B.tt(),
    )


def _m_and_lazy(a: B.Expr, fn_b: object) -> B.Expr:
    return _m_if_lazy(B.bool_t(), B.false_v, fn_b, a)


def _m_let(ty: B.Expr, val: B.Expr, body_fn: object) -> B.Expr:
    """Real CBV SLIR let-binding: evaluates `val` ONCE into `venv` (zero DAG re-evaluation!)."""
    return B.app(B.lam("_v", ty, body_fn), val)  # type: ignore[arg-type]


def _m_le(a: B.Expr, b: B.Expr) -> B.Expr:
    return _m_not(B.w64_lt(b, a))


def _m_add(a: B.Expr, b: B.Expr) -> B.Expr:
    return B.w64_add_lo(a, b, B.w64_lit(0))


def _m_sub(a: B.Expr, b: B.Expr) -> B.Expr:
    return B.w64_sub_lo(a, b, B.w64_lit(0))


def _m_gmask(g: B.Expr) -> B.Expr:
    return B.w64_cmov(g, B.w64_shl(B.w64_lit(1), _m_sub(g, B.w64_lit(1))), B.w64_lit(0))


def _m_def_ok(defm: B.Expr, mask: B.Expr) -> B.Expr:
    return B.w64_eq(B.w64_and(defm, mask), mask)


class EProofSpecHandles(NamedTuple):
    spec_bool: B.ImportHandle
    spec_eproof: B.ImportHandle
    false_ne_true: B.ImportHandle


def install_spec_eproof_defs(sb: B.SlabBuilder) -> EProofSpecHandles:
    """Install 100% pure mathematical Module-A `Spec_EProof : WordSlice -> Sort(F, 0)`.

    Contains ZERO `SilVM-0` / `VMState` primitives: directly formalizes E-graph header bounds,
    node-table binding, strict sort equality, `DefMask` guards, concrete Rule-Table lookup,
    left-to-right ordered Assoc chains (SM-10), exact per-element AC multiset multiplicities
    (SM-09), strictly positional HyperEdge & direct congruence (SM-12), and flat UF closure.
    Uses thunked `_m_if_lazy` / `_m_and_lazy` so CBV Ring-2 evaluates ONLY taken branches!
    """
    compose_n = sb.add_import_def(
        B.pi("A", B.sort_f(0), lambda a: B.arrow(B.arrow(a, a), B.arrow(B.w64(), B.arrow(a, a)))),
        B.lam(
            "A",
            B.sort_f(0),
            lambda a: B.lam(
                "f",
                B.arrow(a, a),
                lambda f: B.lam(
                    "n",
                    B.w64(),
                    lambda n: B.w64_bin_rec(
                        B.lam("_g", B.w64(), lambda _: B.arrow(a, a)),
                        B.lam("x", a, lambda x: x),
                        B.lam(
                            "g",
                            B.w64(),
                            lambda g: B.lam(
                                "_nz",
                                B.idf(B.bool_t(), B.w64_eq(g, B.w64_lit(0)), B.false_v()),
                                lambda _: B.lam(
                                    "ih",
                                    B.arrow(a, a),
                                    lambda ih: _m_if(
                                        B.arrow(a, a),
                                        B.lam("x", a, lambda x: B.app(ih, B.app(ih, x))),
                                        B.lam("x", a, lambda x: B.app(f, B.app(ih, B.app(ih, x)))),
                                        B.w64_bit(g, B.w64_lit(0)),
                                    ),
                                ),
                            ),
                        ),
                        n,
                    ),
                ),
            ),
        ),
    )

    iter_n = sb.add_import_def(
        B.pi("A", B.sort_f(0), lambda a: B.arrow(B.arrow(B.w64(), B.arrow(a, a)), B.arrow(B.w64(), B.arrow(a, a)))),
        B.lam(
            "A",
            B.sort_f(0),
            lambda a: B.lam(
                "step",
                B.arrow(B.w64(), B.arrow(a, a)),
                lambda step: B.lam(
                    "n",
                    B.w64(),
                    lambda n: B.lam(
                        "acc0",
                        a,
                        lambda acc0: (
                            lambda st_ty: B.snd(
                                B.app(
                                    B.const(compose_n),
                                    st_ty,
                                    B.lam(
                                        "p",
                                        st_ty,
                                        lambda p: B.pair(
                                            st_ty,
                                            _m_add(B.fst(p), B.w64_lit(1)),
                                            B.app(step, B.fst(p), B.snd(p)),
                                        ),
                                    ),
                                    n,
                                    B.pair(st_ty, B.w64_lit(0), acc0),
                                )
                            )
                        )(B.prod(B.w64(), a)),
                    ),
                ),
            ),
        ),
    )

    def h_get(inp: B.Expr, idx: int) -> B.Expr:
        return B.slice_get(inp, B.w64_lit(idx))

    def c_base_of(inp: B.Expr) -> B.Expr:
        return _m_add(_m_add(B.w64_lit(10), h_get(inp, 2)), B.w64_shl(h_get(inp, 3), B.w64_lit(2)))

    def s_base_of(inp: B.Expr) -> B.Expr:
        return _m_add(c_base_of(inp), h_get(inp, 4))

    def rep_of(rep: B.Expr, n: B.Expr, x: B.Expr) -> B.Expr:
        return _m_if_lazy(B.w64(), lambda: x, lambda: B.slice_get(rep, x), B.w64_lt(x, n))

    header_ok = sb.add_import_def(
        B.arrow(B.word_slice(), B.bool_t()),
        B.lam(
            "inp",
            B.word_slice(),
            lambda inp: (
                lambda n, r, c, s, ql, qr: _m_and(
                    B.w64_eq(h_get(inp, 0), B.w64_lit(TAPE_MAGIC)),
                    _m_and(
                        B.w64_eq(h_get(inp, 1), B.w64_lit(TAPE_PROVED)),
                        _m_and(
                            _m_and(_m_le(B.w64_lit(1), n), _m_le(n, B.w64_lit(EG_MAX_NODES))),
                            _m_and(
                                _m_and(_m_le(r, B.w64_lit(EG_MAX_RULES)), _m_le(c, B.w64_lit(EG_MAX_CSR))),
                                _m_and(
                                    _m_and(_m_le(B.w64_lit(1), s), _m_le(s, B.w64_lit(EG_MAX_STEPS))),
                                    _m_and(
                                        _m_and(B.w64_lt(ql, n), B.w64_lt(qr, n)),
                                        B.w64_eq(
                                            B.slice_len(inp),
                                            _m_add(s_base_of(inp), B.w64_shl(s, B.w64_lit(2))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                )
            )(h_get(inp, 2), h_get(inp, 3), h_get(inp, 4), h_get(inp, 5), h_get(inp, 6), h_get(inp, 7)),
        ),
    )

    find_rule = sb.add_import_def(
        B.pis(
            [("inp", B.word_slice()), ("wrid", B.w64()), ("wrk", B.w64()), ("ws", B.w64()), ("na", B.w64()), ("nb", B.w64())],
            lambda *_: B.bool_t(),
        ),
        B.lams(
            [("inp", B.word_slice()), ("wrid", B.w64()), ("wrk", B.w64()), ("ws", B.w64()), ("na", B.w64()), ("nb", B.w64())],
            lambda inp, wrid, wrk, ws, na, nb: (
                lambda r_base, defm: B.app(
                    B.const(iter_n),
                    B.bool_t(),
                    B.lam(
                        "r",
                        B.w64(),
                        lambda r: B.lam(
                            "acc",
                            B.bool_t(),
                            lambda acc: _m_if_lazy(
                                B.bool_t(),
                                lambda: (
                                    lambda addr: (
                                        lambda w0, w1, w2, w3: _m_and(
                                            B.w64_eq(B.w64_and(w0, B.w64_lit(MASK32)), wrid),
                                            _m_and(
                                                B.w64_eq(B.w64_shr(w0, B.w64_lit(32)), wrk),
                                                _m_and(
                                                    B.w64_eq(B.w64_and(B.w64_shr(w1, B.w64_lit(12)), B.w64_lit(0xF)), ws),
                                                    _m_and(
                                                        B.w64_eq(B.w64_and(B.w64_shr(w1, B.w64_lit(44)), B.w64_lit(0xF)), ws),
                                                        _m_and(
                                                            _m_def_ok(defm, B.w64_and(w2, B.w64_lit(MASK32))),
                                                            _m_or(
                                                                _m_and(
                                                                    B.w64_eq(B.w64_and(w3, B.w64_lit(MASK32)), na),
                                                                    B.w64_eq(B.w64_shr(w3, B.w64_lit(32)), nb),
                                                                ),
                                                                _m_and(
                                                                    B.w64_eq(B.w64_and(w3, B.w64_lit(MASK32)), nb),
                                                                    B.w64_eq(B.w64_shr(w3, B.w64_lit(32)), na),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        )
                                    )(
                                        B.slice_get(inp, addr),
                                        B.slice_get(inp, _m_add(addr, B.w64_lit(1))),
                                        B.slice_get(inp, _m_add(addr, B.w64_lit(2))),
                                        B.slice_get(inp, _m_add(addr, B.w64_lit(3))),
                                    )
                                )(_m_add(r_base, B.w64_shl(r, B.w64_lit(2)))),
                                B.true_v,
                                acc,
                            ),
                        ),
                    ),
                    h_get(inp, 3),
                    B.false_v(),
                )
            )(_m_add(B.w64_lit(10), h_get(inp, 2)), h_get(inp, 8)),
        ),
    )

    assoc_res_ty = B.prod(B.bool_t(), B.prod(B.w64(), B.word_slice()))

    def _is_direct_same(inp: B.Expr, ch: B.Expr, n: B.Expr, want_kind: int, sym: B.Expr) -> B.Expr:
        return _m_and_lazy(
            B.w64_lt(ch, n),
            lambda: (
                lambda ch_hi: _m_and(
                    B.w64_eq(B.w64_and(B.w64_shr(ch_hi, B.w64_lit(27)), B.w64_lit(1)), B.w64_lit(0)),
                    _m_and(
                        B.w64_eq(B.w64_and(B.w64_shr(ch_hi, B.w64_lit(24)), B.w64_lit(7)), B.w64_lit(want_kind)),
                        B.w64_eq(B.w64_and(B.w64_shr(ch_hi, B.w64_lit(16)), B.w64_lit(0xFF)), sym),
                    ),
                )
            )(B.w64_shr(B.slice_get(inp, _m_add(B.w64_lit(10), ch)), B.w64_lit(32))),
        )

    assoc_chain = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("rep", B.word_slice()), ("u", B.w64()), ("sym", B.w64())], lambda *_: assoc_res_ty),
        B.lams(
            [("inp", B.word_slice()), ("rep", B.word_slice()), ("u", B.w64()), ("sym", B.w64())],
            lambda inp, rep, u, sym: (
                lambda n, c_len, c_base, orig: (
                    lambda is_csr, kind, c0, c1: _m_if_lazy(
                        assoc_res_ty,
                        # Direct KIND_BIN_ASSOC (depth <= 2 left-to-right!)
                        lambda: _m_if_lazy(
                            assoc_res_ty,
                            lambda: B.pair(assoc_res_ty, B.false_v(), B.pair(B.prod(B.w64(), B.word_slice()), B.w64_lit(0), B.slice_zero(B.w64_lit(1)))),
                            lambda: (
                                lambda exp0, exp1, o0, o1: (
                                    lambda l00, l01, l10, l11: (
                                        lambda ok_in: (
                                            lambda len0: (
                                                lambda tot_len, s0: (
                                                    lambda s1: (
                                                        lambda s2: (
                                                            lambda s3: B.pair(assoc_res_ty, ok_in, B.pair(B.prod(B.w64(), B.word_slice()), tot_len, s3))
                                                        )(_m_if_lazy(B.word_slice(), lambda: s2, lambda: B.slice_set(s2, _m_add(len0, B.w64_lit(1)), rep_of(rep, n, l11)), exp1))
                                                    )(B.slice_set(s1, len0, rep_of(rep, n, _m_if(B.w64(), c1, l10, exp1))))
                                                )(_m_if_lazy(B.word_slice(), lambda: s0, lambda: B.slice_set(s0, B.w64_lit(1), rep_of(rep, n, l01)), exp0))
                                            )(
                                                _m_add(len0, _m_if(B.w64(), B.w64_lit(1), B.w64_lit(2), exp1)),
                                                B.slice_set(B.slice_zero(B.w64_lit(4)), B.w64_lit(0), rep_of(rep, n, _m_if(B.w64(), c0, l00, exp0))),
                                            )
                                        )(_m_if(B.w64(), B.w64_lit(1), B.w64_lit(2), exp0))
                                    )(
                                        _m_and(
                                            _m_and(B.w64_lt(c0, n), B.w64_lt(c1, n)),
                                            _m_and(
                                                _m_if_lazy(B.bool_t(), B.true_v, lambda: _m_and(B.w64_lt(l00, n), B.w64_lt(l01, n)), exp0),
                                                _m_if_lazy(B.bool_t(), B.true_v, lambda: _m_and(B.w64_lt(l10, n), B.w64_lt(l11, n)), exp1),
                                            ),
                                        )
                                    )
                                )(
                                    B.w64_and(o0, B.w64_lit(0xFFFF)),
                                    B.w64_and(B.w64_shr(o0, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                                    B.w64_and(o1, B.w64_lit(0xFFFF)),
                                    B.w64_and(B.w64_shr(o1, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                                )
                            )(
                                _is_direct_same(inp, c0, n, KIND_BIN_ASSOC, sym),
                                _is_direct_same(inp, c1, n, KIND_BIN_ASSOC, sym),
                                B.slice_get(inp, _m_add(B.w64_lit(10), c0)),
                                B.slice_get(inp, _m_add(B.w64_lit(10), c1)),
                            ),
                            B.w64_eq(kind, B.w64_lit(KIND_BIN_ASSOC)),
                        ),
                        # CSR_ASSOC_CHAIN
                        lambda: _m_if_lazy(
                            assoc_res_ty,
                            lambda: B.pair(assoc_res_ty, B.false_v(), B.pair(B.prod(B.w64(), B.word_slice()), B.w64_lit(0), B.slice_zero(B.w64_lit(1)))),
                            lambda: (
                                lambda st_ty: (
                                    lambda res: B.pair(assoc_res_ty, B.fst(res), B.pair(B.prod(B.w64(), B.word_slice()), c1, B.snd(res)))
                                )(
                                    B.app(
                                        B.const(iter_n),
                                        st_ty,
                                        B.lam(
                                            "k",
                                            B.w64(),
                                            lambda k: B.lam(
                                                "st",
                                                st_ty,
                                                lambda st: (
                                                    lambda cid: B.pair(
                                                        st_ty,
                                                        _m_and(B.fst(st), B.w64_lt(cid, n)),
                                                        B.slice_set(B.snd(st), k, rep_of(rep, n, cid)),
                                                    )
                                                )(B.slice_get(inp, _m_add(c_base, _m_add(c0, k)))),
                                            ),
                                        ),
                                        c1,
                                        B.pair(st_ty, B.true_v(), B.slice_zero(c1)),
                                    )
                                )
                            )(B.prod(B.bool_t(), B.word_slice())),
                            _m_and(
                                B.w64_eq(kind, B.w64_lit(CSR_ASSOC_CHAIN)),
                                _m_and(_m_le(B.w64_lit(1), c1), _m_and(_m_le(c1, B.w64_lit(32)), _m_le(_m_add(c0, c1), c_len))),
                            ),
                        ),
                        B.w64_eq(is_csr, B.w64_lit(1)),
                    )
                )(
                    B.w64_and(B.w64_shr(orig, B.w64_lit(59)), B.w64_lit(1)),
                    B.w64_and(B.w64_shr(orig, B.w64_lit(56)), B.w64_lit(7)),
                    B.w64_and(orig, B.w64_lit(0xFFFF)),
                    B.w64_and(B.w64_shr(orig, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                )
            )(h_get(inp, 2), h_get(inp, 4), c_base_of(inp), B.slice_get(inp, _m_add(B.w64_lit(10), u))),
        ),
    )

    assoc_eq = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("rep", B.word_slice()), ("na", B.w64()), ("nb", B.w64()), ("sym", B.w64())], lambda *_: B.bool_t()),
        B.lams(
            [("inp", B.word_slice()), ("rep", B.word_slice()), ("na", B.w64()), ("nb", B.w64()), ("sym", B.w64())],
            lambda inp, rep, na, nb, sym: (
                lambda ra, rb: (
                    lambda la, lb, sa, sb_w: _m_and_lazy(
                        _m_and(_m_and(B.fst(ra), B.fst(rb)), _m_and(B.w64_lt(B.w64_lit(0), la), B.w64_eq(la, lb))),
                        lambda: B.app(
                            B.const(iter_n),
                            B.bool_t(),
                            B.lam("k", B.w64(), lambda k: B.lam("acc", B.bool_t(), lambda acc: _m_and_lazy(acc, lambda: B.w64_eq(B.slice_get(sa, k), B.slice_get(sb_w, k))))),
                            la,
                            B.true_v(),
                        ),
                    )
                )(B.fst(B.snd(ra)), B.fst(B.snd(rb)), B.snd(B.snd(ra)), B.snd(B.snd(rb)))
            )(B.app(B.const(assoc_chain), inp, rep, na, sym), B.app(B.const(assoc_chain), inp, rep, nb, sym)),
        ),
    )

    ac_m_ty = B.prod(B.bool_t(), B.w64())
    ac_mult = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("rep", B.word_slice()), ("u", B.w64()), ("sym", B.w64()), ("c", B.w64())], lambda *_: ac_m_ty),
        B.lams(
            [("inp", B.word_slice()), ("rep", B.word_slice()), ("u", B.w64()), ("sym", B.w64()), ("c", B.w64())],
            lambda inp, rep, u, sym, c: (
                lambda n, c_len, c_base, orig: (
                    lambda is_csr, kind, c0, c1: _m_if_lazy(
                        ac_m_ty,
                        # Direct KIND_BIN_AC
                        lambda: _m_if_lazy(
                            ac_m_ty,
                            lambda: B.pair(ac_m_ty, B.false_v(), B.w64_lit(0)),
                            lambda: (
                                lambda exp0, exp1, o0, o1: (
                                    lambda l00, l01, l10, l11: (
                                        lambda ok_in, m0, m1: B.pair(ac_m_ty, ok_in, _m_add(m0, m1))
                                    )(
                                        _m_and(
                                            _m_and(B.w64_lt(c0, n), B.w64_lt(c1, n)),
                                            _m_and(
                                                _m_if_lazy(B.bool_t(), B.true_v, lambda: _m_and(B.w64_lt(l00, n), B.w64_lt(l01, n)), exp0),
                                                _m_if_lazy(B.bool_t(), B.true_v, lambda: _m_and(B.w64_lt(l10, n), B.w64_lt(l11, n)), exp1),
                                            ),
                                        ),
                                        _m_if_lazy(
                                            B.w64(),
                                            lambda: _m_if(B.w64(), B.w64_lit(0), B.w64_lit(1), B.w64_eq(rep_of(rep, n, c0), c)),
                                            lambda: _m_add(
                                                _m_if(B.w64(), B.w64_lit(0), B.w64_lit(1), B.w64_eq(rep_of(rep, n, l00), c)),
                                                _m_if(B.w64(), B.w64_lit(0), B.w64_lit(1), B.w64_eq(rep_of(rep, n, l01), c)),
                                            ),
                                            exp0,
                                        ),
                                        _m_if_lazy(
                                            B.w64(),
                                            lambda: _m_if(B.w64(), B.w64_lit(0), B.w64_lit(1), B.w64_eq(rep_of(rep, n, c1), c)),
                                            lambda: _m_add(
                                                _m_if(B.w64(), B.w64_lit(0), B.w64_lit(1), B.w64_eq(rep_of(rep, n, l10), c)),
                                                _m_if(B.w64(), B.w64_lit(0), B.w64_lit(1), B.w64_eq(rep_of(rep, n, l11), c)),
                                            ),
                                            exp1,
                                        ),
                                    )
                                )(
                                    B.w64_and(o0, B.w64_lit(0xFFFF)),
                                    B.w64_and(B.w64_shr(o0, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                                    B.w64_and(o1, B.w64_lit(0xFFFF)),
                                    B.w64_and(B.w64_shr(o1, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                                )
                            )(
                                _is_direct_same(inp, c0, n, KIND_BIN_AC, sym),
                                _is_direct_same(inp, c1, n, KIND_BIN_AC, sym),
                                B.slice_get(inp, _m_add(B.w64_lit(10), c0)),
                                B.slice_get(inp, _m_add(B.w64_lit(10), c1)),
                            ),
                            B.w64_eq(kind, B.w64_lit(KIND_BIN_AC)),
                        ),
                        # CSR_AC_BAG
                        lambda: _m_if_lazy(
                            ac_m_ty,
                            lambda: B.pair(ac_m_ty, B.false_v(), B.w64_lit(0)),
                            lambda: B.app(
                                B.const(iter_n),
                                ac_m_ty,
                                B.lam(
                                    "k",
                                    B.w64(),
                                    lambda k: B.lam(
                                        "st",
                                        ac_m_ty,
                                        lambda st: (
                                            lambda ent: (
                                                lambda cid, mul: B.pair(
                                                    ac_m_ty,
                                                    _m_and(B.fst(st), B.w64_lt(cid, n)),
                                                    _m_if_lazy(
                                                        B.w64(),
                                                        lambda: B.snd(st),
                                                        lambda: _m_add(B.snd(st), B.w64_cmov(mul, mul, B.w64_lit(1))),
                                                        B.w64_eq(rep_of(rep, n, cid), c),
                                                    ),
                                                )
                                            )(B.w64_and(ent, B.w64_lit(0xFFFF)), B.w64_and(B.w64_shr(ent, B.w64_lit(16)), B.w64_lit(0xFFFF)))
                                        )(B.slice_get(inp, _m_add(c_base, _m_add(c0, k)))),
                                    ),
                                ),
                                c1,
                                B.pair(ac_m_ty, B.true_v(), B.w64_lit(0)),
                            ),
                            _m_and(
                                B.w64_eq(kind, B.w64_lit(CSR_AC_BAG)),
                                _m_and(_m_le(B.w64_lit(1), c1), _m_and(_m_le(c1, B.w64_lit(32)), _m_le(_m_add(c0, c1), c_len))),
                            ),
                        ),
                        B.w64_eq(is_csr, B.w64_lit(1)),
                    )
                )(
                    B.w64_and(B.w64_shr(orig, B.w64_lit(59)), B.w64_lit(1)),
                    B.w64_and(B.w64_shr(orig, B.w64_lit(56)), B.w64_lit(7)),
                    B.w64_and(orig, B.w64_lit(0xFFFF)),
                    B.w64_and(B.w64_shr(orig, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                )
            )(h_get(inp, 2), h_get(inp, 4), c_base_of(inp), B.slice_get(inp, _m_add(B.w64_lit(10), u))),
        ),
    )

    ac_eq = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("rep", B.word_slice()), ("na", B.w64()), ("nb", B.w64()), ("sym", B.w64())], lambda *_: B.bool_t()),
        B.lams(
            [("inp", B.word_slice()), ("rep", B.word_slice()), ("na", B.w64()), ("nb", B.w64()), ("sym", B.w64())],
            lambda inp, rep, na, nb, sym: B.app(
                B.const(iter_n),
                B.bool_t(),
                B.lam(
                    "c",
                    B.w64(),
                    lambda c: B.lam(
                        "acc",
                        B.bool_t(),
                        lambda acc: _m_and_lazy(
                            acc,
                            lambda: (
                                lambda ma, mb: _m_and(_m_and(B.fst(ma), B.fst(mb)), B.w64_eq(B.snd(ma), B.snd(mb)))
                            )(B.app(B.const(ac_mult), inp, rep, na, sym, c), B.app(B.const(ac_mult), inp, rep, nb, sym, c)),
                        ),
                    ),
                ),
                h_get(inp, 2),
                B.true_v(),
            ),
        ),
    )

    cong_eq = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("rep", B.word_slice()), ("na", B.w64()), ("nb", B.w64()), ("rid", B.w64()), ("ws", B.w64())], lambda *_: B.bool_t()),
        B.lams(
            [("inp", B.word_slice()), ("rep", B.word_slice()), ("na", B.w64()), ("nb", B.w64()), ("rid", B.w64()), ("ws", B.w64())],
            lambda inp, rep, na, nb, rid, ws: (
                lambda n, c_len, c_base, oa, ob: (
                    lambda ha, hb: (
                        lambda is_csr, kind, same_head: _m_and_lazy(
                            same_head,
                            lambda: _m_if_lazy(
                                B.bool_t(),
                                # Direct ordered congruence
                                lambda: _m_and(
                                    B.w64_eq(rid, B.w64_lit(0)),
                                    _m_and(
                                        _m_le(B.w64_lit(2), kind),
                                        _m_and(
                                            B.w64_eq(B.w64_and(ha, B.w64_lit(0xFF)), B.w64_and(hb, B.w64_lit(0xFF))),
                                            (
                                                lambda c0a, c1a, c0b, c1b: _m_and(
                                                    _m_and(_m_and(B.w64_lt(c0a, n), B.w64_lt(c0b, n)), _m_and(B.w64_lt(c1a, n), B.w64_lt(c1b, n))),
                                                    _m_and(
                                                        B.w64_eq(rep_of(rep, n, c0a), rep_of(rep, n, c0b)),
                                                        B.w64_eq(rep_of(rep, n, c1a), rep_of(rep, n, c1b)),
                                                    ),
                                                )
                                            )(
                                                B.w64_and(oa, B.w64_lit(0xFFFF)),
                                                B.w64_and(B.w64_shr(oa, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                                                B.w64_and(ob, B.w64_lit(0xFFFF)),
                                                B.w64_and(B.w64_shr(ob, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                                            ),
                                        ),
                                    ),
                                ),
                                # CSR_HYPEREDGE strictly positional wires
                                lambda: (
                                    lambda off_a, len_a, off_b, len_b: _m_and_lazy(
                                        _m_and(
                                            B.w64_eq(kind, B.w64_lit(CSR_HYPEREDGE)),
                                            _m_and(
                                                _m_and(B.w64_eq(len_a, len_b), _m_le(B.w64_lit(2), len_a)),
                                                _m_and(_m_le(_m_add(off_a, len_a), c_len), _m_le(_m_add(off_b, len_b), c_len)),
                                            ),
                                        ),
                                        lambda: (
                                            lambda in_a, out_a, in_b, out_b: (
                                                lambda tot_w: _m_and_lazy(
                                                    _m_and(B.w64_eq(in_a, in_b), _m_and(B.w64_eq(out_a, out_b), B.w64_eq(_m_add(tot_w, B.w64_lit(2)), len_a))),
                                                    lambda: _m_and_lazy(
                                                        B.app(
                                                            B.const(iter_n),
                                                            B.bool_t(),
                                                            B.lam(
                                                                "w",
                                                                B.w64(),
                                                                lambda w: B.lam(
                                                                    "acc",
                                                                    B.bool_t(),
                                                                    lambda acc: _m_and_lazy(
                                                                        acc,
                                                                        lambda: (
                                                                            lambda wa, wb: _m_and(
                                                                                _m_and(B.w64_lt(wa, n), B.w64_lt(wb, n)),
                                                                                B.w64_eq(rep_of(rep, n, wa), rep_of(rep, n, wb)),
                                                                            )
                                                                        )(
                                                                            B.slice_get(inp, _m_add(c_base, _m_add(off_a, _m_add(B.w64_lit(2), w)))),
                                                                            B.slice_get(inp, _m_add(c_base, _m_add(off_b, _m_add(B.w64_lit(2), w)))),
                                                                        ),
                                                                    ),
                                                                ),
                                                            ),
                                                            tot_w,
                                                            B.true_v(),
                                                        ),
                                                        lambda: _m_if_lazy(
                                                            B.bool_t(),
                                                            lambda: B.app(B.const(find_rule), inp, rid, B.w64_lit(RULE_HYPEREDGE), ws, na, nb),
                                                            B.true_v,
                                                            B.w64_eq(rid, B.w64_lit(0)),
                                                        ),
                                                    ),
                                                )
                                            )(_m_add(in_a, out_a))
                                        )(
                                            B.slice_get(inp, _m_add(c_base, off_a)),
                                            B.slice_get(inp, _m_add(c_base, _m_add(off_a, B.w64_lit(1)))),
                                            B.slice_get(inp, _m_add(c_base, off_b)),
                                            B.slice_get(inp, _m_add(c_base, _m_add(off_b, B.w64_lit(1)))),
                                        ),
                                    )
                                )(
                                    B.w64_and(oa, B.w64_lit(0xFFFF)),
                                    B.w64_and(B.w64_shr(oa, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                                    B.w64_and(ob, B.w64_lit(0xFFFF)),
                                    B.w64_and(B.w64_shr(ob, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                                ),
                                B.w64_eq(is_csr, B.w64_lit(1)),
                            ),
                        )
                    )(
                        B.w64_and(B.w64_shr(ha, B.w64_lit(27)), B.w64_lit(1)),
                        B.w64_and(B.w64_shr(ha, B.w64_lit(24)), B.w64_lit(7)),
                        B.w64_eq(B.w64_and(ha, B.w64_lit(0x0FFF0F00)), B.w64_and(hb, B.w64_lit(0x0FFF0F00))),
                    )
                )(
                    B.w64_shr(oa, B.w64_lit(32)),
                    B.w64_shr(ob, B.w64_lit(32)),
                )
            )(
                h_get(inp, 2),
                h_get(inp, 4),
                c_base_of(inp),
                B.slice_get(inp, _m_add(B.w64_lit(10), na)),
                B.slice_get(inp, _m_add(B.w64_lit(10), nb)),
            ),
        ),
    )

    step_ok = sb.add_import_def(
        B.pis([("inp", B.word_slice()), ("rep", B.word_slice()), ("s", B.w64())], lambda *_: B.bool_t()),
        B.lams(
            [("inp", B.word_slice()), ("rep", B.word_slice()), ("s", B.w64())],
            lambda inp, rep, s: (
                lambda n, defm, pflags, addr: (
                    lambda meta, nodes, fo, to: (
                        lambda na, nb, fhi, thi, sk, rid, ssort, req_dm: (
                            lambda fsort, tsort, fguard, tguard, sym, same_sg: _m_and_lazy(
                                _m_and(
                                    _m_and(B.w64_lt(na, n), B.w64_lt(nb, n)),
                                    _m_and(
                                        _m_and(
                                            B.w64_eq(fo, B.slice_get(inp, _m_add(B.w64_lit(10), na))),
                                            B.w64_eq(to, B.slice_get(inp, _m_add(B.w64_lit(10), nb))),
                                        ),
                                        _m_and(
                                            _m_and(B.w64_eq(fsort, tsort), B.w64_eq(fsort, ssort)),
                                            _m_and(_m_def_ok(defm, req_dm), _m_and(_m_def_ok(defm, _m_gmask(fguard)), _m_def_ok(defm, _m_gmask(tguard)))),
                                        ),
                                    ),
                                ),
                                lambda: _m_if_lazy(
                                    B.bool_t(),
                                    lambda: _m_if_lazy(
                                        B.bool_t(),
                                        lambda: _m_if_lazy(
                                            B.bool_t(),
                                            lambda: _m_if_lazy(
                                                B.bool_t(),
                                                lambda: _m_if_lazy(
                                                    B.bool_t(),
                                                    lambda: _m_if_lazy(
                                                        B.bool_t(),
                                                        B.false_v,
                                                        lambda: B.app(B.const(cong_eq), inp, rep, na, nb, rid, ssort),
                                                        B.w64_eq(sk, B.w64_lit(STEP_CONG_ORDERED)),
                                                    ),
                                                    lambda: _m_and_lazy(
                                                        _m_and(B.w64_eq(B.w64_and(pflags, B.w64_lit(1)), B.w64_lit(1)), same_sg),
                                                        lambda: B.app(B.const(ac_eq), inp, rep, na, nb, sym),
                                                    ),
                                                    B.w64_eq(sk, B.w64_lit(STEP_AC_MULTISET)),
                                                ),
                                                lambda: _m_and_lazy(
                                                    _m_and(B.w64_eq(B.w64_and(pflags, B.w64_lit(2)), B.w64_lit(2)), same_sg),
                                                    lambda: B.app(B.const(assoc_eq), inp, rep, na, nb, sym),
                                                ),
                                                B.w64_eq(sk, B.w64_lit(STEP_ASSOC_REASSOC)),
                                            ),
                                            lambda: B.app(B.const(find_rule), inp, rid, B.w64_lit(RULE_PARTIAL_GUARD), ssort, na, nb),
                                            B.w64_eq(sk, B.w64_lit(STEP_PARTIAL_GUARD)),
                                        ),
                                        lambda: B.app(B.const(find_rule), inp, rid, B.w64_lit(RULE_DIRECT_EQ), ssort, na, nb),
                                        B.w64_eq(sk, B.w64_lit(STEP_RULE_INST)),
                                    ),
                                    lambda: B.w64_eq(na, nb),
                                    B.w64_eq(sk, B.w64_lit(STEP_REFL)),
                                ),
                            )
                        )(
                            B.w64_and(B.w64_shr(fhi, B.w64_lit(12)), B.w64_lit(0xF)),
                            B.w64_and(B.w64_shr(thi, B.w64_lit(12)), B.w64_lit(0xF)),
                            B.w64_and(B.w64_shr(fhi, B.w64_lit(8)), B.w64_lit(0xF)),
                            B.w64_and(B.w64_shr(thi, B.w64_lit(8)), B.w64_lit(0xF)),
                            B.w64_and(B.w64_shr(fhi, B.w64_lit(16)), B.w64_lit(0xFF)),
                            B.w64_eq(B.w64_and(fhi, B.w64_lit(0x00FF0F00)), B.w64_and(thi, B.w64_lit(0x00FF0F00))),
                        )
                    )(
                        B.w64_and(nodes, B.w64_lit(MASK32)),
                        B.w64_shr(nodes, B.w64_lit(32)),
                        B.w64_shr(fo, B.w64_lit(32)),
                        B.w64_shr(to, B.w64_lit(32)),
                        B.w64_and(meta, B.w64_lit(0xFFFF)),
                        B.w64_and(B.w64_shr(meta, B.w64_lit(16)), B.w64_lit(0xFFFF)),
                        B.w64_and(B.w64_shr(meta, B.w64_lit(32)), B.w64_lit(0xFF)),
                        B.w64_shr(meta, B.w64_lit(40)),
                    )
                )(
                    B.slice_get(inp, addr),
                    B.slice_get(inp, _m_add(addr, B.w64_lit(1))),
                    B.slice_get(inp, _m_add(addr, B.w64_lit(2))),
                    B.slice_get(inp, _m_add(addr, B.w64_lit(3))),
                )
            )(h_get(inp, 2), h_get(inp, 8), h_get(inp, 9), _m_add(s_base_of(inp), B.w64_shl(s, B.w64_lit(2)))),
        ),
    )

    uf_union = sb.add_import_def(
        B.pis([("rep", B.word_slice()), ("n", B.w64()), ("na", B.w64()), ("nb", B.w64())], lambda *_: B.word_slice()),
        B.lams(
            [("rep", B.word_slice()), ("n", B.w64()), ("na", B.w64()), ("nb", B.w64())],
            lambda rep, n, na, nb: _m_let(
                B.w64(), rep_of(rep, n, na),
                lambda ra: _m_let(
                    B.w64(), rep_of(rep, n, nb),
                    lambda rb: _m_if_lazy(
                        B.word_slice(),
                        lambda: _m_let(
                            B.w64(), _m_if(B.w64(), rb, ra, B.w64_lt(ra, rb)),
                            lambda lo: _m_let(
                                B.w64(), _m_if(B.w64(), ra, rb, B.w64_lt(ra, rb)),
                                lambda hi: B.app(
                                    B.const(iter_n),
                                    B.word_slice(),
                                    B.lam(
                                        "x",
                                        B.w64(),
                                        lambda x: B.lam(
                                            "cur",
                                            B.word_slice(),
                                            lambda cur: _m_if_lazy(
                                                B.word_slice(),
                                                lambda: cur,
                                                lambda: B.slice_set(cur, x, lo),
                                                B.w64_eq(B.slice_get(cur, x), hi),
                                            ),
                                        ),
                                    ),
                                    n,
                                    rep,
                                ),
                            ),
                        ),
                        lambda: rep,
                        B.w64_eq(ra, rb),
                    ),
                ),
            ),
        ),
    )

    fold_ty = B.prod(B.bool_t(), B.word_slice())
    spec_bool = sb.add_import_def(
        B.arrow(B.word_slice(), B.bool_t()),
        B.lam(
            "inp",
            B.word_slice(),
            lambda inp: _m_if_lazy(
                B.bool_t(),
                B.false_v,
                lambda: _m_let(
                    B.w64(), h_get(inp, 2),
                    lambda n: _m_let(
                        B.w64(), s_base_of(inp),
                        lambda sb_off: _m_let(
                            B.word_slice(),
                            B.app(
                                B.const(iter_n),
                                B.word_slice(),
                                B.lam("i", B.w64(), lambda i: B.lam("r", B.word_slice(), lambda r: B.slice_set(r, i, i))),
                                n,
                                B.slice_zero(n),
                            ),
                            lambda rep0: _m_let(
                                fold_ty,
                                B.app(
                                    B.const(iter_n),
                                    fold_ty,
                                    B.lam(
                                        "s",
                                        B.w64(),
                                        lambda s: B.lam(
                                            "st",
                                            fold_ty,
                                            lambda st: _m_if_lazy(
                                                fold_ty,
                                                lambda: st,
                                                lambda: _m_let(
                                                    B.w64(),
                                                    B.slice_get(inp, _m_add(_m_add(sb_off, B.w64_shl(s, B.w64_lit(2))), B.w64_lit(1))),
                                                    lambda nodes: _m_let(
                                                        B.bool_t(),
                                                        B.app(B.const(step_ok), inp, B.snd(st), s),
                                                        lambda sok: _m_if_lazy(
                                                            fold_ty,
                                                            lambda: B.pair(fold_ty, B.false_v(), B.snd(st)),
                                                            lambda: B.pair(
                                                                fold_ty,
                                                                B.true_v(),
                                                                B.app(
                                                                    B.const(uf_union),
                                                                    B.snd(st),
                                                                    n,
                                                                    B.w64_and(nodes, B.w64_lit(MASK32)),
                                                                    B.w64_shr(nodes, B.w64_lit(32)),
                                                                ),
                                                            ),
                                                            sok,
                                                        ),
                                                    ),
                                                ),
                                                B.fst(st),
                                            ),
                                        ),
                                    ),
                                    h_get(inp, 5),
                                    B.pair(fold_ty, B.true_v(), rep0),
                                ),
                                lambda fin: _m_and_lazy(
                                    B.fst(fin),
                                    lambda: B.w64_eq(B.slice_get(B.snd(fin), h_get(inp, 6)), B.slice_get(B.snd(fin), h_get(inp, 7))),
                                ),
                            ),
                        ),
                    ),
                ),
                B.app(B.const(header_ok), inp),
            ),
        ),
    )

    spec_eproof = sb.add_import_def(
        B.arrow(B.word_slice(), B.sort_f(0)),
        B.lam("inp", B.word_slice(), lambda inp: B.idf(B.bool_t(), B.app(B.const(spec_bool), inp), B.true_v())),
    )

    false_ne_true = sb.add_import_def(
        B.arrow(B.idf(B.bool_t(), B.false_v(), B.true_v()), B.empty()),
        B.lam(
            "h",
            B.idf(B.bool_t(), B.false_v(), B.true_v()),
            lambda h: B.j_f(
                B.bool_t(),
                B.false_v(),
                B.lam("b", B.bool_t(), lambda b: B.lam("_p", B.idf(B.bool_t(), B.false_v(), b), lambda _: _m_if(B.sort_f(0), B.unit(), B.empty(), b))),
                B.tt(),
                B.true_v(),
                h,
            ),
        ),
    )
    return EProofSpecHandles(spec_bool=spec_bool, spec_eproof=spec_eproof, false_ne_true=false_ne_true)

def compile_eproof_tape_to_slab(
    problem_bytes: bytes,
    tape_bytes: bytes,
    *,
    name: str = "eproof_silvm_cert",
    gas: int = 32768,
) -> B.BuiltSlab:
    """Compile (`EGraphProblem`, `EProofTape`) into a Ring-2 Module-A `.slab` (`axiom_mask = 0x0000`).

    Certifies:
      1. `<name>_silvm_ok`: full-semantic `SilVM-0` `EProof` checker halts with `status==1 && r0==1`
         (`1x` closed_vm evaluation on `target_instance` `WORD_SLICE_LIT`).
      2. `<name>`: direct pure mathematical Module-A proof of `Spec_EProof(target_instance)`
         (ZERO `SilVM-0` inside `Spec_EProof`, ZERO axioms, opposite-CCX `C99 == Rust`!).
    """
    prog = build_silvm_eproof_checker_prog()
    inst_words = pack_eproof_instance_slice(problem_bytes, tape_bytes)

    # Pre-verify in Python reference SilVM-0 so any bug fails loudly before Ring-2
    st_ref, vm_steps = S.silvm_exec(prog, inst_words, S.make_initial_state(mem_words=(0,) * EPROOF_VM_MEM_WORDS), gas)
    if st_ref.status != S.STATUS_HALT_OK or st_ref.regs[0] != 1:
        raise ValueError(f"SilVM-0 EProof checker rejected positive instance {name}: status={st_ref.status} r0={st_ref.regs[0]} steps={vm_steps}")

    sb = B.SlabBuilder()
    sp = install_spec_eproof_defs(sb)
    prog_def = sb.add_import_def(B.word_slice(), B.word_slice_lit(prog))
    inst_e = B.word_slice_lit(inst_words)
    st0 = B.mk_ground_vm_state(mem_words=(0,) * EPROOF_VM_MEM_WORDS)

    # Theorem 1: SilVM-0 full-semantic checker accepts (1x closed_vm via combined status|r0 witness!)
    sf = B.silvm_exec(B.const(prog_def), inst_e, st0, B.w64_lit(max(gas, vm_steps + 64)))
    comb = B.w64_or(B.w64_shl(B.vm_status(sf), B.w64_lit(32)), B.vm_reg(0, sf))
    want = B.w64_lit((1 << 32) | 1)
    sb.add_thm(B.idf(B.w64(), comb, want), B.refl_f(B.w64(), want), name=f"{name}_silvm_ok")

    # Theorem 2: Direct Module-A proof of pure mathematical Spec_EProof(target_instance)!
    sb.add_thm(B.app(B.const(sp.spec_eproof), inst_e), B.refl_f(B.bool_t(), B.true_v()), name=name)
    return sb.build()


def _prove_w64_ne_empty(a_expr: B.Expr, b_expr: B.Expr, a_val: int, h_eq: B.Expr) -> B.Expr:
    """Given `h_eq : IdF Word64 a_expr b_expr` where `a_expr => a_val != b_expr`, prove `Empty`."""
    p_fn = B.lam(
        "y",
        B.w64(),
        lambda y: B.bool_rec(
            B.lam("_b", B.bool_t(), lambda _: B.sort_f(0)),
            B.empty(),
            B.unit(),
            B.w64_eq(y, B.w64_lit(a_val)),
        ),
    )
    motive = B.lam(
        "y",
        B.w64(),
        lambda y: B.lam("_p", B.idf(B.w64(), a_expr, y), lambda _: B.app(p_fn, y)),
    )
    return B.j_f(B.w64(), a_expr, motive, B.tt(), b_expr, h_eq)


def _pack_forged_tape(
    ql: int,
    qr: int,
    defm: int,
    steps: Sequence[Tuple[int, int, int, int]],
) -> bytes:
    """Construct a syntactically forged 2048 B `EProofTape` claiming `TAPE_PROVED`."""
    hdr = ST_EPROOF_HDR.pack(
        TAPE_MAGIC, TAPE_PROVED, len(steps), ql, qr, defm,
        ql | (ql << 32), 1 | (len(steps) << 32),
    )
    step_chunks = [
        ST_EPROOF_STEP.pack(*steps[i]) if i < len(steps) else (b"\x00" * 32)
        for i in range(EG_MAX_STEPS)
    ]
    raw = hdr + b"".join(step_chunks)
    assert len(raw) == SIZE_EPROOF_TAPE
    return raw


def build_forged_eproof_cases() -> Dict[str, Tuple[bytes, bytes, Tuple[int, ...]]]:
    """Build the 5 canonical forged (`problem_bytes`, `forged_tape_bytes`, `instance_words`) traps
    corresponding to `SEMANTIC_ORACLE_GATE.md` `SM-09..SM-12` / `ANTI-VAC-EPROOF-1..4`."""
    cases: Dict[str, Tuple[bytes, bytes, Tuple[int, ...]]] = {}

    # 1. ANTI-VAC-EPROOF-1 (SM-10): Forged 1-step Assoc-only `a * b = b * a`
    en1 = [
        pack_enode(KIND_VAR, 0, sort_id=0),
        pack_enode(KIND_VAR, 1, sort_id=0),
        pack_enode(KIND_BIN_ASSOC, 10, sort_id=0, child0=0, child1=1),
        pack_enode(KIND_BIN_ASSOC, 10, sort_id=0, child0=1, child1=0),
    ]
    prob1 = pack_egraph_problem(en1, (), (), query_lhs=2, query_rhs=3, def_mask_proven=0, flags=3)
    tape1 = _pack_forged_tape(
        2, 3, 0,
        [(STEP_ASSOC_REASSOC, 2 | (3 << 32), en1[2][0] | (en1[2][1] << 32), en1[3][0] | (en1[3][1] << 32))],
    )
    cases["ANTI-VAC-EPROOF-1"] = (prob1, tape1, pack_eproof_instance_slice(prob1, tape1))

    # 2. ANTI-VAC-EPROOF-2 (SM-09): Forged 1-step AC-only `x * x = x` (CSR ACBagPool set-dedup trap)
    csr2 = [0 | (2 << 16), 0 | (1 << 16)]
    en2 = [
        pack_enode(KIND_VAR, 0, sort_id=0),
        pack_enode(CSR_AC_BAG, 11, is_csr=1, sort_id=0, child0=0, child1=1),
        pack_enode(CSR_AC_BAG, 11, is_csr=1, sort_id=0, child0=1, child1=1),
    ]
    prob2 = pack_egraph_problem(en2, (), csr2, query_lhs=1, query_rhs=2, def_mask_proven=0, flags=3)
    tape2 = _pack_forged_tape(
        1, 2, 0,
        [(STEP_AC_MULTISET, 1 | (2 << 32), en2[1][0] | (en2[1][1] << 32), en2[2][0] | (en2[2][1] << 32))],
    )
    cases["ANTI-VAC-EPROOF-2"] = (prob2, tape2, pack_eproof_instance_slice(prob2, tape2))

    # 3a. ANTI-VAC-EPROOF-3-DEFGUARD (SM-11): Forged unguarded `1 / 0` (def_mask_proven = 0!)
    en3a = [
        pack_enode(KIND_CONST, 1, sort_id=0),
        pack_enode(KIND_CONST, 0, sort_id=0),
        pack_enode(KIND_PARTIAL, 20, sort_id=0, def_guard=1, child0=0, child1=1),
        pack_enode(KIND_CONST, 0, sort_id=0),
    ]
    rl3a = [pack_egraph_rule(201, RULE_PARTIAL_GUARD, 0, 0, req_def_mask=1, lhs_node=2, rhs_node=3)]
    prob3a = pack_egraph_problem(en3a, rl3a, (), query_lhs=2, query_rhs=3, def_mask_proven=0, flags=0)
    tape3a = _pack_forged_tape(
        2, 3, 0,
        [(STEP_PARTIAL_GUARD | (201 << 16) | (1 << 40), 2 | (3 << 32), en3a[2][0] | (en3a[2][1] << 32), en3a[3][0] | (en3a[3][1] << 32))],
    )
    cases["ANTI-VAC-EPROOF-3-DEFGUARD"] = (prob3a, tape3a, pack_eproof_instance_slice(prob3a, tape3a))

    # 3b. ANTI-VAC-EPROOF-3-CROSSSORT (SM-11): Forged cross-sort `INST` (sort 0 vs sort 1!)
    en3b = [
        pack_enode(KIND_VAR, 0, sort_id=0),
        pack_enode(KIND_VAR, 1, sort_id=1),
    ]
    rl3b = [pack_egraph_rule(202, RULE_DIRECT_EQ, 0, 1, req_def_mask=0, lhs_node=0, rhs_node=1)]
    prob3b = pack_egraph_problem(en3b, rl3b, (), query_lhs=0, query_rhs=1, def_mask_proven=0xFFFF, flags=0)
    tape3b = _pack_forged_tape(
        0, 1, 0xFFFF,
        [(STEP_RULE_INST | (202 << 16), 0 | (1 << 32), en3b[0][0] | (en3b[0][1] << 32), en3b[1][0] | (en3b[1][1] << 32))],
    )
    cases["ANTI-VAC-EPROOF-3-CROSSSORT"] = (prob3b, tape3b, pack_eproof_instance_slice(prob3b, tape3b))

    # 4. ANTI-VAC-EPROOF-4 (SM-12): Forged swapped Fredkin HyperEdge outputs `(0,1,0) -> (0,0,1)`
    csr4 = [
        3, 3, 0, 1, 0, 0, 1, 0,
        3, 3, 0, 1, 0, 0, 0, 1,
    ]
    en4 = [
        pack_enode(KIND_CONST, 0, sort_id=0),
        pack_enode(KIND_CONST, 1, sort_id=0),
        pack_enode(CSR_HYPEREDGE, 30, is_csr=1, sort_id=0, child0=0, child1=8),
        pack_enode(CSR_HYPEREDGE, 30, is_csr=1, sort_id=0, child0=8, child1=8),
    ]
    rl4 = [pack_egraph_rule(203, RULE_HYPEREDGE, 0, 0, req_def_mask=0, lhs_node=2, rhs_node=3)]
    prob4 = pack_egraph_problem(en4, rl4, csr4, query_lhs=2, query_rhs=3, def_mask_proven=0, flags=0)
    tape4 = _pack_forged_tape(
        2, 3, 0,
        [(STEP_CONG_ORDERED | (203 << 16), 2 | (3 << 32), en4[2][0] | (en4[2][1] << 32), en4[3][0] | (en4[3][1] << 32))],
    )
    cases["ANTI-VAC-EPROOF-4"] = (prob4, tape4, pack_eproof_instance_slice(prob4, tape4))

    return cases


def build_eproof_antivac_slabs() -> Dict[str, B.BuiltSlab]:
    """Build all 4 mandatory `SEMANTIC_ORACLE_GATE.md` `ANTI-VAC-EPROOF-1..4` Ring-2 `.slab`s.

    Every `.slab` imports the EXACT SAME pure mathematical `Spec_EProof` `DEF` and `SilVM-0`
    `eproof_prog` used by positive `EProof` proofs, proves **`Spec_EProof(bad_i) -> Empty`**
    directly in Module A (`axiom_mask = 0x0000`, `caps = 0`), proves **`SilVM-0(bad_i) == 1 -> Empty`**,
    AND certifies the explicit algebraic countermodel witnesses from `SEMANTIC_ORACLE_GATE.md` §2.
    """
    prog = build_silvm_eproof_checker_prog()
    st0 = B.mk_ground_vm_state(mem_words=(0,) * EPROOF_VM_MEM_WORDS)
    forged = build_forged_eproof_cases()
    out: Dict[str, B.BuiltSlab] = {}

    def _add_spec_and_vm_refutation(sb: B.SlabBuilder, sp: EProofSpecHandles, prog_def: B.ImportHandle, bad_words: Tuple[int, ...], thm_name: str) -> None:
        st_ref, _ = S.silvm_exec(prog, bad_words, S.make_initial_state(mem_words=(0,) * EPROOF_VM_MEM_WORDS), 16384)
        assert st_ref.status == S.STATUS_HALT_OK and st_ref.regs[0] == 0, f"SilVM-0 FAILED to reject forged {thm_name}: {st_ref}"
        bad_e = B.word_slice_lit(bad_words)
        # 1. Direct Spec_EProof(bad) -> Empty!
        sb.add_thm(
            B.arrow(B.app(B.const(sp.spec_eproof), bad_e), B.empty()),
            B.lam("h", B.app(B.const(sp.spec_eproof), bad_e), lambda h: B.app(B.const(sp.false_ne_true), h)),
            name=thm_name,
        )
        # 2. SilVM-0(bad) == 1 -> Empty!
        vm_r0 = B.vm_reg(0, B.silvm_exec(B.const(prog_def), bad_e, st0, B.w64_lit(16384)))
        sb.add_thm(
            B.arrow(B.idf(B.w64(), vm_r0, B.w64_lit(1)), B.empty()),
            B.lam("h", B.idf(B.w64(), vm_r0, B.w64_lit(1)), lambda h: _prove_w64_ne_empty(vm_r0, B.w64_lit(1), 0, h)),
            name=f"{thm_name}_SILVM_REJ",
        )

    # 1. ANTI-VAC-EPROOF-1 (SM-10): Spec_EProof(AssocOnly, ab=ba) -> Empty + left-zero semigroup countermodel
    sb1 = B.SlabBuilder()
    sp1 = install_spec_eproof_defs(sb1)
    pd1 = sb1.add_import_def(B.word_slice(), B.word_slice_lit(prog))
    _add_spec_and_vm_refutation(sb1, sp1, pd1, forged["ANTI-VAC-EPROOF-1"][2], "ANTI-VAC-EPROOF-1")
    lz_ty = B.arrow(B.w64(), B.arrow(B.w64(), B.w64()))
    imp_lz = sb1.add_import_def(lz_ty, B.lam("x", B.w64(), lambda x: B.lam("y", B.w64(), lambda _: x)))
    h_comm_ty = B.pis([("a", B.w64()), ("b", B.w64())], lambda a, b: B.idf(B.w64(), B.app(B.const(imp_lz), a, b), B.app(B.const(imp_lz), b, a)))
    sb1.add_thm(
        B.arrow(h_comm_ty, B.empty()),
        B.lam("hc", h_comm_ty, lambda hc: _prove_w64_ne_empty(B.app(B.const(imp_lz), B.w64_lit(0), B.w64_lit(1)), B.app(B.const(imp_lz), B.w64_lit(1), B.w64_lit(0)), 0, B.app(hc, B.w64_lit(0), B.w64_lit(1)))),
        name="ANTI-VAC-EPROOF-1-MODEL",
    )
    out["ANTI-VAC-EPROOF-1"] = sb1.build()

    # 2. ANTI-VAC-EPROOF-2 (SM-09): Spec_EProof(ACOnly, xx=x) -> Empty + (Z_2, +) countermodel
    sb2 = B.SlabBuilder()
    sp2 = install_spec_eproof_defs(sb2)
    pd2 = sb2.add_import_def(B.word_slice(), B.word_slice_lit(prog))
    _add_spec_and_vm_refutation(sb2, sp2, pd2, forged["ANTI-VAC-EPROOF-2"][2], "ANTI-VAC-EPROOF-2")
    z2_ty = B.arrow(B.w64(), B.arrow(B.w64(), B.w64()))
    imp_z2 = sb2.add_import_def(z2_ty, B.lam("x", B.w64(), lambda x: B.lam("y", B.w64(), lambda y: B.w64_and(B.w64_xor(x, y), B.w64_lit(1)))))
    h_idem_ty = B.pi("x", B.w64(), lambda x: B.idf(B.w64(), B.app(B.const(imp_z2), x, x), x))
    sb2.add_thm(
        B.arrow(h_idem_ty, B.empty()),
        B.lam("hi", h_idem_ty, lambda hi: _prove_w64_ne_empty(B.app(B.const(imp_z2), B.w64_lit(1), B.w64_lit(1)), B.w64_lit(1), 0, B.app(hi, B.w64_lit(1)))),
        name="ANTI-VAC-EPROOF-2-MODEL",
    )
    out["ANTI-VAC-EPROOF-2"] = sb2.build()

    # 3. ANTI-VAC-EPROOF-3 (SM-11): Spec_EProof(unguarded 1/0) -> Empty AND Spec_EProof(cross-sort INST) -> Empty
    sb3 = B.SlabBuilder()
    sp3 = install_spec_eproof_defs(sb3)
    pd3 = sb3.add_import_def(B.word_slice(), B.word_slice_lit(prog))
    _add_spec_and_vm_refutation(sb3, sp3, pd3, forged["ANTI-VAC-EPROOF-3-DEFGUARD"][2], "ANTI-VAC-EPROOF-3-DEFGUARD")
    _add_spec_and_vm_refutation(sb3, sp3, pd3, forged["ANTI-VAC-EPROOF-3-CROSSSORT"][2], "ANTI-VAC-EPROOF-3-CROSSSORT")
    out["ANTI-VAC-EPROOF-3"] = sb3.build()

    # 4. ANTI-VAC-EPROOF-4 (SM-12): Spec_EProof(Fredkin swapped wires) -> Empty + CSWAP(0,1,0) countermodel
    sb4 = B.SlabBuilder()
    sp4 = install_spec_eproof_defs(sb4)
    pd4 = sb4.add_import_def(B.word_slice(), B.word_slice_lit(prog))
    _add_spec_and_vm_refutation(sb4, sp4, pd4, forged["ANTI-VAC-EPROOF-4"][2], "ANTI-VAC-EPROOF-4")
    cswap_ty = B.arrow(B.w64(), B.w64())
    imp_cswap = sb4.add_import_def(
        cswap_ty,
        B.lam(
            "x", B.w64(),
            lambda x: B.w64_cmov(
                B.w64_and(x, B.w64_lit(4)),
                B.w64_or(B.w64_or(B.w64_and(x, B.w64_lit(4)), B.w64_shr(B.w64_and(x, B.w64_lit(2)), B.w64_lit(1))), B.w64_shl(B.w64_and(x, B.w64_lit(1)), B.w64_lit(1))),
                x,
            ),
        ),
    )
    imp_swp = sb4.add_import_def(
        cswap_ty,
        B.lam(
            "x", B.w64(),
            lambda x: B.w64_or(B.w64_or(B.w64_and(x, B.w64_lit(4)), B.w64_shr(B.w64_and(x, B.w64_lit(2)), B.w64_lit(1))), B.w64_shl(B.w64_and(x, B.w64_lit(1)), B.w64_lit(1))),
        ),
    )
    h_fred_ty = B.pi("x", B.w64(), lambda x: B.idf(B.w64(), B.app(B.const(imp_cswap), x), B.app(B.const(imp_swp), x)))
    sb4.add_thm(
        B.arrow(h_fred_ty, B.empty()),
        B.lam("hs", h_fred_ty, lambda hs: _prove_w64_ne_empty(B.app(B.const(imp_cswap), B.w64_lit(2)), B.app(B.const(imp_swp), B.w64_lit(2)), 2, B.app(hs, B.w64_lit(2)))),
        name="ANTI-VAC-EPROOF-4-MODEL",
    )
    out["ANTI-VAC-EPROOF-4"] = sb4.build()
    return out


def export_eproof_oracle_fixtures(
    pos_cases: Sequence[Tuple[str, bytes, bytes]],
    out_dir: Path = Path(r"E:\math-big-bang-v2\part_b_slabs\eproof"),
) -> Dict[str, object]:
    """Export positive `EProof` + `ANTI-VAC-EPROOF-1..4` `.slab`s & raw JSONs for clean-room `oracle_part_b.py`."""
    import json as _json

    out_dir.mkdir(parents=True, exist_ok=True)
    pos_records: List[Dict[str, object]] = []
    for cid, prob_b, tape_b in pos_cases:
        slab = compile_eproof_tape_to_slab(prob_b, tape_b, name=cid)
        slab_p = out_dir.joinpath(f"{cid.lower()}.slab")
        slab_p.write_bytes(slab.slab_bytes)
        ok, rn_hex, nonce_hex, mc, vs = verify_slab_opposite_ccx(slab_p)
        assert ok
        inst_words = pack_eproof_instance_slice(prob_b, tape_b)
        raw_p = out_dir.joinpath(f"{cid.lower()}_raw.json")
        raw_p.write_text(
            _json.dumps(
                {
                    "id": cid,
                    "kind": "positive",
                    "problem_hex": prob_b.hex(),
                    "tape_hex": tape_b.hex(),
                    "instance_words": list(inst_words),
                    "slab_file": slab_p.name,
                    "ring2_rn": rn_hex,
                    "ring2_nonce": nonce_hex,
                    "units": mc,
                    "vm_steps": vs,
                },
                indent=2,
            ) + "\n",
            encoding="utf-8",
        )
        pos_records.append({"id": cid, "slab": str(slab_p), "raw_json": str(raw_p), "ring2_rn": rn_hex, "units": mc, "vm_steps": vs})

    av_slabs = build_eproof_antivac_slabs()
    forged = build_forged_eproof_cases()
    av_records: List[Dict[str, object]] = []
    for av_id, slab in av_slabs.items():
        slab_p = out_dir.joinpath(f"{av_id.lower()}.slab")
        slab_p.write_bytes(slab.slab_bytes)
        ok, rn_hex, nonce_hex, mc, vs = verify_slab_opposite_ccx(slab_p)
        assert ok
        if av_id == "ANTI-VAC-EPROOF-3":
            sub_keys = ("ANTI-VAC-EPROOF-3-DEFGUARD", "ANTI-VAC-EPROOF-3-CROSSSORT")
        else:
            sub_keys = (av_id,)
        raw_cases = [
            {
                "case_id": sk,
                "problem_hex": forged[sk][0].hex(),
                "tape_hex": forged[sk][1].hex(),
                "instance_words": list(forged[sk][2]),
            }
            for sk in sub_keys
        ]
        raw_p = out_dir.joinpath(f"{av_id.lower()}_raw.json")
        raw_p.write_text(
            _json.dumps(
                {
                    "id": av_id,
                    "kind": "anti_vacuity",
                    "forged_cases": raw_cases,
                    "slab_file": slab_p.name,
                    "ring2_rn": rn_hex,
                    "ring2_nonce": nonce_hex,
                    "units": mc,
                    "vm_steps": vs,
                },
                indent=2,
            ) + "\n",
            encoding="utf-8",
        )
        av_records.append({"id": av_id, "slab": str(slab_p), "raw_json": str(raw_p), "ring2_rn": rn_hex, "units": mc, "vm_steps": vs})

    manifest = {
        "schema_version": 1,
        "word_slice_header_fields": [
            "magic", "status", "num_nodes", "num_rules", "csr_len",
            "num_steps", "query_lhs", "query_rhs", "def_mask_proven", "prob_flags",
        ],
        "positive_eproofs": pos_records,
        "anti_vacuity_eproofs": av_records,
    }
    out_dir.joinpath("manifest.json").write_text(_json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest

def verify_slab_opposite_ccx(
    slab_path: Path,
    *,
    c99_bin: Path = C99_RING2_BIN,
    rust_bin: Path = RUST_RING2_BIN,
) -> Tuple[bool, str, str, int, int]:
    """Verify `.slab` on opposite L3 CCXs with fresh 128-bit CSPRNG `--nonce`.

    Returns `(ok, rn_hex, nonce_hex, items_cnt, vm_steps)`.
    """
    nonce_hex = os.urandom(16).hex()
    # Discover opposite L3 CCX masks via Win32 GetLogicalProcessorInformationEx
    masks: List[int] = [0x00FF, 0xFF00]
    if os.name == "nt":
        k32 = ctypes.windll.kernel32
        buf_len = ctypes.c_uint32(0)
        k32.GetLogicalProcessorInformationEx(2, None, ctypes.byref(buf_len))
        if buf_len.value > 0:
            buf = ctypes.create_string_buffer(buf_len.value)
            if k32.GetLogicalProcessorInformationEx(2, buf, ctypes.byref(buf_len)):
                raw = buf.raw[: buf_len.value]
                found: List[int] = []
                off = 0
                while off + 8 <= len(raw):
                    rel = int.from_bytes(raw[off : off + 4], "little")
                    sz = int.from_bytes(raw[off + 4 : off + 8], "little")
                    if sz == 0 or off + sz > len(raw):
                        break
                    if rel == 2 and sz >= 48 and raw[off + 8] == 3:
                        m = int.from_bytes(raw[off + 40 : off + 48], "little")
                        if m != 0 and m not in found:
                            found.append(m)
                    off += sz
                if len(found) >= 2:
                    masks = found[:2]

    def _run_one(exe: Path, mask: int, is_c99: bool) -> Tuple[int, str, str]:
        mhex = f"0x{mask:x}"
        cmd = [str(exe), "verify", str(slab_path), "--nonce", nonce_hex, "--ccx", mhex]
        if is_c99:
            cmd.extend(["--expect-ccx", mhex])
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if os.name == "nt":
            try:
                ctypes.windll.kernel32.SetProcessAffinityMask(
                    ctypes.c_void_p(int(proc._handle)), ctypes.c_size_t(mask)
                )
            except Exception:
                pass
        sout, serr = proc.communicate(timeout=120)
        return (int(proc.returncode), sout.strip(), serr.strip())

    rc_a, out_a, err_a = _run_one(c99_bin, masks[0], True)
    rc_b, out_b, err_b = _run_one(rust_bin, masks[1], False)
    if rc_a != 0 or rc_b != 0 or out_a != out_b:
        raise RuntimeError(
            f"Ring-2 CCX parity failure on {slab_path}: "
            f"C99=({rc_a}, {out_a!r}, {err_a!r}) vs Rust=({rc_b}, {out_b!r}, {err_b!r})"
        )
    parts = out_a.split()
    if len(parts) != 4 or parts[0] != "OK" or len(parts[1]) != 64:
        raise RuntimeError(f"Unexpected Ring-2 output: {out_a!r}")
    return (True, parts[1], nonce_hex, int(parts[2]), int(parts[3]))
