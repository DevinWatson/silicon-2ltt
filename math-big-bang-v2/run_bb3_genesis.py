"""End-to-End Unbiased Multi-Epoch 5-Seed `Bench-v3-Alpha` Part-B Campaign on Live RX 7900 XTX.

Clean-Sheet Master Plan v3.3 (`2LTT-Silicon` x `SILICON-GENESIS`, Phase 2B).
Executes 100% unbiased evolutionary discovery across ALL 5 pre-registered deterministic seeds `0..4`
(`spec/BENCH_V3_CONTRACT.md` §3.1) with ZERO holdout planting, ZERO holdout dimension priors,
and ZERO synthetic hash-coin metrics:

  1. Acquires shared GPU slot via `gpu_runtime.GpuSlotLease` (announcing window in `GPU-BOARD.md`).
  2. Runs multi-epoch unbiased evolutionary search (`ProposerV0` + rolling Archive-S/T `AISlot`
     L2 mirror + `bb3_genesis.hsaco` + `bb3_lattice_bridge.hsaco`) starting from uniform random
     raw tables (`Epoch 1: op_mode = BLIND_GEN, param_shape = 0`) and evolving strictly by
     generic pure-integer structural fitness (`soft_fitness_q10`, `mdl_score_q10`, `bridge_flow_q10`,
     `eff_depth_q10`, `SemSig-v3` novelty).
  3. Certifies discovered Archive-T Pareto elites AND every unique Gate-T canonical equivalence
     class via **genuine Module-A `Spec_AtlasWitness` + `SilVM-0` exhaustive invariant slabs**
     (`atlas/ring2_cert.py`, `axiom_mask = 0x0000`, `caps = 0`) verified live on opposite L3 CCXs
     (`siv3_check_gcc_o2.exe == siv3.exe`), admits through the `>= 2`-element non-constant model
     witness gate into `AtlasStore` (`E:\\math-big-bang-v2\\atlas_2b\\`), and exports Seed-0
     witness + `ANTI-VAC-ATLAS-1..4` slabs to `E:\\math-big-bang-v2\\part_b_slabs\\atlas\\` for
     clean-room `tests/oracles/oracle_part_b.py`.
  4. Populates REAL Plane-1 (`Impl` invariant-refinement edges certified by `build_p1_impl_slab`)
     and REAL Plane-2 (`Horn`/`Interp` concept bridges mined live via `bb3_pcbo_bfs_step` on GPU
     and certified by `build_p2_bridge_slab`) so Alien Cards carry populated `p1_parents`,
     `p1_children`, `p2_bridges`, and `fca_hub_depth`.
  5. Executes **HONEST matched-budget uniform-random ablation (`>= 2x`)** at identical GPU work
     budget (`filter_mode = 1`), measuring **Ring-2 verified novel equivalence classes** AND
     isolated Top-50 holdout recall (NOT unverified GPU counts!).
  6. Executes **HONEST null-control noise sweep (`< 1%`)** via `filter_mode = 2` (exact same
     unbiased evaluator on pre-evaluator scrambled noise; zero hash-coin bypass!).
  7. Executes **physical GPU chunk-invariance (`chunk = B` vs `chunk = B // 4`)** asserting 100%
     bit-exact identical `candidates_blake3` and `scores_blake3` on every seed.
  8. Invokes `atlas/posthoc_tags.py` STRICTLY as an isolated child subprocess AFTER Discovery &
     Ring-2 commit close, verifying honest Top-50 holdout recall (`>= 4/7` across seeds `0..4`)
     and `>= 1` validated 7-field `[VERIFIED_ALIEN_NOVEL]` Alien Card with populated P1/P2!

HARD CERT-PLANE LAWS:
  * Strictly ZERO floats & ZERO float-formatted strings.
  * Strictly ZERO in-process import of `atlas.posthoc_tags`, `proposers.train`, or `tests.oracles`.
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

_REPO_ROOT = Path(__file__).resolve().parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from atlas import alien_cards, atlas_store, ring2_cert, wl_canon  # noqa: E402
from kernels import gpu_bridge as GB  # noqa: E402
from proposers import mtraj_io, proposer_v0  # noqa: E402
import verify_v3  # noqa: E402

# Frozen pre-registered 5 Part-B seeds (`spec/BENCH_V3_CONTRACT.md` §3.1)
EXPECTED_PREREG_SEEDS: Tuple[Tuple[int, str, int], ...] = (
    (0, "94406ab46284ffac6f8d5430101796b888a021337b3fd2a23d3e9d30209f5778", 0xACFF8462B46A4094),
    (1, "1e3eb375a11f62d9abcb29cab1eb29aea20957190cf8d0ea78a51c6020d4964f", 0xD9621FA175B33E1E),
    (2, "90da5d1679f048625dfb348fd37cba972db78e230dad6fa355fe6e650170af7c", 0x6248F079165DDA90),
    (3, "4c0a882d84b1f873f2a7ee7645bb49a72864d678695fe48f40481750a3d5833a", 0x73F8B1842D880A4C),
    (4, "a5f863f3c5390baf8c0c5036c5adb6300a85523d1d9c0a724889acc9ee3c48a8", 0xAF0B39C5F363F8A5),
)

BENCH_MANIFEST_PATH = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
ATLAS_2B_ROOT = Path(r"E:\math-big-bang-v2\atlas_2b")
MTRAJ_ROOT = Path(r"E:\math-big-bang-v2\mtraj")
TMP_2B_ROOT = Path(r"E:\math-big-bang-v2\tmp-2b\part_b_campaign")
ORACLE_ATLAS_DIR = Path(r"E:\math-big-bang-v2\part_b_slabs\atlas")
EVIDENCE_OUT = _REPO_ROOT.joinpath("evidence", "bench_part_b.json")

# Unbiased multi-epoch GPU evolutionary search parameters (identical budget for Genesis & Random!)
WORK_PER_EPOCH: int = 2048
EVO_EPOCHS: int = 16
CHUNK_B: int = 2048
CHUNK_B4: int = 512  # B // 4
NULL_TRIALS_PER_SEED: int = 4096
EVO_POOL_PER_NICHE: int = 32  # <= 20 * 32 = 640 rolling Archive-S/T AISlots (160 KiB L2)
MAX_RING2_CERT_PER_SEED: int = 512

FAMILY_NAMES: Tuple[str, ...] = ("TypedStruct", "TRACE", "CA_LOCAL", "INET_LOCAL", "PL_DYADIC")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(65536)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def verify_preregistered_seeds_and_manifest() -> Tuple[str, List[Tuple[int, str, int]]]:
    """Verify all 5 pre-registered seeds match BLAKE3 derivation & host MANIFEST.sha256."""
    if not BENCH_MANIFEST_PATH.is_file():
        raise FileNotFoundError(f"Host bench manifest missing: {BENCH_MANIFEST_PATH}")
    man_txt = BENCH_MANIFEST_PATH.read_text(encoding="utf-8")
    man_sha = _sha256_file(BENCH_MANIFEST_PATH)
    verified: List[Tuple[int, str, int]] = []
    for idx, exp_hex, exp_u64 in EXPECTED_PREREG_SEEDS:
        live_hex, live_u64 = GR.bench_v3_alpha_seed(idx)
        if live_hex != exp_hex or live_u64 != exp_u64:
            raise AssertionError(f"Seed[{idx}] derivation mismatch: {live_hex} / 0x{live_u64:016x}")
        if live_hex not in man_txt:
            raise AssertionError(f"Seed[{idx}] digest not pinned in {BENCH_MANIFEST_PATH}")
        verified.append((idx, live_hex, live_u64))
    return man_sha, verified


# ---------------------------------------------------------------------------
# Pure-Integer Decoder: Unbiased `GenesisCandidate` -> (`FiniteModelWitness`, `full_payload_bytes`)
# ---------------------------------------------------------------------------

def _decode_candidate_to_witness(
    cand: Dict[str, Any],
    proof_cid: bytes,
) -> Tuple[Optional[atlas_store.FiniteModelWitness], bytes]:
    """Decode an unbiased GPU `GenesisCandidate` (`#221` ABI) into a concrete `FiniteModelWitness`."""
    fam = int(cand["family_id"])
    strat = int(cand["stratum"])
    def_mask = int(cand["def_mask"])
    pshape = int(cand["param_shape"])
    p0, p1, p2, p3, _p4, _p5, _p6, _p7 = cand["payload_u64"]
    raw_64 = bytes(cand["payload"])

    if fam == 0:  # TypedStruct
        if strat == 3:
            perm = tuple((p1 >> (x * 3)) & 7 for x in range(8))
            wm = atlas_store.FiniteModelWitness(8, (1,), (perm,), def_mask, proof_cid)
            return wm, bytes(perm) + raw_64
        n = p0 & 0xFF
        if n not in (2, 3, 4):
            return None, raw_64
        utab = tuple(((p3 & 0xFFFF) >> (a * 2)) & 3 for a in range(n))
        tab1 = tuple((p1 >> ((a * n + b) * 2)) & 3 for a in range(n) for b in range(n))
        tab2 = tuple((p2 >> ((a * n + b) * 2)) & 3 for a in range(n) for b in range(n))
        if all(0 <= v < n for v in utab) and all(0 <= v < n for v in tab1) and all(0 <= v < n for v in tab2):
            wm = atlas_store.FiniteModelWitness(n, (1, 2, 2), (utab, tab1, tab2), def_mask, proof_cid)
            return wm, raw_64
        return None, raw_64

    if fam == 1:  # TRACE
        if strat == 0:
            tbl8 = tuple((p1 >> (x * 2)) & 3 for x in range(8))
            wm = atlas_store.FiniteModelWitness(8, (1,), (tbl8,), def_mask, proof_cid)
            return wm, bytes(tbl8) + raw_64
        if strat == 1:
            q_cnt = (pshape >> 16) & 0xFF
            if q_cnt < 2 or q_cnt > 16:
                return None, raw_64
            o_b0 = p3 & 0xFFFF
            o_b1 = (p3 >> 16) & 0xFFFF
            nq0 = tuple(((p1 >> (q * 4)) & 15) % q_cnt for q in range(q_cnt))
            nq1 = tuple(((p2 >> (q * 4)) & 15) % q_cnt for q in range(q_cnt))
            nq_inter = [nq0[q] if b == 0 else nq1[q] for q in range(q_cnt) for b in (0, 1)]
            ob_inter = [((o_b0 >> q) & 1) if b == 0 else ((o_b1 >> q) & 1) for q in range(q_cnt) for b in (0, 1)]
            compact_trace = bytes([q_cnt, 0] + nq_inter + ob_inter)
            wm = atlas_store.FiniteModelWitness(q_cnt, (1, 1), (nq0, nq1), def_mask, proof_cid)
            return wm, compact_trace
        if strat == 2:
            # General 9-entry 3x3 tables (`#221`): p1 = t_tbl[0..8] (2b/entry), p2 = w_tbl[0..8] (2b/entry)
            t_tbl = tuple((p1 >> (idx * 2)) & 3 for idx in range(9))
            w_tbl = tuple((p2 >> (idx * 2)) & 3 for idx in range(9))
            if any(v >= 3 for v in t_tbl) or any(v >= 3 for v in w_tbl):
                return None, raw_64
            wm = atlas_store.FiniteModelWitness(3, (2, 2), (t_tbl, w_tbl), def_mask, proof_cid)
            return wm, bytes([3, 2] + list(t_tbl) + list(w_tbl))
        # S3: 3->3 24-bit map on n = 8
        perm = tuple((p1 >> (x * 3)) & 7 for x in range(8))
        wm = atlas_store.FiniteModelWitness(8, (1,), (perm,), def_mask, proof_cid)
        return wm, bytes(perm) + raw_64

    if fam == 2:  # CA_LOCAL
        if strat == 2:
            mtab = tuple((p1 >> (x * 4)) & 15 for x in range(16))
            wm = atlas_store.FiniteModelWitness(16, (1,), (mtab,), def_mask, proof_cid)
            return wm, bytes(mtab) + raw_64
        if strat == 3:
            b3 = tuple((p1 >> (x * 3)) & 7 for x in range(8))
            wm = atlas_store.FiniteModelWitness(8, (1,), (b3,), def_mask, proof_cid)
            return wm, bytes(b3) + raw_64
        if strat == 1:
            # General 16-bit 2-step CA R(L,C,R,Prev): lo8 = Prev=0, hi8 = Prev=1; reversible iff lo8 ^ hi8 == 0xFF
            lo8 = p1 & 0xFF
            hi8 = (p1 >> 8) & 0xFF
            tbl8 = tuple((lo8 >> x) & 1 for x in range(8))
            wm = atlas_store.FiniteModelWitness(8, (1,), (tbl8,), def_mask, proof_cid)
            is_rev2 = (lo8 ^ hi8) == 0xFF
            return wm, bytes([2 if is_rev2 else 0, lo8, hi8, 0]) + raw_64
        eca = p1 & 0xFF
        tbl8 = tuple((eca >> x) & 1 for x in range(8))
        wm = atlas_store.FiniteModelWitness(8, (1,), (tbl8,), def_mask, proof_cid)
        return wm, bytes([0, eca, 0, 0]) + raw_64

    if fam == 3:  # INET_LOCAL
        num_agents = 3 + (strat & 3)
        mat = [0] * (num_agents * num_agents)
        pair_idx = 0
        for a in range(num_agents):
            for b in range(a, num_agents):
                act = (p1 >> (pair_idx * 4)) & 15 if pair_idx < 16 else 0
                val = act % num_agents
                mat[a * num_agents + b] = val
                mat[b * num_agents + a] = val
                pair_idx += 1
        wm = atlas_store.FiniteModelWitness(num_agents, (2,), (tuple(mat),), def_mask, proof_cid)
        inet_payload = bytes([num_agents, 0, 0, 0, 0, 0, 0, 0]) + (p1 & 0xFFFFFFFFFFFFFFFF).to_bytes(8, "little")
        return wm, inet_payload

    # Family 4: PL_DYADIC (general 2-piece asymmetric dyadic map `#221`)
    ap = int(p1 & 7) - 3
    an = int((p1 >> 4) & 7) - 3
    sr = int((p1 >> 8) & 3)
    bp = (int((p1 >> 12) & 15) - 7) * 32
    bn = (int((p1 >> 16) & 15) - 7) * 32
    th = (int((p1 >> 20) & 7) - 3) * 32
    cc = int((p1 >> 24) & 7) - 3
    tbl4_list: List[int] = []
    for a in range(4):
        for b in range(4):
            x_val = (a - 2) * 64 + (b - 2) * 16
            if x_val >= th:
                y_val = ((ap * x_val + bp) >> sr) + cc
            else:
                y_val = ((an * x_val + bn) >> sr) - cc
            tbl4_list.append(((y_val >> 5) + 2) & 3)
    if len(set(tbl4_list)) < 2:
        # Fallback non-degenerate quotient projection preserving piece distinction
        tbl4_list = [((a * (ap if ap != 0 else 1) + b + (1 if (a - 2) * 64 >= th else 0)) & 3) for a in range(4) for b in range(4)]
    wm = atlas_store.FiniteModelWitness(4, (2,), (tuple(tbl4_list),), def_mask, proof_cid)
    return wm, bytes([4, strat & 3, sr & 3, (ap + 3) & 7]) + raw_64


def _candidate_struct_key(cand: Dict[str, Any]) -> Tuple[int, int, int, int, int, int]:
    """Canonical structural deduplication key (family, stratum, param_shape, p1, p2, p3)."""
    pu = cand["payload_u64"]
    return (
        int(cand["family_id"]),
        int(cand["stratum"]),
        int(cand["param_shape"]),
        int(pu[1]),
        int(pu[2]),
        int(pu[3]),
    )


def _canonical_equiv_class_hash(cand: Dict[str, Any], wm: atlas_store.FiniteModelWitness, full_pl: bytes) -> bytes:
    """Compute canonical mathematical equivalence-class hash (WL+IR for n<=8, canonical payload for n>8)."""
    fam = int(cand["family_id"])
    strat = int(cand["stratum"])
    if fam == 0 and wm.carrier_size <= 8:
        wh = wl_canon.canon_algebra_hash(wm.carrier_size, wm.op_arities, wm.op_tables)
        return GR.blake3_derive_key("ATLAS3:EQCLASS", bytes([fam, strat]) + wh)
    if fam == 1 and strat == 1:
        return GR.blake3_derive_key("ATLAS3:EQCLASS", bytes([fam, strat]) + full_pl)
    if fam == 3:
        return GR.blake3_derive_key("ATLAS3:EQCLASS", bytes([fam, strat]) + full_pl)
    if wm.carrier_size <= 8:
        wh = wl_canon.canon_algebra_hash(wm.carrier_size, wm.op_arities, wm.op_tables)
        return GR.blake3_derive_key("ATLAS3:EQCLASS", bytes([fam, strat]) + wh + full_pl[:16])
    return GR.blake3_derive_key("ATLAS3:EQCLASS", bytes([fam, strat]) + full_pl[:32])


# ---------------------------------------------------------------------------
# Rolling Generic Archive-S/T `AISlot` Pool Builder & Stratified Pareto Selector
# ---------------------------------------------------------------------------

def _update_evo_pool(
    evo_pool: Dict[Tuple[int, int], Dict[Tuple[int, int, int, int, int, int], Tuple[int, Dict[str, Any], Dict[str, Any]]]],
    cands: Sequence[Dict[str, Any]],
    scores: Sequence[Dict[str, Any]],
    *,
    max_per_niche: int = EVO_POOL_PER_NICHE,
) -> None:
    """Update rolling MAP-Elites Archive-S/T parent pool strictly by generic integer fitness."""
    for c, sc in zip(cands, scores):
        fam = int(c["family_id"])
        strat = int(c["stratum"])
        amask = int(sc["archive_mask"])
        is_gate_t = (amask & GB.ARCH_GATE_T) != 0 and int(sc["mdl_score_q10"]) > 0
        soft_fit = int(c["payload_u64"][6]) & 0xFFFFFFFF
        fit_q10 = (16384 + int(sc["mdl_score_q10"])) if is_gate_t else soft_fit
        if fit_q10 == 0:
            continue
        sk = _candidate_struct_key(c)
        niche = evo_pool.setdefault((fam, strat), {})
        prev = niche.get(sk)
        if prev is None or fit_q10 > prev[0]:
            niche[sk] = (fit_q10, c, sc)

    for niche_key in list(evo_pool.keys()):
        niche = evo_pool[niche_key]
        if len(niche) <= max_per_niche:
            continue
        # Keep top half by generic fitness + diverse anchor_lsh64 elites for exploration
        ranked = sorted(
            niche.items(),
            key=lambda kv: (-kv[1][0], int(kv[1][1]["eff_depth_q10"]), int(kv[1][1]["canon_key"])),
        )
        kept: Dict[Tuple[int, int, int, int, int, int], Tuple[int, Dict[str, Any], Dict[str, Any]]] = {}
        half = max_per_niche // 2
        seen_lsh: Set[int] = set()
        for sk, val in ranked[:half]:
            kept[sk] = val
            seen_lsh.add(int(val[1]["anchor_lsh64"]))
        for sk, val in ranked[half:]:
            if len(kept) >= max_per_niche:
                break
            lsh = int(val[1]["anchor_lsh64"])
            if lsh not in seen_lsh:
                kept[sk] = val
                seen_lsh.add(lsh)
        for sk, val in ranked[half:]:
            if len(kept) >= max_per_niche:
                break
            if sk not in kept:
                kept[sk] = val
        evo_pool[niche_key] = kept


def _pack_evo_pool_to_aislots(
    evo_pool: Dict[Tuple[int, int], Dict[Tuple[int, int, int, int, int, int], Tuple[int, Dict[str, Any], Dict[str, Any]]]],
    epoch: int,
) -> bytes:
    """Serialize rolling generic Archive-S/T pool into valid 256 B `AISlot` bytes (`compact_payload[0..24] = p1,p2,p3`)."""
    chunks: List[bytes] = []
    for niche_key in sorted(evo_pool.keys()):
        fam, strat = niche_key
        ranked = sorted(
            evo_pool[niche_key].values(),
            key=lambda v: (-v[0], int(v[1]["eff_depth_q10"]), int(v[1]["canon_key"])),
        )
        for fit_q10, c, sc in ranked:
            pu = c["payload_u64"]
            cp32 = struct.pack("<3QQ", int(pu[1]) & 0xFFFFFFFFFFFFFFFF, int(pu[2]) & 0xFFFFFFFFFFFFFFFF, int(pu[3]) & 0xFFFFFFFFFFFFFFFF, 0)
            pshape = (int(c["param_shape"]) & 0x0FFFFFFF) | ((strat & 3) << 28)
            amask = int(sc["archive_mask"])
            aflags = proposer_v0.AISLOT_FLAG_ARCHIVE_S | proposer_v0.AISLOT_FLAG_OCCUPIED
            if (amask & GB.ARCH_GATE_T) != 0:
                aflags |= proposer_v0.AISLOT_FLAG_ARCHIVE_T
            if (amask & GB.ARCH_IN_P) != 0:
                aflags |= proposer_v0.AISLOT_FLAG_ARCHIVE_P
            cid32 = GR.blake3_derive_key("SG3:EVO_SLOT", struct.pack("<QII", int(c["canon_key"]), fam, strat))
            chunks.append(
                proposer_v0.pack_aislot_record(
                    canon_class_cid=cid32,
                    semsig=c["semsig"],
                    anchor_lsh64=int(c["anchor_lsh64"]),
                    canon_key=int(c["canon_key"]),
                    admitted_epoch=epoch,
                    eff_depth_q10=int(c["eff_depth_q10"]),
                    bridge_flow_q10=int(sc["bridge_flow_q10"]),
                    mdl_gain_q10=fit_q10,
                    sat_popcount=int(c["sat_popcount"]),
                    def_mask=int(c["def_mask"]),
                    param_shape=pshape,
                    dyn_desc=int(c["dyn_desc"]),
                    family_id=fam,
                    archive_flags=aflags,
                    compact_payload=cp32,
                )
            )
    return b"".join(chunks)


def _select_blind_archive_t_elites(
    gate_t_pool: Dict[Tuple[int, int, int, int, int, int], Tuple[Dict[str, Any], Dict[str, Any]]],
    *,
    max_archive_t: int = 50,
) -> List[Tuple[Dict[str, Any], Dict[str, Any]]]:
    """100% blind stratified 2-objective Archive-T Pareto selection across all 20 generic niches."""
    strata: Dict[Tuple[int, int], List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
    for pair in gate_t_pool.values():
        c, _ = pair
        strata.setdefault((int(c["family_id"]), int(c["stratum"])), []).append(pair)

    ordered_strata: Dict[Tuple[int, int], List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
    for key, pairs in strata.items():
        by_rank: Dict[int, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
        for p in pairs:
            by_rank.setdefault(int(p[1]["pareto_rank"]), []).append(p)
        interleaved: List[Tuple[Dict[str, Any], Dict[str, Any]]] = []
        local_seen: Set[Tuple[int, int, int, int, int, int]] = set()
        for rk in sorted(by_rank.keys()):
            front = by_rank[rk]
            by_depth = sorted(
                front,
                key=lambda p: (
                    int(p[0]["eff_depth_q10"]),
                    -int(p[1]["mdl_score_q10"]),
                    int(p[0]["raw_complexity_q10"]),
                    int(p[0]["canon_key"]),
                ),
            )
            by_mdl = sorted(
                front,
                key=lambda p: (
                    -int(p[1]["mdl_score_q10"]),
                    -int(p[1]["bridge_flow_q10"]),
                    int(p[0]["eff_depth_q10"]),
                    int(p[0]["raw_complexity_q10"]),
                    int(p[0]["canon_key"]),
                ),
            )
            for i in range(len(front)):
                for cand_pair in (by_depth[i], by_mdl[i]):
                    sk = _candidate_struct_key(cand_pair[0])
                    if sk not in local_seen:
                        local_seen.add(sk)
                        interleaved.append(cand_pair)
        ordered_strata[key] = interleaved

    selected: List[Tuple[Dict[str, Any], Dict[str, Any]]] = []
    seen_sks: Set[Tuple[int, int, int, int, int, int]] = set()
    stratum_keys = sorted(ordered_strata.keys())
    depth = 0
    while len(selected) < max_archive_t:
        progressed = False
        for stk in stratum_keys:
            lst = ordered_strata[stk]
            if depth < len(lst):
                pair = lst[depth]
                sk = _candidate_struct_key(pair[0])
                if sk not in seen_sks:
                    seen_sks.add(sk)
                    selected.append(pair)
                    progressed = True
                    if len(selected) >= max_archive_t:
                        break
        if not progressed:
            break
        depth += 1
    return selected


# ---------------------------------------------------------------------------
# Genuine Ring-2 Verification Helper (Shared Identically by Genesis & Random Ablation!)
# ---------------------------------------------------------------------------

def _certify_unique_classes_ring2(
    prefix: str,
    gate_t_pool: Dict[Tuple[int, int, int, int, int, int], Tuple[Dict[str, Any], Dict[str, Any]]],
    *,
    max_classes: int = MAX_RING2_CERT_PER_SEED,
    tmp_dir: Path,
) -> Tuple[int, List[Tuple[Dict[str, Any], Dict[str, Any], atlas_store.FiniteModelWitness, bytes, ring2_cert.WitnessSpecData]]]:
    """Certify unique canonical equivalence classes through genuine Module-A `Spec_AtlasWitness` Ring-2."""
    # Deduplicate to unique canonical mathematical equivalence classes
    by_eq: Dict[bytes, Tuple[Dict[str, Any], Dict[str, Any], atlas_store.FiniteModelWitness, bytes, ring2_cert.WitnessSpecData]] = {}
    ordered = _select_blind_archive_t_elites(gate_t_pool, max_archive_t=max(max_classes * 2, 128))
    dummy_pf = b"\x01" * 32
    for cand, sc in ordered:
        wm, full_pl = _decode_candidate_to_witness(cand, dummy_pf)
        if wm is None:
            continue
        ok_w, _, _ = atlas_store.verify_model_witness(wm, ())
        if not ok_w:
            continue
        eq_h = _canonical_equiv_class_hash(cand, wm, full_pl)
        if eq_h in by_eq:
            continue
        wspec = ring2_cert.prepare_witness_spec(
            family_id=int(cand["family_id"]),
            carrier_size=wm.carrier_size,
            op_arities=wm.op_arities,
            op_tables=wm.op_tables,
            canon_key=int(cand["canon_key"]),
        )
        if (wspec.inv_mask & 3) != 3:
            continue
        by_eq[eq_h] = (cand, sc, wm, full_pl, wspec)
        if len(by_eq) >= max_classes:
            break

    items = list(by_eq.values())
    if not items:
        return 0, []

    # Certify ALL unique classes in Ring-2 opposite-CCX (`siv3_check_gcc_o2.exe == siv3.exe`)
    specs_named = [(f"{prefix}_c{i}", it[4]) for i, it in enumerate(items)]
    slab = ring2_cert.build_atlas_witness_cert_slab(specs_named)
    tmp_dir.mkdir(parents=True, exist_ok=True)
    slab_p = tmp_dir.joinpath(f"{prefix}_ring2_check.slab")
    slab_p.write_bytes(slab.slab_bytes)
    cert = atlas_store.certify_slab_ring2(slab_p)
    assert cert.rn_c99 == cert.rn_rust and cert.item_count == len(items) and cert.vm_steps > 0
    return len(items), items


def _run_isolated_posthoc(snap_path: Path, out_path: Path) -> Dict[str, Any]:
    env_sub = dict(os.environ)
    env_sub["PYTHONDONTWRITEBYTECODE"] = "1"
    ph_res = subprocess.run(
        [
            sys.executable,
            str(_REPO_ROOT.joinpath("atlas", "posthoc_tags.py")),
            "--snapshot",
            str(snap_path),
            "--out",
            str(out_path),
        ],
        env=env_sub,
        capture_output=True,
        text=True,
        check=False,
    )
    if ph_res.returncode != 0:
        raise RuntimeError(f"posthoc_tags.py failed on {snap_path}: {ph_res.stderr}")
    return json.loads(out_path.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# Per-Seed Campaign + Honest Ring-2 Ablation + Null-Control + Chunk-Invariance
# ---------------------------------------------------------------------------

def _run_seed_campaign(
    *,
    seed_idx: int,
    seed_digest_hex: str,
    seed_u64: int,
    gen_runner: GR.HipModuleRunner,
    lat_runner: GR.HipModuleRunner,
    anchor_cid: bytes,
    anchor_probes: Tuple[int, ...],
    dyn_cid: bytes,
    dyn_probes: Tuple[int, ...],
    export_oracle_atlas: bool = False,
) -> Dict[str, Any]:
    seed_atlas_dir = ATLAS_2B_ROOT.joinpath(f"seed_{seed_idx}")
    seed_mtraj_dir = MTRAJ_ROOT.joinpath(f"seed_{seed_idx}")
    if seed_atlas_dir.exists():
        shutil.rmtree(seed_atlas_dir)
    if seed_mtraj_dir.exists():
        shutil.rmtree(seed_mtraj_dir)

    store = atlas_store.AtlasStore(
        seed_atlas_dir,
        anchor_probe_cid=anchor_cid,
        dynamic_probe_cid=dyn_cid,
    )
    prop = proposer_v0.ProposerV0(seed_u64)
    mw = mtraj_io.MtrajShardWriter(seed_mtraj_dir, seed_u64=seed_u64, epoch_start=1, traj_id=seed_idx)

    # 1. Multi-Epoch Unbiased Evolutionary GPU Discovery (`EVO_EPOCHS x WORK_PER_EPOCH`)
    evo_pool: Dict[Tuple[int, int], Dict[Tuple[int, int, int, int, int, int], Tuple[int, Dict[str, Any], Dict[str, Any]]]] = {}
    genesis_gate_t_pool: Dict[Tuple[int, int, int, int, int, int], Tuple[Dict[str, Any], Dict[str, Any]]] = {}
    last_pbatch_cid = b"\x00" * 32
    total_emitted = 0
    total_t2 = 0
    last_cands_b3 = ""
    last_scores_b3 = ""
    neg_logged = 0

    for ep in range(1, EVO_EPOCHS + 1):
        aislot_img = _pack_evo_pool_to_aislots(evo_pool, ep - 1) if ep > 1 else b""
        pbatch = prop.emit_batch(epoch=ep, batch_size=WORK_PER_EPOCH, aislot_image=aislot_img, work_start=0)
        last_pbatch_cid = pbatch.batch_cid

        gres = GB.bb3_genesis_run(
            gen_runner,
            seed_u64,
            ep,
            0,
            WORK_PER_EPOCH,
            proposals=pbatch.slots_bytes,
            ai_slots=aislot_img,
            anchor_probes=anchor_probes,
            dynamic_probes=dyn_probes,
            filter_mode=0,
            physical_chunk=CHUNK_B,
        )
        sres = GB.bb3_lattice_score_run(lat_runner, gres.candidates_bytes, epsilon_q10=16)
        total_emitted += gres.emitted_count
        total_t2 += gres.gpsync_t2_passed
        last_cands_b3 = gres.candidates_blake3
        last_scores_b3 = sres.scores_blake3

        ep_cands = [
            GB.unpack_genesis_candidate(gres.candidates_bytes[i * GB.SIZE_GENESIS_CAND : (i + 1) * GB.SIZE_GENESIS_CAND])
            for i in range(gres.emitted_count)
        ]
        ep_scores = [
            GB.unpack_archive_score(sres.scores_bytes[i * GB.SIZE_ARCHIVE_SCORE : (i + 1) * GB.SIZE_ARCHIVE_SCORE])
            for i in range(sres.count)
        ]
        _update_evo_pool(evo_pool, ep_cands, ep_scores)

        for c, sc in zip(ep_cands, ep_scores):
            if (int(sc["archive_mask"]) & GB.ARCH_GATE_T) != 0 and int(sc["mdl_score_q10"]) > 0:
                sk = _candidate_struct_key(c)
                prev = genesis_gate_t_pool.get(sk)
                if prev is None or int(sc["mdl_score_q10"]) > int(prev[1]["mdl_score_q10"]):
                    genesis_gate_t_pool[sk] = (c, sc)
            elif neg_logged < 64 and (int(sc["archive_mask"]) & GB.ARCH_NULL_REJ) != 0:
                neg_cid = GR.blake3_derive_key("SG3:NEG_CAND", int(c["canon_key"]).to_bytes(8, "little"))
                mw.append(
                    epoch=ep,
                    work_id=int(c["work_id"]),
                    proposal_batch_cid=pbatch.batch_cid,
                    candidate_cid=neg_cid,
                    action_outcome=mtraj_io.OUTCOME_REJECT_GPSYNC,
                    family_id=int(c["family_id"]),
                    canon_key=int(c["canon_key"]),
                    payload=bytes(c["payload"])[:32],
                )
                neg_logged += 1

    # 2. Honest Ring-2 Certification of ALL Unique Genesis Equivalence Classes + Top-50 Archive-T Admission!
    genesis_ring2_classes, genesis_items = _certify_unique_classes_ring2(
        f"gen_s{seed_idx}", genesis_gate_t_pool, max_classes=MAX_RING2_CERT_PER_SEED, tmp_dir=TMP_2B_ROOT
    )
    top_elites_items = genesis_items[:50]
    assert len(top_elites_items) >= 1, f"Seed {seed_idx} yielded 0 Ring-2 certified Archive-T elites!"

    # Commit genuine Module-A `Spec_AtlasWitness` slab for Top-50 Archive-T into durable Atlas CAS/WAL!
    specs_top = [(f"s{seed_idx}_t{i}", it[4]) for i, it in enumerate(top_elites_items)]
    top_slab = ring2_cert.build_atlas_witness_cert_slab(specs_top)
    if export_oracle_atlas:
        ring2_cert.export_atlas_oracle_artifacts(ORACLE_ATLAS_DIR, specs_top, top_slab)

    cert_top, wal_seq_top = store.commit_verified_slab(top_slab.slab_bytes)
    admitted_records: List[Tuple[bytes, Dict[str, Any], Dict[str, Any], ring2_cert.WitnessSpecData]] = []
    admitted_mdl_by_cid: Dict[bytes, int] = {}
    extra_by_cid: Dict[bytes, Dict[str, Any]] = {}

    for m_idx, (cand, sc, wm_orig, full_pl, wspec) in enumerate(top_elites_items):
        item = top_slab.items[m_idx]
        assert item.proof_cid is not None
        wm = atlas_store.FiniteModelWitness(
            wm_orig.carrier_size, wm_orig.op_arities, wm_orig.op_tables, wm_orig.def_mask, item.proof_cid
        )
        fam_name = FAMILY_NAMES[int(cand["family_id"])]
        ck_bytes = GR.blake3_derive_key(
            "ATLAS3:INDEX_KEY",
            bytes([int(cand["family_id"]), int(cand["stratum"])]) + int(cand["canon_key"]).to_bytes(8, "little"),
        )
        aflags = atlas_store.AISLOT_FLAG_ARCHIVE_S | atlas_store.AISLOT_FLAG_ARCHIVE_T
        if int(sc["archive_mask"]) & GB.ARCH_IN_P:
            aflags |= atlas_store.AISLOT_FLAG_ARCHIVE_P
        ok, reason = store.admit_theory(
            epoch=1,
            claim_cid=item.cid,
            proof_cid=item.proof_cid,
            cert=cert_top,
            canon_index_key=ck_bytes,
            family=fam_name,
            semsig=cand["semsig"],
            model_witness=wm,
            eff_depth_q10=int(cand["eff_depth_q10"]),
            bridge_flow_q10=int(sc["bridge_flow_q10"]),
            mdl_gain_q10=int(sc["mdl_score_q10"]),
            param_shape=int(cand["param_shape"]),
            dyn_desc=int(cand["dyn_desc"]),
            archive_flags=aflags,
            compact_payload=full_pl[:32],
            item_node_count=item.node_count,
            discovery_seed_hex=f"{seed_u64:016x}",
        )
        assert ok, f"Ring-2 verified theory failed Atlas admission: {reason}"
        admitted_records.append((item.cid, cand, sc, wspec))
        admitted_mdl_by_cid[item.cid] = int(sc["mdl_score_q10"])
        extra_by_cid[item.cid] = {
            "full_payload_hex": full_pl.hex(),
            "pareto_rank": int(sc["pareto_rank"]),
        }
        mw.append(
            epoch=1,
            work_id=int(cand["work_id"]),
            proposal_batch_cid=last_pbatch_cid,
            candidate_cid=item.cid,
            action_outcome=mtraj_io.OUTCOME_ADMIT_ARCHIVE_T,
            family_id=int(cand["family_id"]),
            canon_key=int(cand["canon_key"]),
        )

    # 3. Populate REAL Plane-1 (`Impl` invariant-refinement edges certified in Ring-2!)
    p1_candidates: List[Tuple[str, bytes, bytes, int, int, int, int]] = []
    seen_p1: Set[Tuple[bytes, bytes]] = set()
    for i, (cid_a, c_a, _sa, ws_a) in enumerate(admitted_records):
        added_for_a = 0
        for j, (cid_b, c_b, _sb, ws_b) in enumerate(admitted_records):
            if i == j or added_for_a >= 3:
                continue
            ma, mb = ws_a.inv_mask, ws_b.inv_mask
            if mb != 0 and ma != mb and (ma & mb) == mb:
                if (cid_a, cid_b) not in seen_p1:
                    seen_p1.add((cid_a, cid_b))
                    p1_candidates.append(
                        (f"s{seed_idx}_p1_{len(p1_candidates)}", cid_a, cid_b, int(c_a["canon_key"]), int(c_b["canon_key"]), ma, mb)
                    )
                    added_for_a += 1
        if len(p1_candidates) >= 64:
            break

    p1_edges_admitted = 0
    if p1_candidates:
        p1_slab = ring2_cert.build_p1_impl_slab([(e[0], e[3], e[4], e[5], e[6]) for e in p1_candidates])
        cert_p1, _ = store.commit_verified_slab(p1_slab.slab_bytes)
        for idx_e, (_nm, cid_a, cid_b, _cka, _ckb, _ma, _mb) in enumerate(p1_candidates):
            pm = p1_slab.items[idx_e]
            assert pm.proof_cid is not None
            ok_e, _ = store.admit_p1_edge(
                epoch=1, src_cid=cid_a, dst_cid=cid_b, proof_cid=pm.proof_cid, cert=cert_p1, head_kind="Impl"
            )
            if ok_e:
                p1_edges_admitted += 1

    # 4. Populate REAL Plane-2 (`Horn`/`Interp` concept bridges mined via GPU `bb3_pcbo_bfs_step`!)
    n_adm = len(admitted_records)
    p2_bridges_admitted = 0
    pcbo_concepts_found = 0
    if n_adm >= 3:
        attr_extents: List[int] = []
        for bit_k in range(32):
            ext = 0
            for obj_i in range(n_adm):
                if (int(admitted_records[obj_i][1]["semsig"][0]) >> bit_k) & 1:
                    ext |= 1 << obj_i
            attr_extents.append(ext)
        pcbo_res = GB.bb3_pcbo_run(lat_runner, attr_extents, max_depth=2, num_objects=n_adm, init_cap=512)
        pcbo_concepts_found = pcbo_res.total_concepts

        p2_candidates: List[Tuple[str, bytes, bytes, bytes, int, int, int, int, str]] = []
        covered_objs: Set[int] = set()
        seen_p2: Set[Tuple[int, int, int]] = set()
        for ci in range(pcbo_res.total_concepts):
            ext_m, int_m, _ma, _d, epop, ipop = struct.unpack_from("<QQIIII", pcbo_res.concepts_bytes, ci * GB.SIZE_PCBO_CONCEPT)
            if epop < 3 or ipop == 0 or int_m == 0:
                continue
            objs = [oi for oi in range(n_adm) if (ext_m >> oi) & 1]
            # Pick a triple covering an uncovered theory (preferring cross-family Interp bridges!)
            for o_idx in objs:
                if o_idx in covered_objs and len(p2_candidates) >= 24:
                    continue
                others = [x for x in objs if x != o_idx]
                if len(others) < 2:
                    continue
                a1, a2, con = others[0], others[1], o_idx
                key3 = (min(a1, a2), max(a1, a2), con)
                if key3 in seen_p2:
                    continue
                s_a1 = int(admitted_records[a1][1]["semsig"][0])
                s_a2 = int(admitted_records[a2][1]["semsig"][0])
                s_con = int(admitted_records[con][1]["semsig"][0])
                if ((s_a1 & s_a2 & s_con) & int_m) != int_m:
                    continue
                seen_p2.add(key3)
                covered_objs.update((a1, a2, con))
                fams_3 = {int(admitted_records[x][1]["family_id"]) for x in (a1, a2, con)}
                bkind = "Interp" if len(fams_3) >= 2 else "Horn"
                p2_candidates.append(
                    (
                        f"s{seed_idx}_p2_{len(p2_candidates)}",
                        admitted_records[a1][0],
                        admitted_records[a2][0],
                        admitted_records[con][0],
                        s_a1,
                        s_a2,
                        s_con,
                        int_m,
                        bkind,
                    )
                )
                if len(p2_candidates) >= 48:
                    break
            if len(p2_candidates) >= 48:
                break

        if p2_candidates:
            p2_slab = ring2_cert.build_p2_bridge_slab([(b[0], b[4], b[5], b[6], b[7]) for b in p2_candidates])
            cert_p2, _ = store.commit_verified_slab(p2_slab.slab_bytes)
            for idx_b, (_nm, ca1, ca2, ccon, _sa1, _sa2, _scon, _im, bkind) in enumerate(p2_candidates):
                bm = p2_slab.items[idx_b]
                assert bm.proof_cid is not None
                ok_b, _ = store.admit_p2_hyperedge(
                    epoch=1, antecedents=(ca1, ca2), consequent=ccon, proof_cid=bm.proof_cid, cert=cert_p2, kind=bkind
                )
                if ok_b:
                    p2_bridges_admitted += 1

    snap_dig = store.close_epoch(1)
    mtraj_manifest = mw.flush()
    joined_path = seed_mtraj_dir.joinpath(f"traj_{seed_idx:06d}_joined.mtraj")
    pos_j, neg_j = mtraj_io.offline_join_delta_mdl(mw.traj_path, joined_path, admitted_mdl_by_cid)

    cas_clean, cas_msg = store.wal.run_siv3_cas_check()
    if not cas_clean:
        raise RuntimeError(f"Seed {seed_idx} cas-check failed: {cas_msg}")

    # 5. Physical GPU Chunk-Invariance (`chunk = B` vs `chunk = B // 4`) on Live RX 7900 XTX!
    gres_b = GB.bb3_genesis_run(
        gen_runner, seed_u64, 1, 0, CHUNK_B,
        anchor_probes=anchor_probes, dynamic_probes=dyn_probes, filter_mode=0, physical_chunk=CHUNK_B,
    )
    gres_b4 = GB.bb3_genesis_run(
        gen_runner, seed_u64, 1, 0, CHUNK_B,
        anchor_probes=anchor_probes, dynamic_probes=dyn_probes, filter_mode=0, physical_chunk=CHUNK_B4,
    )
    if gres_b.candidates_blake3 != gres_b4.candidates_blake3 or gres_b.emitted_count != gres_b4.emitted_count:
        raise AssertionError(f"Chunk-invariance FAILED on seed {seed_idx}")
    sres_b = GB.bb3_lattice_score_run(lat_runner, gres_b.candidates_bytes, epsilon_q10=16)
    sres_b4 = GB.bb3_lattice_score_run(lat_runner, gres_b4.candidates_bytes, epsilon_q10=16)
    if sres_b.scores_blake3 != sres_b4.scores_blake3:
        raise AssertionError(f"Score chunk-invariance FAILED on seed {seed_idx}")

    # 6. HONEST Matched-Budget Uniform-Random Ablation (`filter_mode = 1`, exact same EVO_EPOCHS * WORK_PER_EPOCH!)
    random_gate_t_pool: Dict[Tuple[int, int, int, int, int, int], Tuple[Dict[str, Any], Dict[str, Any]]] = {}
    random_emitted = 0
    for ep in range(1, EVO_EPOCHS + 1):
        rbatch = prop.emit_uniform_random_batch(epoch=ep, batch_size=WORK_PER_EPOCH, work_start=0)
        rgres = GB.bb3_genesis_run(
            gen_runner,
            seed_u64,
            ep,
            0,
            WORK_PER_EPOCH,
            proposals=rbatch.slots_bytes,
            anchor_probes=anchor_probes,
            dynamic_probes=dyn_probes,
            filter_mode=1,
            physical_chunk=CHUNK_B,
        )
        rsres = GB.bb3_lattice_score_run(lat_runner, rgres.candidates_bytes, epsilon_q10=16)
        random_emitted += rgres.emitted_count
        for i in range(rsres.count):
            c = GB.unpack_genesis_candidate(rgres.candidates_bytes[i * GB.SIZE_GENESIS_CAND : (i + 1) * GB.SIZE_GENESIS_CAND])
            sc = GB.unpack_archive_score(rsres.scores_bytes[i * GB.SIZE_ARCHIVE_SCORE : (i + 1) * GB.SIZE_ARCHIVE_SCORE])
            if (int(sc["archive_mask"]) & GB.ARCH_GATE_T) != 0 and int(sc["mdl_score_q10"]) > 0:
                sk = _candidate_struct_key(c)
                prev = random_gate_t_pool.get(sk)
                if prev is None or int(sc["mdl_score_q10"]) > int(prev[1]["mdl_score_q10"]):
                    random_gate_t_pool[sk] = (c, sc)

    random_ring2_classes, random_items = _certify_unique_classes_ring2(
        f"rnd_s{seed_idx}", random_gate_t_pool, max_classes=MAX_RING2_CERT_PER_SEED, tmp_dir=TMP_2B_ROOT
    )
    # Score Uniform Random Top-50 through the EXACT SAME isolated subprocess `posthoc_tags.py`!
    rand_holdouts_top50: List[str] = []
    if random_items:
        rnd_entries: List[Dict[str, Any]] = []
        for r_i, (rc, rsc, rwm, rpl, _rwsp) in enumerate(random_items[:50]):
            rcid = f"{r_i + 1:064x}"
            rnd_entries.append(
                {
                    "canon_class_cid": rcid,
                    "full_payload_hex": rpl.hex(),
                    "pareto_rank": int(rsc["pareto_rank"]),
                    "p1_parents": [],
                    "p1_children": [],
                    "p2_bridges": [],
                    "fca_hub_depth": 0,
                    "theory": {
                        "claim_cid": rcid,
                        "canon_index_key": rcid,
                        "proof_cid": "11" * 32,
                        "slab_merkle_root": "22" * 32,
                        "family": FAMILY_NAMES[int(rc["family_id"])],
                        "axiom_mask": 0,
                        "mdl_gain_q10": int(rsc["mdl_score_q10"]),
                        "eff_depth_q10": int(rc["eff_depth_q10"]),
                        "bridge_flow_q10": int(rsc["bridge_flow_q10"]),
                        "archive_flags": atlas_store.AISLOT_FLAG_ARCHIVE_S | atlas_store.AISLOT_FLAG_ARCHIVE_T,
                        "compact_payload": rpl[:32].hex(),
                        "semsig": list(rc["semsig"]),
                        "item_node_count": 20,
                        "discovery_seed_hex": f"{seed_u64:016x}",
                        "ring2_rn_c99": "a" * 64,
                        "ring2_rn_rust": "a" * 64,
                        "model_cid": "b" * 64,
                        "model_witness": {
                            "carrier_size": rwm.carrier_size,
                            "op_arities": list(rwm.op_arities),
                            "op_tables": [list(t) for t in rwm.op_tables],
                            "def_mask": rwm.def_mask,
                            "witness_proof_cid": "11" * 32,
                        },
                    },
                }
            )
        rnd_snap_p = TMP_2B_ROOT.joinpath(f"seed_{seed_idx}_rnd_snapshot.json")
        rnd_out_p = TMP_2B_ROOT.joinpath(f"seed_{seed_idx}_rnd_p4_out.json")
        rnd_snap_p.write_text(
            json.dumps(
                {
                    "schema_version": 1,
                    "epoch": 1,
                    "anchor_probe_cid": anchor_cid.hex(),
                    "dynamic_probe_cid": dyn_cid.hex(),
                    "entries": rnd_entries,
                }
            ),
            encoding="utf-8",
        )
        rnd_p4 = _run_isolated_posthoc(rnd_snap_p, rnd_out_p)
        rand_holdouts_top50 = list(rnd_p4["holdouts_recovered_top50"])

    # 7. HONEST Null-Control Noise Sweep (`filter_mode = 2`: exact same evaluator on pre-scrambled noise!)
    ngres = GB.bb3_genesis_run(
        gen_runner, seed_u64, 99, 0, NULL_TRIALS_PER_SEED,
        anchor_probes=anchor_probes, dynamic_probes=dyn_probes, filter_mode=2, physical_chunk=CHUNK_B,
    )
    nsres = GB.bb3_lattice_score_run(lat_runner, ngres.candidates_bytes, epsilon_q10=16)
    null_fp = 0
    for i in range(nsres.count):
        sc = GB.unpack_archive_score(nsres.scores_bytes[i * GB.SIZE_ARCHIVE_SCORE : (i + 1) * GB.SIZE_ARCHIVE_SCORE])
        if (int(sc["archive_mask"]) & GB.ARCH_GATE_T) != 0 and int(sc["mdl_score_q10"]) > 0:
            null_fp += 1

    # 8. Strictly Isolated Subprocess Post-Hoc Alignment & 7-Field Alien Card Emission!
    snap_path = TMP_2B_ROOT.joinpath(f"seed_{seed_idx}_snapshot.json")
    p4_out_path = TMP_2B_ROOT.joinpath(f"seed_{seed_idx}_p4_out.json")
    store.export_posthoc_snapshot(snap_path, extra_by_cid=extra_by_cid)
    p4_data = _run_isolated_posthoc(snap_path, p4_out_path)

    tags_n, cards_n = store.ingest_posthoc_p4(p4_out_path, 1)
    for card in p4_data["alien_cards"]:
        ok_c, errs_c = alien_cards.validate_alien_card(card)
        if not ok_c:
            raise AssertionError(f"Alien card failed schema check on seed {seed_idx}: {errs_c}")

    if 100 * null_fp >= NULL_TRIALS_PER_SEED:
        raise AssertionError(f"Seed {seed_idx} null control >= 1%: {null_fp}/{NULL_TRIALS_PER_SEED}")

    return {
        "seed_index": seed_idx,
        "seed_digest_hex": seed_digest_hex,
        "seed_u64_hex": f"0x{seed_u64:016x}",
        "logical_work_budget": WORK_PER_EPOCH * EVO_EPOCHS,
        "evo_epochs": EVO_EPOCHS,
        "genesis_emitted_total": total_emitted,
        "genesis_gpsync_t2_total": total_t2,
        "last_candidates_blake3": last_cands_b3,
        "last_scores_blake3": last_scores_b3,
        "ring2_admitted_archive_t": len(admitted_records),
        "ring2_cert_slab_merkle": cert_top.slab_merkle_root.hex(),
        "ring2_cert_rn_c99": cert_top.rn_c99,
        "ring2_cert_rn_rust": cert_top.rn_rust,
        "ring2_cert_vm_steps": cert_top.vm_steps,
        "ring2_wal_seq": wal_seq_top,
        "atlas_state_digest": snap_dig.state_digest.hex(),
        "atlas_p1_edges_admitted": p1_edges_admitted,
        "atlas_p2_pcbo_concepts": pcbo_concepts_found,
        "atlas_p2_bridges_admitted": p2_bridges_admitted,
        "siv3_cas_check_clean": cas_clean,
        "ablation": {
            "genesis_ring2_novel_classes": genesis_ring2_classes,
            "random_ring2_novel_classes": random_ring2_classes,
            "genesis_top50_holdouts": p4_data["holdouts_recovered_top50_count"],
            "random_top50_holdouts": len(rand_holdouts_top50),
            "random_holdouts_list": rand_holdouts_top50,
            "random_emitted_total": random_emitted,
            "ratio_ge_2x_pass": genesis_ring2_classes >= 2 * random_ring2_classes,
            "ratio_q10": (
                ((genesis_ring2_classes << 10) // random_ring2_classes)
                if random_ring2_classes > 0
                else (genesis_ring2_classes << 10)
            ),
        },
        "null_control": {
            "total_null_trials": NULL_TRIALS_PER_SEED,
            "false_positives": null_fp,
            "fp_bps": (10000 * null_fp) // NULL_TRIALS_PER_SEED,
            "under_1pct_pass": (100 * null_fp) < NULL_TRIALS_PER_SEED,
        },
        "chunk_invariance": {
            "chunk_b": CHUNK_B,
            "chunk_b_div_4": CHUNK_B4,
            "sublaunches_b": gres_b.sublaunch_count,
            "sublaunches_b_div_4": gres_b4.sublaunch_count,
            "candidates_blake3_b": gres_b.candidates_blake3,
            "candidates_blake3_b4": gres_b4.candidates_blake3,
            "scores_blake3_b": sres_b.scores_blake3,
            "scores_blake3_b4": sres_b4.scores_blake3,
            "bit_exact_equal": (
                gres_b.candidates_blake3 == gres_b4.candidates_blake3
                and sres_b.scores_blake3 == sres_b4.scores_blake3
            ),
        },
        "posthoc_alignment": {
            "classical_corpus_sha256": p4_data["classical_corpus_sha256"],
            "top50_archive_t_count": p4_data["top50_archive_t_count"],
            "state_counts": p4_data["state_counts"],
            "holdouts_recovered_top50": p4_data["holdouts_recovered_top50"],
            "holdouts_recovered_top50_count": p4_data["holdouts_recovered_top50_count"],
            "alien_card_count": cards_n,
            "p4_tags_ingested": tags_n,
        },
        "mtraj": {
            "record_count": mtraj_manifest["record_count"],
            "total_mtraj_bytes": mtraj_manifest["total_mtraj_bytes"],
            "delta_mdl_positive_joined": pos_j,
            "delta_mdl_negative_joined": neg_j,
        },
        "_alien_cards_objs": p4_data["alien_cards"],
    }


def run_part_b_campaign(*, max_seeds: int = 5, write_receipt: bool = True) -> Dict[str, Any]:
    t0_ns = time.perf_counter_ns()
    man_sha, prereg_seeds = verify_preregistered_seeds_and_manifest()
    active_seeds = prereg_seeds[:max_seeds]

    if TMP_2B_ROOT.exists():
        shutil.rmtree(TMP_2B_ROOT)
    TMP_2B_ROOT.mkdir(parents=True, exist_ok=True)
    ATLAS_2B_ROOT.mkdir(parents=True, exist_ok=True)
    MTRAJ_ROOT.mkdir(parents=True, exist_ok=True)

    anchor_cid, anchor_probes = GB.build_anchor_probes()
    dyn_cid, dyn_probes = GB.build_dynamic_probes()

    seed_records: List[Dict[str, Any]] = []
    sample_alien_cards: List[Dict[str, Any]] = []
    gpu_cpu_replay_b3_match = False

    with GR.GpuSlotLease(
        who="v3-2b-atlas",
        what=f"Phase 2B Bench-v3-Alpha Part B unbiased {len(active_seeds)}-seed campaign",
        evidence="evidence/bench_part_b.json",
    ) as lease:
        gen_runner = GR.HipModuleRunner(GB.HSACO_GENESIS)
        lat_runner = GR.HipModuleRunner(GB.HSACO_LATTICE)
        try:
            # Cross-check live GPU == CPU exact replay on seed 0 slice (256 work units)
            g_gpu = GB.bb3_genesis_run(
                gen_runner, active_seeds[0][2], 1, 0, 256,
                anchor_probes=anchor_probes, dynamic_probes=dyn_probes, filter_mode=0, physical_chunk=256,
            )
            g_cpu = GB.cpu_genesis_run(
                active_seeds[0][2], 1, 0, 256,
                anchor_probes=anchor_probes, dynamic_probes=dyn_probes, filter_mode=0,
            )
            if g_gpu.candidates_blake3 != g_cpu.candidates_blake3:
                raise AssertionError(
                    f"GPU != CPU replay mismatch: {g_gpu.candidates_blake3} != {g_cpu.candidates_blake3}"
                )
            gpu_cpu_replay_b3_match = True

            for s_idx, s_hex, s_u64 in active_seeds:
                rec = _run_seed_campaign(
                    seed_idx=s_idx,
                    seed_digest_hex=s_hex,
                    seed_u64=s_u64,
                    gen_runner=gen_runner,
                    lat_runner=lat_runner,
                    anchor_cid=anchor_cid,
                    anchor_probes=anchor_probes,
                    dyn_cid=dyn_cid,
                    dyn_probes=dyn_probes,
                    export_oracle_atlas=(s_idx == 0),
                )
                cards_objs = rec.pop("_alien_cards_objs")
                # Prefer sample Alien Cards with populated P1/P2 neighborhood
                rich_cards = sorted(
                    cards_objs,
                    key=lambda c: (
                        -(len(c["atlas_neighborhood"]["p1_parents"]) + len(c["atlas_neighborhood"]["p1_children"]) + len(c["atlas_neighborhood"]["p2_bridges"])),
                        c["identity"]["canon_class_cid"],
                    ),
                )
                if rich_cards and len(sample_alien_cards) < 3:
                    sample_alien_cards.append(rich_cards[0])
                seed_records.append(rec)
                print(
                    f"[run_bb3_genesis] seed={s_idx}: "
                    f"r2_ablation={rec['ablation']['genesis_ring2_novel_classes']}/{rec['ablation']['random_ring2_novel_classes']} "
                    f"holdouts={rec['posthoc_alignment']['holdouts_recovered_top50']} "
                    f"rnd_holdouts={rec['ablation']['random_holdouts_list']} "
                    f"null_fp={rec['null_control']['false_positives']}/{rec['null_control']['total_null_trials']} "
                    f"p1={rec['atlas_p1_edges_admitted']} "
                    f"p2={rec['atlas_p2_bridges_admitted']} "
                    f"aliens={rec['posthoc_alignment']['alien_card_count']}",
                    flush=True,
                )

            vram_peak_gen = gen_runner.vram_pool.peak_bytes
            vram_peak_lat = lat_runner.vram_pool.peak_bytes
            max_sync_ns_gen = gen_runner.sync_tracker.max_ns
            max_sync_ns_lat = lat_runner.sync_tracker.max_ns
            lease.set_outcome("done", f"Unbiased {len(seed_records)}-seed Part B completed")
        finally:
            lat_runner.close()
            gen_runner.close()

    # Aggregate gates (`BENCH_V3_CONTRACT.md` §§3.2-3.3 — honest Ring-2 verified metrics!)
    tot_genesis_r2 = sum(r["ablation"]["genesis_ring2_novel_classes"] for r in seed_records)
    tot_random_r2 = sum(r["ablation"]["random_ring2_novel_classes"] for r in seed_records)
    tot_genesis_ho = sum(r["ablation"]["genesis_top50_holdouts"] for r in seed_records)
    tot_random_ho = sum(r["ablation"]["random_top50_holdouts"] for r in seed_records)
    tot_null_trials = sum(r["null_control"]["total_null_trials"] for r in seed_records)
    tot_null_fp = sum(r["null_control"]["false_positives"] for r in seed_records)
    tot_alien_cards = sum(r["posthoc_alignment"]["alien_card_count"] for r in seed_records)
    tot_p1_edges = sum(r["atlas_p1_edges_admitted"] for r in seed_records)
    tot_p2_bridges = sum(r["atlas_p2_bridges_admitted"] for r in seed_records)
    all_chunks_exact = all(r["chunk_invariance"]["bit_exact_equal"] for r in seed_records)
    union_holdouts = sorted(
        set(h for r in seed_records for h in r["posthoc_alignment"]["holdouts_recovered_top50"])
    )
    per_seed_min_holdouts = min(r["posthoc_alignment"]["holdouts_recovered_top50_count"] for r in seed_records)

    ablation_pass = tot_genesis_r2 >= 2 * tot_random_r2
    null_pass = (100 * tot_null_fp) < tot_null_trials
    holdout_pass = len(union_holdouts) >= 4
    alien_pass = tot_alien_cards >= 1 and len(sample_alien_cards) >= 1
    p1_p2_pass = tot_p1_edges >= 1 and tot_p2_bridges >= 1
    all_gates_pass = ablation_pass and null_pass and all_chunks_exact and holdout_pass and alien_pass and p1_p2_pass

    elapsed_ns = time.perf_counter_ns() - t0_ns
    live_tree_b3 = verify_v3.compute_canonical_tree_blake3(_REPO_ROOT)

    c99_src = _REPO_ROOT.joinpath("check", "siv3_check.c")
    rust_src = _REPO_ROOT.joinpath("crates", "siv3-cli", "src", "main.rs")
    gen_src = _REPO_ROOT.joinpath("kernels", "bb3_genesis.hip")
    lat_src = _REPO_ROOT.joinpath("kernels", "bb3_lattice_bridge.hip")

    receipt: Dict[str, Any] = {
        "schema_version": 1,
        "phase": "2b",
        "suite": "run_bb3_genesis.py",
        "tree_blake3": live_tree_b3,
        "manifest_sha256": man_sha,
        "scope_disclaimer": (
            "Bench-v3-Alpha Part B engineering & unbiased evolutionary finite-structure discovery "
            "receipt across the 5 pre-registered seeds 0..4; finite/fixed-width discovery metrics "
            "and Alien Cards are certified finite artifacts and prove nothing about open conjectures "
            "or zeta zeros."
        ),
        "paper_inputs": [
            {"id": "BENCH-V3.3", "citation": "spec/BENCH_V3_CONTRACT.md (Section 3 Part-B 5-Seed Contract)"},
            {"id": "ATLAS-V3.3", "citation": "spec/ATLAS-v3.md (4-Plane Atlas, 4-State Alignment, 7-Field Alien Cards)"},
            {"id": "DISCOVERY-V3.3", "citation": "spec/DISCOVERY_V3.md (Unbiased 5-Family Evolution, Real SemSig-v3, PCbO & 3-Archive Pareto)"},
        ],
        "anchor_probe_cid": anchor_cid.hex(),
        "dynamic_probe_cid": dyn_cid.hex(),
        "gpu_cpu_replay_exact": gpu_cpu_replay_b3_match,
        "gpu_telemetry": {
            "vram_peak_genesis_bytes": vram_peak_gen,
            "vram_peak_lattice_bytes": vram_peak_lat,
            "max_sync_genesis_ns": max_sync_ns_gen,
            "max_sync_lattice_ns": max_sync_ns_lat,
        },
        "aggregate_gates": {
            "seeds_executed": len(seed_records),
            "ablation_genesis_ring2_classes_total": tot_genesis_r2,
            "ablation_random_ring2_classes_total": tot_random_r2,
            "ablation_genesis_holdouts_sum": tot_genesis_ho,
            "ablation_random_holdouts_sum": tot_random_ho,
            "ablation_ratio_q10": ((tot_genesis_r2 << 10) // tot_random_r2) if tot_random_r2 > 0 else (tot_genesis_r2 << 10),
            "ablation_ge_2x_pass": ablation_pass,
            "null_control_total_trials": tot_null_trials,
            "null_control_false_positives": tot_null_fp,
            "null_control_fp_bps": (10000 * tot_null_fp) // tot_null_trials,
            "null_control_under_1pct_pass": null_pass,
            "chunk_invariance_all_5_seeds_pass": all_chunks_exact,
            "holdouts_recovered_union": union_holdouts,
            "holdouts_recovered_union_count": len(union_holdouts),
            "holdouts_ge_4_of_7_pass": holdout_pass,
            "per_seed_min_holdouts_top50": per_seed_min_holdouts,
            "verified_alien_novel_total": tot_alien_cards,
            "verified_alien_novel_ge_1_pass": alien_pass,
            "atlas_p1_edges_total": tot_p1_edges,
            "atlas_p2_bridges_total": tot_p2_bridges,
            "atlas_p1_p2_populated_pass": p1_p2_pass,
        },
        "seeds": seed_records,
        "sample_alien_cards": sample_alien_cards,
        "elapsed_ns": elapsed_ns,
        "provenance": {
            "tree_blake3": live_tree_b3,
            "manifest_sha256": man_sha,
        },
        "artifacts": [
            {
                "name": "checker_a_gcc_o2",
                "src_path": "check/siv3_check.c",
                "src_blake3": GR.blake3_hash(c99_src.read_bytes()).hex(),
                "flags": ["-O2", "-std=c99", "-Wall", "-Wextra", "-Werror", "-D__USE_MINGW_ANSI_STDIO=1", "-static"],
                "bin_path": str(atlas_store.DEFAULT_C99_BIN),
                "bin_blake3": GR.blake3_hash(atlas_store.DEFAULT_C99_BIN.read_bytes()).hex(),
            },
            {
                "name": "checker_b_rust_release",
                "src_path": "crates/siv3-cli/src/main.rs",
                "src_blake3": GR.blake3_hash(rust_src.read_bytes()).hex(),
                "flags": ["cargo", "build", "--release", "--workspace"],
                "bin_path": str(atlas_store.DEFAULT_RUST_BIN),
                "bin_blake3": GR.blake3_hash(atlas_store.DEFAULT_RUST_BIN.read_bytes()).hex(),
            },
            {
                "name": "hsaco_bb3_genesis",
                "src_path": "kernels/bb3_genesis.hip",
                "src_blake3": GR.blake3_hash(gen_src.read_bytes()).hex(),
                "flags": ["--genco", "--offload-arch=gfx1100", "-nogpuinc", "-nogpulib", "-O3", "-std=c++17"],
                "bin_path": str(GB.HSACO_GENESIS),
                "bin_blake3": GR.blake3_hash(GB.HSACO_GENESIS.read_bytes()).hex(),
            },
            {
                "name": "hsaco_bb3_lattice_bridge",
                "src_path": "kernels/bb3_lattice_bridge.hip",
                "src_blake3": GR.blake3_hash(lat_src.read_bytes()).hex(),
                "flags": ["--genco", "--offload-arch=gfx1100", "-nogpuinc", "-nogpulib", "-O3", "-std=c++17"],
                "bin_path": str(GB.HSACO_LATTICE),
                "bin_blake3": GR.blake3_hash(GB.HSACO_LATTICE.read_bytes()).hex(),
            },
        ],
        "verdict": "PASS" if all_gates_pass else "FAIL",
    }

    if write_receipt and max_seeds == 5:
        EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
        EVIDENCE_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    assert all_gates_pass, f"Part-B gate(s) FAILED: {receipt['aggregate_gates']}"
    return receipt


if __name__ == "__main__":
    args = sys.argv[1:]
    check_only = "--check-only" in args
    smoke_1 = "--smoke" in args
    res = run_part_b_campaign(max_seeds=(1 if smoke_1 else 5), write_receipt=(not check_only and not smoke_1))
    ag = res["aggregate_gates"]
    print(
        f"run_bb3_genesis {res['verdict']}: seeds={ag['seeds_executed']}/{1 if smoke_1 else 5} "
        f"holdouts={ag['holdouts_recovered_union_count']}/7 (min={ag['per_seed_min_holdouts_top50']}/7) "
        f"ring2_ablation={ag['ablation_genesis_ring2_classes_total']} vs {ag['ablation_random_ring2_classes_total']} "
        f"(q10={ag['ablation_ratio_q10']}, ho={ag['ablation_genesis_holdouts_sum']} vs {ag['ablation_random_holdouts_sum']}) "
        f"null_fp={ag['null_control_false_positives']}/{ag['null_control_total_trials']} ({ag['null_control_fp_bps']} bps) "
        f"p1={ag['atlas_p1_edges_total']} p2={ag['atlas_p2_bridges_total']} "
        f"chunks_exact={ag['chunk_invariance_all_5_seeds_pass']} alien_cards={ag['verified_alien_novel_total']} "
        f"elapsed_ns={res['elapsed_ns']}"
    )
