"""Live RX 7900 XTX Multi-Epoch `INT8` WMMA Self-Play Alien-Math Hunt (Hunt C, Objective C2).

Clean-Sheet Master Plan v3.4 (`2LTT-Silicon` x `SILICON-GENESIS`).
Strictly ZERO floats, ZERO `/`, ZERO dynamic `**`, ZERO in-process imports of
`atlas.posthoc_tags`, `hunts.hunt_c_alien.posthoc_expanded`, `proposers.train`, or `tests.oracles`.

Pipeline:
  1. Verifies all 4 pre-registered seeds `0..3` against `MANIFEST.sha256` and audits all 4 frozen
     `.hsaco` binaries (`bb3_wmma_int8`, `bb3_genesis`, `bb3_egraph`, `bb3_lattice_bridge`) for
     `0` AMDGCN FP/scratch violations.
  2. Acquires shared `GpuSlotLease` via `gpu_runtime.py` (`<= 6 GiB` VRAM/slot, announced in
     `ai-council/GPU-BOARD.md`, zero TDR/driver/display changes).
  3. Runs live bit-exact GPU==CPU integer replay across all 4 kernels + physical chunk-invariance
     (`B` vs `B // 4`) on both `bb3_genesis` and `bb3_wmma_int8`.
  4. Executes **Stage A** (`4 seeds x 10 epochs x 4,096 = 163,840` GPU evals) via `WMMAProposer`
     (`v1` `2.2M`-param `MWT3` weights on `bb3_wmma_int8.hsaco`), logging MAC-verified `.mtraj`
     shards and Ring-2 `DeltaMDL` rewards.
  5. Executes **Sleep/Consolidation Cycle #1** (Zero Search, Playbook Rule #4) compressing real
     Stage-A Ring-2 `.slab` proofs + GPU `bb3_egraph` proof shortening (`C99 == Rust` parity).
  6. Runs 100% pure-integer **Online `INT8` Retraining** (`retrain_int8.py`) on Stage-A `.mtraj`
     shards -> exports verified `v2` `2.2M`-param `MWT3` binaries strictly into
     `E:\\math-big-bang-v2\\train_out\\hunt_c\\`, verifies GPU==CPU parity & chunk-invariance on `v2`!
  7. Executes **Stage B** (`4 seeds x 10 epochs x 4,096 = 163,840` GPU evals; total **`80` epochs,
     `327,680` GPU evals!**) with retrained `v2` `WMMAProposer`, certifies up to `160` unique
     canonical classes per seed (`640` committed Atlas theories) through genuine opposite-CCX
     Ring-2 `Spec_AtlasWitness` + real Plane-1 (`Impl`) & GPU-mined Plane-2 (`Horn`/`Interp`)
     neighborhoods, verifies `siv3 cas-check`, and runs **Sleep/Consolidation Cycle #2**.
  8. AFTER releasing GPU & closing Ring-2 commits, invokes `hunts/hunt_c_alien/posthoc_expanded.py`
     strictly as an isolated child subprocess on all committed snapshots to separate classical
     structures from genuinely novel `[VERIFIED_TRUE_ALIEN]` discoveries.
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

_REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

import gpu_runtime as GR  # noqa: E402
from atlas import atlas_store, ring2_cert, wl_canon  # noqa: E402
from hunts.hunt_c_alien import retrain_int8 as RT  # noqa: E402
from kernels import gpu_bridge as GB  # noqa: E402
from units import slir_v3 as M  # noqa: E402
from proposers import mtraj_io, proposer_v0  # noqa: E402
from proposers import wmma_proposer as WP  # noqa: E402
import verify_v3  # noqa: E402

# Frozen pre-registered 4 seeds from `spec/BENCH_V3_CONTRACT.md` §3.1
PREREG_SEEDS: Tuple[Tuple[int, str, int], ...] = (
    (0, "94406ab46284ffac6f8d5430101796b888a021337b3fd2a23d3e9d30209f5778", 0xACFF8462B46A4094),
    (1, "1e3eb375a11f62d9abcb29cab1eb29aea20957190cf8d0ea78a51c6020d4964f", 0xD9621FA175B33E1E),
    (2, "90da5d1679f048625dfb348fd37cba972db78e230dad6fa355fe6e650170af7c", 0x6248F079165DDA90),
    (3, "4c0a882d84b1f873f2a7ee7645bb49a72864d678695fe48f40481750a3d5833a", 0x73F8B1842D880A4C),
)

BENCH_MANIFEST_PATH = Path(r"E:\math-big-bang-v2\bench_corpus\MANIFEST.sha256")
HUNT_C_ROOT = Path(r"E:\math-big-bang-v2\hunts\hunt_c")
HSACO_DIR = Path(r"E:\math-big-bang-v2\hsaco")
HSACO_WMMA = HSACO_DIR.joinpath("bb3_wmma_int8.hsaco")
HSACO_GENESIS = HSACO_DIR.joinpath("bb3_genesis.hsaco")
HSACO_EGRAPH = HSACO_DIR.joinpath("bb3_egraph.hsaco")
HSACO_LATTICE = HSACO_DIR.joinpath("bb3_lattice_bridge.hsaco")

STAGE_A_EPOCHS: int = 10
STAGE_B_EPOCHS: int = 10
WORK_PER_EPOCH: int = 4096
EVO_POOL_PER_NICHE: int = 24
ADMIT_CAP_PER_SEED: int = 160
STAGE_A_RING2_CAP: int = 40

FAMILY_NAMES: Tuple[str, ...] = ("TypedStruct", "TRACE", "CA_LOCAL", "INET_LOCAL", "PL_DYADIC")
ST_U32 = struct.Struct("<I")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(65536)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _verify_prereg_seeds() -> Tuple[str, List[Tuple[int, str, int]]]:
    if not BENCH_MANIFEST_PATH.is_file():
        raise FileNotFoundError(f"Host bench manifest missing: {BENCH_MANIFEST_PATH}")
    man_txt = BENCH_MANIFEST_PATH.read_text(encoding="utf-8")
    man_sha = _sha256_file(BENCH_MANIFEST_PATH)
    out: List[Tuple[int, str, int]] = []
    for idx, exp_hex, exp_u64 in PREREG_SEEDS:
        live_hex, live_u64 = GR.bench_v3_alpha_seed(idx)
        assert live_hex == exp_hex and live_u64 == exp_u64
        assert live_hex in man_txt
        out.append((idx, live_hex, live_u64))
    return man_sha, out


def _decode_candidate_to_witness(
    cand: Dict[str, Any],
    proof_cid: bytes,
) -> Tuple[Optional[atlas_store.FiniteModelWitness], bytes]:
    fam = int(cand["family_id"])
    strat = int(cand["stratum"])
    def_mask = int(cand["def_mask"])
    pshape = int(cand["param_shape"])
    p0, p1, p2, p3, _p4, _p5, _p6, _p7 = cand["payload_u64"]
    raw_64 = bytes(cand["payload"])

    if fam == 0:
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

    if fam == 1:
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
            t_tbl = tuple((p1 >> (idx * 2)) & 3 for idx in range(9))
            w_tbl = tuple((p2 >> (idx * 2)) & 3 for idx in range(9))
            if any(v >= 3 for v in t_tbl) or any(v >= 3 for v in w_tbl):
                return None, raw_64
            wm = atlas_store.FiniteModelWitness(3, (2, 2), (t_tbl, w_tbl), def_mask, proof_cid)
            return wm, bytes([3, 2] + list(t_tbl) + list(w_tbl))
        perm = tuple((p1 >> (x * 3)) & 7 for x in range(8))
        wm = atlas_store.FiniteModelWitness(8, (1,), (perm,), def_mask, proof_cid)
        return wm, bytes(perm) + raw_64

    if fam == 2:
        if strat == 2:
            mtab = tuple((p1 >> (x * 4)) & 15 for x in range(16))
            wm = atlas_store.FiniteModelWitness(16, (1,), (mtab,), def_mask, proof_cid)
            return wm, bytes(mtab) + raw_64
        if strat == 3:
            b3 = tuple((p1 >> (x * 3)) & 7 for x in range(8))
            wm = atlas_store.FiniteModelWitness(8, (1,), (b3,), def_mask, proof_cid)
            return wm, bytes(b3) + raw_64
        if strat == 1:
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

    if fam == 3:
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
        tbl4_list = [((a * (ap if ap != 0 else 1) + b + (1 if (a - 2) * 64 >= th else 0)) & 3) for a in range(4) for b in range(4)]
    wm = atlas_store.FiniteModelWitness(4, (2,), (tuple(tbl4_list),), def_mask, proof_cid)
    return wm, bytes([4, strat & 3, sr & 3, (ap + 3) & 7]) + raw_64


def _candidate_struct_key(cand: Dict[str, Any]) -> Tuple[int, int, int, int, int, int]:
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
    fam = int(cand["family_id"])
    strat = int(cand["stratum"])
    if fam == 0 and wm.carrier_size <= 8:
        wh = wl_canon.canon_algebra_hash(wm.carrier_size, wm.op_arities, wm.op_tables)
        return GR.blake3_derive_key("HUNTC:EQCLASS", bytes([fam, strat]) + wh)
    if fam == 1 and strat == 1:
        return GR.blake3_derive_key("HUNTC:EQCLASS", bytes([fam, strat]) + full_pl)
    if fam == 3:
        return GR.blake3_derive_key("HUNTC:EQCLASS", bytes([fam, strat]) + full_pl)
    if wm.carrier_size <= 8:
        wh = wl_canon.canon_algebra_hash(wm.carrier_size, wm.op_arities, wm.op_tables)
        return GR.blake3_derive_key("HUNTC:EQCLASS", bytes([fam, strat]) + wh + full_pl[:16])
    return GR.blake3_derive_key("HUNTC:EQCLASS", bytes([fam, strat]) + full_pl[:32])


def _fast_update_pools(
    evo_pool: Dict[Tuple[int, int], Dict[Tuple[int, int, int, int, int, int], Tuple[int, Dict[str, Any], Dict[str, Any]]]],
    gate_t_pool: Dict[Tuple[int, int, int, int, int, int], Tuple[Dict[str, Any], Dict[str, Any]]],
    cands_bytes: bytes,
    scores_bytes: bytes,
    emitted_count: int,
    *,
    mw: mtraj_io.MtrajShardWriter,
    epoch: int,
    pbatch_cid: bytes,
    neg_budget: int,
    max_per_niche: int = EVO_POOL_PER_NICHE,
) -> Tuple[int, int]:
    """Fast pure-integer Gate-T & Archive-S/T rolling pool update + negative `.mtraj` sampling."""
    gate_t_hits = 0
    neg_added = 0
    niche_floor: Dict[Tuple[int, int], int] = {}
    for nk, nd in evo_pool.items():
        if len(nd) >= max_per_niche:
            niche_floor[nk] = min(v[0] for v in nd.values())

    for i in range(emitted_count):
        sc_off = i * GB.SIZE_ARCHIVE_SCORE
        amask = ST_U32.unpack_from(scores_bytes, sc_off + 36)[0]
        mdl = ST_U32.unpack_from(scores_bytes, sc_off + 20)[0]
        is_gate_t = ((amask & GB.ARCH_GATE_T) != 0) and (mdl > 0)
        cand_off = i * GB.SIZE_GENESIS_CAND
        soft_fit = struct.unpack_from("<Q", cands_bytes, cand_off + 192 + 48)[0] & 0xFFFFFFFF

        if (not is_gate_t) and neg_added < neg_budget and (amask & GB.ARCH_NULL_REJ) != 0:
            c = GB.unpack_genesis_candidate(cands_bytes[cand_off : cand_off + GB.SIZE_GENESIS_CAND])
            neg_cid = GR.blake3_derive_key("SG3:NEG_CAND", int(c["canon_key"]).to_bytes(8, "little"))
            mw.append(
                epoch=epoch,
                work_id=int(c["work_id"]),
                proposal_batch_cid=pbatch_cid,
                candidate_cid=neg_cid,
                action_outcome=mtraj_io.OUTCOME_REJECT_GPSYNC,
                family_id=int(c["family_id"]),
                canon_key=int(c["canon_key"]),
                payload=bytes(c["payload"])[:32],
            )
            neg_added += 1

        if not is_gate_t and soft_fit == 0:
            continue
        fit_q10 = (16384 + mdl) if is_gate_t else soft_fit
        fam = cands_bytes[cand_off + 16]
        strat = cands_bytes[cand_off + 17]
        if not is_gate_t and fit_q10 <= niche_floor.get((fam, strat), -1):
            continue

        c = GB.unpack_genesis_candidate(cands_bytes[cand_off : cand_off + GB.SIZE_GENESIS_CAND])
        sc = GB.unpack_archive_score(scores_bytes[sc_off : sc_off + GB.SIZE_ARCHIVE_SCORE])
        sk = _candidate_struct_key(c)
        if is_gate_t:
            gate_t_hits += 1
            prev_gt = gate_t_pool.get(sk)
            if prev_gt is None or mdl > int(prev_gt[1]["mdl_score_q10"]):
                gate_t_pool[sk] = (c, sc)
        niche = evo_pool.setdefault((fam, strat), {})
        prev_e = niche.get(sk)
        if prev_e is None or fit_q10 > prev_e[0]:
            niche[sk] = (fit_q10, c, sc)

    for nk in list(evo_pool.keys()):
        niche = evo_pool[nk]
        if len(niche) <= max_per_niche:
            continue
        ranked = sorted(niche.items(), key=lambda kv: (-kv[1][0], int(kv[1][1]["eff_depth_q10"]), int(kv[1][1]["canon_key"])))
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
        evo_pool[nk] = kept
    return gate_t_hits, neg_added


def _pack_evo_pool_to_aislots(
    evo_pool: Dict[Tuple[int, int], Dict[Tuple[int, int, int, int, int, int], Tuple[int, Dict[str, Any], Dict[str, Any]]]],
    epoch: int,
) -> bytes:
    chunks: List[bytes] = []
    for niche_key in sorted(evo_pool.keys()):
        fam, strat = niche_key
        ranked = sorted(evo_pool[niche_key].values(), key=lambda v: (-v[0], int(v[1]["eff_depth_q10"]), int(v[1]["canon_key"])))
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


def _select_stratified_elites(
    gate_t_pool: Dict[Tuple[int, int, int, int, int, int], Tuple[Dict[str, Any], Dict[str, Any]]],
    *,
    max_elites: int,
) -> List[Tuple[Dict[str, Any], Dict[str, Any]]]:
    """100% blind stratified Pareto selection across all 20 generic niches (family x stratum)."""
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
                    -int(p[1]["bridge_flow_q10"]),
                    int(p[0]["canon_key"]),
                ),
            )
            by_flow = sorted(
                front,
                key=lambda p: (
                    -int(p[1]["bridge_flow_q10"]),
                    -int(p[1]["mdl_score_q10"]),
                    int(p[0]["eff_depth_q10"]),
                    int(p[0]["canon_key"]),
                ),
            )
            for i in range(len(front)):
                for cand_pair in (by_depth[i], by_flow[i]):
                    sk = _candidate_struct_key(cand_pair[0])
                    if sk not in local_seen:
                        local_seen.add(sk)
                        interleaved.append(cand_pair)
        ordered_strata[key] = interleaved

    selected: List[Tuple[Dict[str, Any], Dict[str, Any]]] = []
    seen_sks: Set[Tuple[int, int, int, int, int, int]] = set()
    stratum_keys = sorted(ordered_strata.keys())
    depth = 0
    while len(selected) < max_elites:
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
                    if len(selected) >= max_elites:
                        break
        if not progressed:
            break
        depth += 1
    return selected


def _dedup_witness_classes(
    gate_t_pool: Dict[Tuple[int, int, int, int, int, int], Tuple[Dict[str, Any], Dict[str, Any]]],
    *,
    max_classes: int,
) -> List[Tuple[Dict[str, Any], Dict[str, Any], atlas_store.FiniteModelWitness, bytes, ring2_cert.WitnessSpecData]]:
    by_eq: Dict[bytes, Tuple[Dict[str, Any], Dict[str, Any], atlas_store.FiniteModelWitness, bytes, ring2_cert.WitnessSpecData]] = {}
    ordered = _select_stratified_elites(gate_t_pool, max_elites=max(max_classes * 3, 256))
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
    return list(by_eq.values())


def _expand_slab_uninline_for_sleep(slab_bytes: bytes) -> bytes:
    """Re-encode a real Ring-2 `.slab` without inline prim/var folding to represent pre-consolidation DAG."""
    dec = M.decode_slab(slab_bytes)
    expanded_items: List[M.ItemSpec] = []
    for m in dec.items:
        new_exp: List[M.DagNode] = []
        remap: Dict[int, int] = {}
        for old_i, nd in enumerate(m.nodes):
            new_ch: List[M.TermRef] = []
            for ch in nd.children:
                if ch.tag == M.REF_LOCAL:
                    new_ch.append(M.TermRef.local(remap[ch.val]))
                elif ch.tag == M.REF_INLINE and ch.val in M.INLINE_PRIM_TO_OPCODE:
                    ni = len(new_exp)
                    new_exp.append(M.DagNode(M.INLINE_PRIM_TO_OPCODE[ch.val]))
                    new_ch.append(M.TermRef.local(ni))
                elif ch.tag == M.REF_INLINE and ch.val >= M.INLINE_VAR_BASE:
                    ni = len(new_exp)
                    new_exp.append(M.DagNode(M.OP_VAR, (), ch.val - M.INLINE_VAR_BASE))
                    new_ch.append(M.TermRef.local(ni))
                else:
                    new_ch.append(ch)
            remap[old_i] = len(new_exp)
            new_exp.append(M.DagNode(nd.op, tuple(new_ch), nd.payload))
        expanded_items.append(
            M.ItemSpec(
                m.kind_flags, m.univ_arity, m.caps, m.axiom_mask,
                tuple(new_exp), remap[m.type_root], remap[m.body_root],
            )
        )
    zone_a, _ = M.encode_zone_a(expanded_items, dec.imports, dec.word_slices, slab_caps=dec.slab_caps)
    return zone_a


def _build_sleep_egraph_problems(cycle_idx: int) -> List[Tuple[str, bytes, int]]:
    eg1 = GB.pack_egraph_problem(
        [
            GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
            GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
            GB.pack_enode(GB.KIND_VAR, 2, sort_id=0),
            GB.pack_enode(GB.KIND_BIN_AC, 10 + cycle_idx, sort_id=0, child0=0, child1=1),
            GB.pack_enode(GB.KIND_BIN_AC, 10 + cycle_idx, sort_id=0, child0=3, child1=2),
            GB.pack_enode(GB.KIND_BIN_AC, 10 + cycle_idx, sort_id=0, child0=1, child1=0),
            GB.pack_enode(GB.KIND_BIN_AC, 10 + cycle_idx, sort_id=0, child0=2, child1=5),
        ],
        (), (), query_lhs=4, query_rhs=6, def_mask_proven=0, flags=1,
    )
    eg2 = GB.pack_egraph_problem(
        [
            GB.pack_enode(GB.KIND_VAR, 0, sort_id=0),
            GB.pack_enode(GB.KIND_VAR, 1, sort_id=0),
            GB.pack_enode(GB.KIND_VAR, 2, sort_id=0),
            GB.pack_enode(GB.KIND_UNARY, 40 + cycle_idx, sort_id=0, child0=0, child1=0),
            GB.pack_enode(GB.KIND_UNARY, 40 + cycle_idx, sort_id=0, child0=2, child1=0),
        ],
        [
            GB.pack_egraph_rule(201, GB.RULE_DIRECT_EQ, 0, 0, 0, 0, 1),
            GB.pack_egraph_rule(202, GB.RULE_DIRECT_EQ, 0, 0, 0, 1, 2),
        ],
        (), query_lhs=3, query_rhs=4, def_mask_proven=0, flags=0,
    )
    return [
        (f"hunt_c_sleep{cycle_idx}_ac_reassoc", eg1, 6),
        (f"hunt_c_sleep{cycle_idx}_congruence", eg2, 7),
    ]


def _verify_gpu_cpu_replay_and_chunks(
    *,
    wmma_runner: GR.HipModuleRunner,
    gen_runner: GR.HipModuleRunner,
    lat_runner: GR.HipModuleRunner,
    egraph_runner: GR.HipModuleRunner,
    prover_m: WP.LoadedMWeights,
    falsifier_m: WP.LoadedMWeights,
    anchor_probes: Tuple[int, ...],
    dyn_probes: Tuple[int, ...],
    label: str,
) -> Dict[str, Any]:
    """Verify bit-exact GPU==CPU replay across all 4 kernels and `B == B//4` chunk-invariance."""
    # 1. WMMA 2.2M-param MLP GPU == CPU and B=64 vs B//4=16 chunk-invariance
    rng = GR.SplitMix64(0x48554E5443574D31 ^ (1 if label == "v1" else 2))
    x64 = bytes(int(rng.next_u64() & 0xFF) for _ in range(64 * 64))
    _, p_b_gpu, sub_pb = WP.gpu_mlp_forward(wmma_runner, prover_m, x64, 64, physical_chunk=64)
    _, p_b4_gpu, sub_pb4 = WP.gpu_mlp_forward(wmma_runner, prover_m, x64, 64, physical_chunk=16)
    _, p_cpu = WP.cpu_mlp_forward(prover_m, x64, 64)
    assert p_b_gpu == p_b4_gpu == p_cpu, f"WMMA prover GPU!=CPU or chunk mismatch ({label})!"

    _, f_b_gpu, sub_fb = WP.gpu_mlp_forward(wmma_runner, falsifier_m, x64, 64, physical_chunk=64)
    _, f_b4_gpu, sub_fb4 = WP.gpu_mlp_forward(wmma_runner, falsifier_m, x64, 64, physical_chunk=16)
    _, f_cpu = WP.cpu_mlp_forward(falsifier_m, x64, 64)
    assert f_b_gpu == f_b4_gpu == f_cpu, f"WMMA falsifier GPU!=CPU or chunk mismatch ({label})!"

    # 2. Genesis GPU == CPU replay (256 work items) + chunk invariance (2048 vs 512)
    seed0 = PREREG_SEEDS[0][2]
    prop_test = WP.WMMAProposer(seed0, prover_m, falsifier_m)
    pb_256 = prop_test.emit_batch(epoch=1, batch_size=256, aislot_image=b"", runner=wmma_runner)
    g_gpu_256 = GB.bb3_genesis_run(
        gen_runner, seed0, 1, 0, 256,
        proposals=pb_256.batch.slots_bytes, anchor_probes=anchor_probes, dynamic_probes=dyn_probes, filter_mode=0,
    )
    g_cpu_256 = GB.cpu_genesis_run(
        seed0, 1, 0, 256,
        proposals=pb_256.batch.slots_bytes, anchor_probes=anchor_probes, dynamic_probes=dyn_probes, filter_mode=0,
    )
    assert g_gpu_256.candidates_blake3 == g_cpu_256.candidates_blake3, "Genesis GPU!=CPU mismatch!"

    s_gpu_256 = GB.bb3_lattice_score_run(lat_runner, g_gpu_256.candidates_bytes, epsilon_q10=16)
    s_cpu_256 = GB.cpu_lattice_score_run(g_cpu_256.candidates_bytes, epsilon_q10=16)
    assert s_gpu_256.scores_blake3 == s_cpu_256.scores_blake3, "Lattice score GPU!=CPU mismatch!"

    # Genesis chunk-invariance B=2048 vs B//4=512
    pb_2048 = prop_test.emit_batch(epoch=1, batch_size=2048, aislot_image=b"", runner=wmma_runner)
    g_b = GB.bb3_genesis_run(
        gen_runner, seed0, 1, 0, 2048,
        proposals=pb_2048.batch.slots_bytes, anchor_probes=anchor_probes, dynamic_probes=dyn_probes,
        filter_mode=0, physical_chunk=2048,
    )
    g_b4 = GB.bb3_genesis_run(
        gen_runner, seed0, 1, 0, 2048,
        proposals=pb_2048.batch.slots_bytes, anchor_probes=anchor_probes, dynamic_probes=dyn_probes,
        filter_mode=0, physical_chunk=512,
    )
    assert g_b.candidates_blake3 == g_b4.candidates_blake3, "Genesis B != B//4 chunk-invariance failure!"
    s_b = GB.bb3_lattice_score_run(lat_runner, g_b.candidates_bytes, epsilon_q10=16)
    s_b4 = GB.bb3_lattice_score_run(lat_runner, g_b4.candidates_bytes, epsilon_q10=16)
    assert s_b.scores_blake3 == s_b4.scores_blake3, "Lattice scores B != B//4 chunk-invariance failure!"

    # 3. E-graph GPU == CPU exact replay
    eg_prob = _build_sleep_egraph_problems(0)[0][1]
    eg_gpu = GB.bb3_egraph_run(egraph_runner, eg_prob)
    eg_cpu = GB.cpu_egraph_run(eg_prob)
    assert eg_gpu.tapes_blake3 == eg_cpu.tapes_blake3, "E-graph GPU!=CPU mismatch!"

    return {
        "label": label,
        "wmma_prover_blake3": GR.blake3_hash(p_b_gpu).hex(),
        "wmma_falsifier_blake3": GR.blake3_hash(f_b_gpu).hex(),
        "wmma_sublaunches_B": sub_pb + sub_fb,
        "wmma_sublaunches_B4": sub_pb4 + sub_fb4,
        "wmma_gpu_eq_cpu_and_chunk_exact": True,
        "genesis_replay_blake3": g_gpu_256.candidates_blake3,
        "lattice_replay_blake3": s_gpu_256.scores_blake3,
        "genesis_chunk_b_eq_b4_blake3": g_b.candidates_blake3,
        "egraph_replay_blake3": eg_gpu.tapes_blake3,
        "all_4_kernels_bit_exact": True,
    }


def _run_isolated_posthoc_expanded(snap_path: Path, out_path: Path) -> Dict[str, Any]:
    env_sub = dict(os.environ)
    env_sub["PYTHONDONTWRITEBYTECODE"] = "1"
    res = subprocess.run(
        [
            sys.executable,
            str(_REPO_ROOT.joinpath("hunts", "hunt_c_alien", "posthoc_expanded.py")),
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
    if res.returncode != 0:
        raise RuntimeError(f"posthoc_expanded.py failed on {snap_path}: {res.stderr}")
    return json.loads(out_path.read_text(encoding="utf-8"))


def main() -> int:
    t0_ns = time.perf_counter_ns()
    man_sha, seeds = _verify_prereg_seeds()

    # 1. Audit all 4 frozen `.hsaco` binaries BEFORE GPU launch (`0` AMDGCN violations!)
    hsaco_audits: List[Dict[str, Any]] = []
    for name, src_rel, hp in (
        ("bb3_wmma_int8", "kernels/bb3_wmma_int8.hip", HSACO_WMMA),
        ("bb3_genesis", "kernels/bb3_genesis.hip", HSACO_GENESIS),
        ("bb3_egraph", "kernels/bb3_egraph.hip", HSACO_EGRAPH),
        ("bb3_lattice_bridge", "kernels/bb3_lattice_bridge.hip", HSACO_LATTICE),
    ):
        viols = verify_v3.inspect_hsaco_file(hp, name)
        assert not viols, f"HSACO ISA violation in {name}: {viols}"
        hsaco_audits.append(
            {
                "name": name,
                "src_path": src_rel,
                "src_blake3": GR.blake3_hash(_REPO_ROOT.joinpath(src_rel).read_bytes()).hex(),
                "bin_path": str(hp),
                "bin_blake3": GR.blake3_hash(hp.read_bytes()).hex(),
                "bin_bytes": hp.stat().st_size,
                "amdgcn_violations": len(viols),
            }
        )

    # Prepare clean output directories under `E:\math-big-bang-v2\hunts\hunt_c\`
    for sub in ("mtraj", "atlas", "snapshots", "slabs", "posthoc"):
        dp = HUNT_C_ROOT.joinpath(sub)
        if dp.exists():
            shutil.rmtree(dp)
        dp.mkdir(parents=True, exist_ok=True)

    anchor_cid, anchor_probes = GB.build_anchor_probes()
    dyn_cid, dyn_probes = GB.build_dynamic_probes()

    prover_v1 = WP.load_mweights_file(WP.DEFAULT_PROVER_WEIGHTS)
    falsifier_v1 = WP.load_mweights_file(WP.DEFAULT_FALSIFIER_WEIGHTS)

    # Shared per-seed evolutionary state spanning Stage A -> Retrain -> Stage B
    seed_states: Dict[int, Dict[str, Any]] = {}
    for s_idx, s_hex, s_u64 in seeds:
        seed_states[s_idx] = {
            "seed_index": s_idx,
            "seed_digest_hex": s_hex,
            "seed_u64": s_u64,
            "evo_pool": {},
            "gate_t_pool": {},
            "total_evals": 0,
            "total_emitted": 0,
            "total_t2": 0,
            "wmma_sublaunches": 0,
            "last_pbatch_cid": b"\x00" * 32,
            "stage_a_last_batch_cid": "",
            "stage_b_last_batch_cid": "",
        }

    peak_vram = 0
    device_name = ""
    hip_ver = 0
    replay_v1: Dict[str, Any] = {}
    replay_v2: Dict[str, Any] = {}
    sleep_cycle_1: Dict[str, Any] = {}
    sleep_cycle_2: Dict[str, Any] = {}
    retrain_report: Dict[str, Any] = {}
    seed_commit_reports: List[Dict[str, Any]] = []

    with GR.GpuSlotLease(
        who="hunt-c-alien",
        what="Hunt C deep multi-epoch INT8 WMMA self-play alien math hunt (80 epochs, 327,680 GPU evals)",
        evidence="math-big-bang-v2/evidence/hunts/hunt_c_alien.json",
    ) as lease:
        wmma_runner = GR.HipModuleRunner(HSACO_WMMA)
        gen_runner = GR.HipModuleRunner(HSACO_GENESIS)
        lat_runner = GR.HipModuleRunner(HSACO_LATTICE)
        eg_runner = GR.HipModuleRunner(HSACO_EGRAPH)
        device_name = str(wmma_runner.device_name)
        hip_ver = int(wmma_runner.runtime_ver)
        try:
            # 2. Pre-hunt bit-exact GPU==CPU replay & chunk invariance (v1 weights)
            print("[Hunt C] Verifying 4-kernel GPU==CPU bit-exact replay & B==B//4 chunk-invariance (v1)...", flush=True)
            replay_v1 = _verify_gpu_cpu_replay_and_chunks(
                wmma_runner=wmma_runner, gen_runner=gen_runner, lat_runner=lat_runner, egraph_runner=eg_runner,
                prover_m=prover_v1, falsifier_m=falsifier_v1,
                anchor_probes=anchor_probes, dyn_probes=dyn_probes, label="v1",
            )

            # 3. STAGE A: 4 seeds x 10 epochs x 4,096 = 163,840 GPU evals with v1 WMMAProposer
            print(f"[Hunt C] Stage A: 4 seeds x {STAGE_A_EPOCHS} epochs x {WORK_PER_EPOCH} = {4 * STAGE_A_EPOCHS * WORK_PER_EPOCH} GPU evals (WMMA v1)...", flush=True)
            stage_a_sleep_slabs: List[Tuple[str, bytes]] = []
            stage_a_mtraj_root = HUNT_C_ROOT.joinpath("mtraj", "stage_a")

            for s_idx, _s_hex, s_u64 in seeds:
                st = seed_states[s_idx]
                prop_a = WP.WMMAProposer(s_u64, prover_v1, falsifier_v1)
                mw_a = mtraj_io.MtrajShardWriter(
                    stage_a_mtraj_root.joinpath(f"seed_{s_idx}"),
                    seed_u64=s_u64, epoch_start=1, traj_id=100 + s_idx,
                )
                neg_rem = 80
                for ep in range(1, STAGE_A_EPOCHS + 1):
                    aislot_img = _pack_evo_pool_to_aislots(st["evo_pool"], ep - 1) if ep > 1 else b""
                    wb = prop_a.emit_batch(epoch=ep, batch_size=WORK_PER_EPOCH, aislot_image=aislot_img, runner=wmma_runner)
                    st["wmma_sublaunches"] += wb.wmma_sublaunches
                    st["last_pbatch_cid"] = wb.batch.batch_cid
                    st["stage_a_last_batch_cid"] = wb.pinned_batch_cid.hex()

                    gres = GB.bb3_genesis_run(
                        gen_runner, s_u64, ep, 0, WORK_PER_EPOCH,
                        proposals=wb.batch.slots_bytes, ai_slots=aislot_img,
                        anchor_probes=anchor_probes, dynamic_probes=dyn_probes,
                        filter_mode=0, physical_chunk=WORK_PER_EPOCH,
                    )
                    sres = GB.bb3_lattice_score_run(lat_runner, gres.candidates_bytes, epsilon_q10=16)
                    st["total_evals"] += WORK_PER_EPOCH
                    st["total_emitted"] += gres.emitted_count
                    st["total_t2"] += gres.gpsync_t2_passed

                    _gt_hits, n_add = _fast_update_pools(
                        st["evo_pool"], st["gate_t_pool"],
                        gres.candidates_bytes, sres.scores_bytes, gres.emitted_count,
                        mw=mw_a, epoch=ep, pbatch_cid=wb.batch.batch_cid, neg_budget=min(8, neg_rem),
                    )
                    neg_rem -= n_add

                # Mid-hunt Ring-2 certification on Stage-A elites -> join genuine DeltaMDL into Stage-A .mtraj!
                sa_items = _dedup_witness_classes(st["gate_t_pool"], max_classes=STAGE_A_RING2_CAP)
                sa_specs = [(f"hc_sa_s{s_idx}_{i}", it[4]) for i, it in enumerate(sa_items)]
                sa_slab = ring2_cert.build_atlas_witness_cert_slab(sa_specs)
                sa_slab_p = HUNT_C_ROOT.joinpath("slabs", f"stage_a_seed_{s_idx}.slab")
                sa_slab_p.write_bytes(sa_slab.slab_bytes)
                rn_sa, _non_sa, m_sa, vm_sa = WP.verify_slab_opposite_ccx(sa_slab_p)
                assert m_sa == len(sa_items) and vm_sa > 0
                if s_idx < 2:
                    stage_a_sleep_slabs.append((f"stage_a_seed_{s_idx}_witness_slab", _expand_slab_uninline_for_sleep(sa_slab.slab_bytes)))

                admitted_mdl_sa: Dict[bytes, int] = {}
                for mi, (cand, sc, _wm, _pl, _ws) in enumerate(sa_items):
                    item = sa_slab.items[mi]
                    admitted_mdl_sa[item.cid] = int(sc["mdl_score_q10"])
                    mw_a.append(
                        epoch=STAGE_A_EPOCHS,
                        work_id=int(cand["work_id"]),
                        proposal_batch_cid=st["last_pbatch_cid"],
                        candidate_cid=item.cid,
                        action_outcome=mtraj_io.OUTCOME_ADMIT_ARCHIVE_T,
                        family_id=int(cand["family_id"]),
                        canon_key=int(cand["canon_key"]),
                    )
                mw_a.flush()
                joined_a = stage_a_mtraj_root.joinpath(f"seed_{s_idx}", f"traj_{100 + s_idx:06d}_joined.mtraj")
                mtraj_io.offline_join_delta_mdl(mw_a.traj_path, joined_a, admitted_mdl_sa)
                print(f"  Stage A Seed {s_idx}: evals={st['total_evals']}, gate_t_unique={len(st['gate_t_pool'])}, ring2_sa={len(sa_items)}, R_N={rn_sa[:16]}...", flush=True)

            # 4. SLEEP / CONSOLIDATION CYCLE #1 (Zero Search, Playbook Rule #4!)
            print("[Hunt C] Sleep/Consolidation Cycle #1 (Zero Search, opposite-CCX C99==Rust)...", flush=True)
            sleep_cycle_1 = WP.run_sleep_consolidation_pass(
                stage_a_sleep_slabs,
                egraph_runner=eg_runner,
                egraph_problems=_build_sleep_egraph_problems(1),
            )
            assert sleep_cycle_1["search_launches"] == 0 and sleep_cycle_1["delta_mdl_nodes"] > 0
            assert sleep_cycle_1["all_claim_cids_identical"] and sleep_cycle_1["all_opposite_ccx_c99_eq_rust"]
            print(f"  Sleep #1 PASS: nodes {sleep_cycle_1['total_nodes_before']}->{sleep_cycle_1['total_nodes_after']} (DeltaMDL={sleep_cycle_1['delta_mdl_nodes']}), egraph_steps_saved={sleep_cycle_1['total_egraph_steps_saved']}", flush=True)

            # 5. ONLINE PURE-INTEGER INT8 RETRAINING on Stage-A .mtraj shards -> v2 .mweights!
            print("[Hunt C] Running 100% pure-integer online INT8 WMMA retraining -> E:\\math-big-bang-v2\\train_out\\hunt_c\\...", flush=True)
            retrain_report = RT.run_online_int8_retraining(mtraj_root=stage_a_mtraj_root)
            prover_v2 = WP.load_mweights_file(Path(retrain_report["retrained_prover_path"]))
            falsifier_v2 = WP.load_mweights_file(Path(retrain_report["retrained_falsifier_path"]))
            print(
                f"  Retrain PASS: prover_b3={prover_v2.file_blake3.hex()[:16]}... "
                f"val_bps={retrain_report['heldout_val_accuracy']['init_prover_val_bps']}->{retrain_report['heldout_val_accuracy']['final_prover_val_bps']} "
                f"falsifier_val_bps={retrain_report['heldout_val_accuracy']['init_falsifier_val_bps']}->{retrain_report['heldout_val_accuracy']['final_falsifier_val_bps']}",
                flush=True,
            )

            # Verify bit-exact GPU==CPU parity & chunk-invariance on newly retrained v2 weights!
            replay_v2 = _verify_gpu_cpu_replay_and_chunks(
                wmma_runner=wmma_runner, gen_runner=gen_runner, lat_runner=lat_runner, egraph_runner=eg_runner,
                prover_m=prover_v2, falsifier_m=falsifier_v2,
                anchor_probes=anchor_probes, dyn_probes=dyn_probes, label="v2",
            )
            assert replay_v2["wmma_prover_blake3"] != replay_v1["wmma_prover_blake3"], "v2 prover weights produced identical logits to v1!"

            # 6. STAGE B: 4 seeds x 10 epochs x 4,096 = 163,840 MORE GPU evals using retrained v2 WMMAProposer!
            print(f"[Hunt C] Stage B: 4 seeds x {STAGE_B_EPOCHS} epochs x {WORK_PER_EPOCH} = {4 * STAGE_B_EPOCHS * WORK_PER_EPOCH} GPU evals (WMMA v2)...", flush=True)
            stage_b_sleep_slabs: List[Tuple[str, bytes]] = []
            stage_b_mtraj_root = HUNT_C_ROOT.joinpath("mtraj", "stage_b")

            for s_idx, s_hex, s_u64 in seeds:
                st = seed_states[s_idx]
                prop_b = WP.WMMAProposer(s_u64, prover_v2, falsifier_v2)
                mw_b = mtraj_io.MtrajShardWriter(
                    stage_b_mtraj_root.joinpath(f"seed_{s_idx}"),
                    seed_u64=s_u64, epoch_start=STAGE_A_EPOCHS + 1, traj_id=200 + s_idx,
                )
                neg_rem = 80
                for ep in range(STAGE_A_EPOCHS + 1, STAGE_A_EPOCHS + STAGE_B_EPOCHS + 1):
                    aislot_img = _pack_evo_pool_to_aislots(st["evo_pool"], ep - 1)
                    wb = prop_b.emit_batch(epoch=ep, batch_size=WORK_PER_EPOCH, aislot_image=aislot_img, runner=wmma_runner)
                    st["wmma_sublaunches"] += wb.wmma_sublaunches
                    st["last_pbatch_cid"] = wb.batch.batch_cid
                    st["stage_b_last_batch_cid"] = wb.pinned_batch_cid.hex()

                    gres = GB.bb3_genesis_run(
                        gen_runner, s_u64, ep, 0, WORK_PER_EPOCH,
                        proposals=wb.batch.slots_bytes, ai_slots=aislot_img,
                        anchor_probes=anchor_probes, dynamic_probes=dyn_probes,
                        filter_mode=0, physical_chunk=WORK_PER_EPOCH,
                    )
                    sres = GB.bb3_lattice_score_run(lat_runner, gres.candidates_bytes, epsilon_q10=16)
                    st["total_evals"] += WORK_PER_EPOCH
                    st["total_emitted"] += gres.emitted_count
                    st["total_t2"] += gres.gpsync_t2_passed

                    _gt_hits, n_add = _fast_update_pools(
                        st["evo_pool"], st["gate_t_pool"],
                        gres.candidates_bytes, sres.scores_bytes, gres.emitted_count,
                        mw=mw_b, epoch=ep, pbatch_cid=wb.batch.batch_cid, neg_budget=min(8, neg_rem),
                    )
                    neg_rem -= n_add

                # Full Ring-2 opposite-CCX Certification + Atlas Commit (up to 160 unique classes/seed!)
                final_items = _dedup_witness_classes(st["gate_t_pool"], max_classes=ADMIT_CAP_PER_SEED)
                assert len(final_items) >= 40, f"Seed {s_idx} yielded too few certified classes: {len(final_items)}"

                seed_atlas_dir = HUNT_C_ROOT.joinpath("atlas", f"seed_{s_idx}")
                store = atlas_store.AtlasStore(
                    seed_atlas_dir,
                    anchor_probe_cid=anchor_cid,
                    dynamic_probe_cid=dyn_cid,
                )

                specs_all = [(f"hc_s{s_idx}_t{i}", it[4]) for i, it in enumerate(final_items)]
                main_slab = ring2_cert.build_atlas_witness_cert_slab(specs_all)
                HUNT_C_ROOT.joinpath("slabs", f"stage_b_seed_{s_idx}_atlas.slab").write_bytes(main_slab.slab_bytes)
                cert_main, wal_seq = store.commit_verified_slab(main_slab.slab_bytes)
                assert cert_main.rn_c99 == cert_main.rn_rust and cert_main.item_count == len(final_items)

                if s_idx < 2:
                    # Compress first 32 elites' witness slab in Sleep Cycle #2 for brisk opposite-CCX parity
                    sub_slab = ring2_cert.build_atlas_witness_cert_slab(specs_all[:32])
                    stage_b_sleep_slabs.append((f"stage_b_seed_{s_idx}_witness_slab", _expand_slab_uninline_for_sleep(sub_slab.slab_bytes)))

                admitted_records: List[Tuple[bytes, Dict[str, Any], Dict[str, Any], ring2_cert.WitnessSpecData]] = []
                admitted_mdl_b: Dict[bytes, int] = {}
                extra_by_cid: Dict[bytes, Dict[str, Any]] = {}

                for mi, (cand, sc, wm_orig, full_pl, wspec) in enumerate(final_items):
                    item = main_slab.items[mi]
                    assert item.proof_cid is not None
                    wm = atlas_store.FiniteModelWitness(
                        wm_orig.carrier_size, wm_orig.op_arities, wm_orig.op_tables, wm_orig.def_mask, item.proof_cid
                    )
                    fam_name = FAMILY_NAMES[int(cand["family_id"])]
                    ck_bytes = GR.blake3_derive_key(
                        "HUNTC:INDEX_KEY",
                        bytes([int(cand["family_id"]), int(cand["stratum"])]) + int(cand["canon_key"]).to_bytes(8, "little"),
                    )
                    aflags = atlas_store.AISLOT_FLAG_ARCHIVE_S | atlas_store.AISLOT_FLAG_ARCHIVE_T
                    if int(sc["archive_mask"]) & GB.ARCH_IN_P:
                        aflags |= atlas_store.AISLOT_FLAG_ARCHIVE_P
                    ok, reason = store.admit_theory(
                        epoch=1,
                        claim_cid=item.cid,
                        proof_cid=item.proof_cid,
                        cert=cert_main,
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
                        discovery_seed_hex=f"{s_u64:016x}",
                    )
                    assert ok, f"Seed {s_idx} admit_theory failed: {reason}"
                    admitted_records.append((item.cid, cand, sc, wspec))
                    admitted_mdl_b[item.cid] = int(sc["mdl_score_q10"])
                    extra_by_cid[item.cid] = {
                        "full_payload_hex": full_pl.hex(),
                        "pareto_rank": int(sc["pareto_rank"]),
                    }
                    mw_b.append(
                        epoch=STAGE_A_EPOCHS + STAGE_B_EPOCHS,
                        work_id=int(cand["work_id"]),
                        proposal_batch_cid=st["last_pbatch_cid"],
                        candidate_cid=item.cid,
                        action_outcome=mtraj_io.OUTCOME_ADMIT_ARCHIVE_T,
                        family_id=int(cand["family_id"]),
                        canon_key=int(cand["canon_key"]),
                    )

                # Populate REAL Plane-1 (`Impl` edges certified in Ring-2)
                p1_cands: List[Tuple[str, bytes, bytes, int, int, int, int]] = []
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
                                p1_cands.append(
                                    (f"hc_s{s_idx}_p1_{len(p1_cands)}", cid_a, cid_b, int(c_a["canon_key"]), int(c_b["canon_key"]), ma, mb)
                                )
                                added_for_a += 1
                    if len(p1_cands) >= 120:
                        break
                p1_admitted = 0
                if p1_cands:
                    p1_slab = ring2_cert.build_p1_impl_slab([(e[0], e[3], e[4], e[5], e[6]) for e in p1_cands])
                    cert_p1, _ = store.commit_verified_slab(p1_slab.slab_bytes)
                    for ie, (_nm, ca, cb, _cka, _ckb, _ma, _mb) in enumerate(p1_cands):
                        pm = p1_slab.items[ie]
                        assert pm.proof_cid is not None
                        ok_e, _ = store.admit_p1_edge(epoch=1, src_cid=ca, dst_cid=cb, proof_cid=pm.proof_cid, cert=cert_p1, head_kind="Impl")
                        if ok_e:
                            p1_admitted += 1

                # Populate REAL Plane-2 (`Horn`/`Interp` concept bridges mined on GPU via `bb3_pcbo_bfs_step`!)
                n_adm = len(admitted_records)
                p2_cands: List[Tuple[str, bytes, bytes, bytes, int, int, int, int, str]] = []
                seen_p2: Set[Tuple[bytes, bytes, bytes]] = set()
                pcbo_concepts_total = 0
                # Tile 64-object windows over all admitted theories so ALL theories receive P2 concept bridges!
                for win_start in range(0, n_adm, 48):
                    win_end = min(n_adm, win_start + 64)
                    win_len = win_end - win_start
                    if win_len < 3:
                        continue
                    attr_extents: List[int] = []
                    for bit_k in range(32):
                        ext = 0
                        for local_i in range(win_len):
                            if (int(admitted_records[win_start + local_i][1]["semsig"][0]) >> bit_k) & 1:
                                ext |= 1 << local_i
                        attr_extents.append(ext)
                    pcbo_res = GB.bb3_pcbo_run(lat_runner, attr_extents, max_depth=2, num_objects=win_len, init_cap=512)
                    pcbo_concepts_total += pcbo_res.total_concepts

                    covered_loc: Set[int] = set()
                    win_added = 0
                    for ci in range(pcbo_res.total_concepts):
                        ext_m, int_m, _ma, _d, epop, ipop = struct.unpack_from("<QQIIII", pcbo_res.concepts_bytes, ci * GB.SIZE_PCBO_CONCEPT)
                        if epop < 3 or ipop == 0 or int_m == 0:
                            continue
                        objs = [oi for oi in range(win_len) if (ext_m >> oi) & 1]
                        for o_idx in objs:
                            if o_idx in covered_loc and win_added >= 20:
                                continue
                            others = [x for x in objs if x != o_idx]
                            if len(others) < 2:
                                continue
                            g1, g2, gc = win_start + others[0], win_start + others[1], win_start + o_idx
                            c1, c2, cc = admitted_records[g1][0], admitted_records[g2][0], admitted_records[gc][0]
                            key3 = (min(c1, c2), max(c1, c2), cc)
                            if key3 in seen_p2:
                                continue
                            s1 = int(admitted_records[g1][1]["semsig"][0])
                            s2 = int(admitted_records[g2][1]["semsig"][0])
                            sc0 = int(admitted_records[gc][1]["semsig"][0])
                            if ((s1 & s2 & sc0) & int_m) != int_m:
                                continue
                            seen_p2.add(key3)
                            covered_loc.update((others[0], others[1], o_idx))
                            fams_3 = {int(admitted_records[x][1]["family_id"]) for x in (g1, g2, gc)}
                            bkind = "Interp" if len(fams_3) >= 2 else "Horn"
                            p2_cands.append((f"hc_s{s_idx}_p2_{len(p2_cands)}", c1, c2, cc, s1, s2, sc0, int_m, bkind))
                            win_added += 1
                            if win_added >= 32 or len(p2_cands) >= 96:
                                break
                        if win_added >= 32 or len(p2_cands) >= 96:
                            break

                p2_admitted = 0
                if p2_cands:
                    p2_slab = ring2_cert.build_p2_bridge_slab([(b[0], b[4], b[5], b[6], b[7]) for b in p2_cands])
                    cert_p2, _ = store.commit_verified_slab(p2_slab.slab_bytes)
                    for ib, (_nm, ca1, ca2, ccon, _sa1, _sa2, _scon, _im, bkind) in enumerate(p2_cands):
                        bm = p2_slab.items[ib]
                        assert bm.proof_cid is not None
                        ok_b, _ = store.admit_p2_hyperedge(epoch=1, antecedents=(ca1, ca2), consequent=ccon, proof_cid=bm.proof_cid, cert=cert_p2, kind=bkind)
                        if ok_b:
                            p2_admitted += 1

                snap_dig = store.close_epoch(1)
                cas_clean, cas_msg = store.wal.run_siv3_cas_check()
                assert cas_clean, f"Seed {s_idx} cas-check failed: {cas_msg}"

                mw_b.flush()
                joined_b = stage_b_mtraj_root.joinpath(f"seed_{s_idx}", f"traj_{200 + s_idx:06d}_joined.mtraj")
                pos_jb, neg_jb = mtraj_io.offline_join_delta_mdl(mw_b.traj_path, joined_b, admitted_mdl_b)

                snap_p = HUNT_C_ROOT.joinpath("snapshots", f"seed_{s_idx}_snapshot.json")
                store.export_posthoc_snapshot(snap_p, extra_by_cid=extra_by_cid)

                seed_commit_reports.append(
                    {
                        "seed_index": s_idx,
                        "seed_digest_hex": s_hex,
                        "seed_u64_hex": f"0x{s_u64:016x}",
                        "epochs_total": STAGE_A_EPOCHS + STAGE_B_EPOCHS,
                        "gpu_evals_total": st["total_evals"],
                        "emitted_total": st["total_emitted"],
                        "gpsync_t2_total": st["total_t2"],
                        "unique_gate_t_structs": len(st["gate_t_pool"]),
                        "wmma_sublaunches": st["wmma_sublaunches"],
                        "stage_a_pinned_batch_cid": st["stage_a_last_batch_cid"],
                        "stage_b_pinned_batch_cid": st["stage_b_last_batch_cid"],
                        "ring2_admitted_theories": len(admitted_records),
                        "ring2_slab_merkle": cert_main.slab_merkle_root.hex(),
                        "ring2_rn_c99": cert_main.rn_c99,
                        "ring2_rn_rust": cert_main.rn_rust,
                        "ring2_vm_steps": cert_main.vm_steps,
                        "ring2_wal_seq": wal_seq,
                        "atlas_state_digest": snap_dig.state_digest.hex(),
                        "atlas_p1_edges_admitted": p1_admitted,
                        "atlas_p2_pcbo_concepts": pcbo_concepts_total,
                        "atlas_p2_bridges_admitted": p2_admitted,
                        "siv3_cas_check_clean": cas_clean,
                        "mtraj_stage_b_pos": pos_jb,
                        "mtraj_stage_b_neg": neg_jb,
                        "snapshot_path": str(snap_p),
                    }
                )
                print(
                    f"  Stage B Seed {s_idx} COMMITTED: evals={st['total_evals']}, gate_t_unique={len(st['gate_t_pool'])}, "
                    f"admitted={len(admitted_records)}, P1={p1_admitted}, P2={p2_admitted}, R_N={cert_main.rn_c99[:16]}...",
                    flush=True,
                )

            # 7. SLEEP / CONSOLIDATION CYCLE #2 (Zero Search, Playbook Rule #4!)
            print("[Hunt C] Sleep/Consolidation Cycle #2 (Zero Search, opposite-CCX C99==Rust)...", flush=True)
            sleep_cycle_2 = WP.run_sleep_consolidation_pass(
                stage_b_sleep_slabs,
                egraph_runner=eg_runner,
                egraph_problems=_build_sleep_egraph_problems(2),
            )
            assert sleep_cycle_2["search_launches"] == 0 and sleep_cycle_2["delta_mdl_nodes"] > 0
            assert sleep_cycle_2["all_claim_cids_identical"] and sleep_cycle_2["all_opposite_ccx_c99_eq_rust"]
            print(f"  Sleep #2 PASS: nodes {sleep_cycle_2['total_nodes_before']}->{sleep_cycle_2['total_nodes_after']} (DeltaMDL={sleep_cycle_2['delta_mdl_nodes']}), egraph_steps_saved={sleep_cycle_2['total_egraph_steps_saved']}", flush=True)

            peak_vram = max(
                wmma_runner.vram_pool.peak_bytes,
                gen_runner.vram_pool.peak_bytes,
                lat_runner.vram_pool.peak_bytes,
                eg_runner.vram_pool.peak_bytes,
            )
            lease.set_outcome(
                "completed",
                f"Hunt C 80 epochs 327,680 evals WMMA v1+v2 + 2 Sleep cycles + 4-seed Ring-2 Atlas commit; peak_vram={peak_vram}B",
            )
        finally:
            wmma_runner.close()
            gen_runner.close()
            lat_runner.close()
            eg_runner.close()

    # 8. STRICTLY POST-HOC & ISOLATED SUBPROCESS CLASSIFICATION (AFTER GPU & Ring-2 close!)
    print("[Hunt C] Invoking isolated subprocess hunts/hunt_c_alien/posthoc_expanded.py on all 4 committed snapshots...", flush=True)
    posthoc_per_seed: List[Dict[str, Any]] = []
    agg_states: Dict[str, int] = {
        "CLASSICAL_EXACT": 0,
        "CLASSICAL_VARIANT": 0,
        "UNRESOLVED_CANDIDATE": 0,
        "[VERIFIED_TRUE_ALIEN]": 0,
    }
    agg_reclass: Dict[str, int] = {}
    agg_holdouts: Dict[str, int] = {}
    global_aliens_by_sig: Dict[str, Dict[str, Any]] = {}
    corpus_sha = ""
    corpus_count = 0

    for rep in seed_commit_reports:
        s_idx = int(rep["seed_index"])
        snap_p = Path(rep["snapshot_path"])
        out_p = HUNT_C_ROOT.joinpath("posthoc", f"seed_{s_idx}_expanded_p4.json")
        p4 = _run_isolated_posthoc_expanded(snap_p, out_p)
        corpus_sha = str(p4["classical_corpus_sha256"])
        corpus_count = int(p4["classical_corpus_count"])
        for k, v in p4["state_counts"].items():
            agg_states[k] = agg_states.get(k, 0) + int(v)
        for k, v in p4["reclassified_by_classical_id"].items():
            agg_reclass[k] = agg_reclass.get(k, 0) + int(v)
        for hid, lst in p4["holdout_hits"].items():
            agg_holdouts[hid] = agg_holdouts.get(hid, 0) + len(lst)

        for tc in p4["true_alien_cards"]:
            # Canonical cross-seed structural deduplication key (family, stratum, op_arities, op_tables, payload prefix)
            sig_key = json.dumps(
                [tc["family"], tc["stratum"], tc["op_arities"], tc["op_tables"], tc["full_payload_hex"][:48]],
                separators=(",", ":"),
            )
            prev = global_aliens_by_sig.get(sig_key)
            tc_copy = dict(tc)
            tc_copy["seed_index"] = s_idx
            if prev is None or (
                int(tc["bridge_flow_q10"]),
                -int(tc["eff_depth_q10"]),
                int(tc["mdl_gain_q10"]),
            ) > (
                int(prev["bridge_flow_q10"]),
                -int(prev["eff_depth_q10"]),
                int(prev["mdl_gain_q10"]),
            ):
                global_aliens_by_sig[sig_key] = tc_copy

        posthoc_per_seed.append(
            {
                "seed_index": s_idx,
                "posthoc_out_path": str(out_p),
                "total_entries": int(p4["total_entries"]),
                "state_counts": p4["state_counts"],
                "true_alien_count": int(p4["true_alien_count"]),
                "holdout_hit_counts": {hid: len(lst) for hid, lst in p4["holdout_hits"].items()},
            }
        )
        print(f"  Post-Hoc Seed {s_idx}: states={p4['state_counts']}", flush=True)

    ranked_true_aliens = sorted(
        global_aliens_by_sig.values(),
        key=lambda tc: (
            -int(tc["bridge_flow_q10"]),
            int(tc["eff_depth_q10"]),
            -int(tc["mdl_gain_q10"]),
            tc["alien_card"]["identity"]["canon_class_cid"],
        ),
    )

    by_fam_aliens: Dict[str, int] = {}
    for tc in ranked_true_aliens:
        k = f"{tc['family']}:S{tc['stratum']}"
        by_fam_aliens[k] = by_fam_aliens.get(k, 0) + 1

    HUNT_C_ROOT.joinpath("posthoc", "hunt_c_true_aliens_ranked.json").write_text(
        json.dumps(
            {
                "classical_corpus_sha256": corpus_sha,
                "classical_corpus_count": corpus_count,
                "unique_true_aliens_count": len(ranked_true_aliens),
                "by_family_stratum": dict(sorted(by_fam_aliens.items())),
                "ranked_true_aliens": ranked_true_aliens,
            },
            indent=2,
            sort_keys=True,
        ) + "\n",
        encoding="utf-8",
    )

    total_gpu_evals = sum(int(r["gpu_evals_total"]) for r in seed_commit_reports)
    total_epochs = sum(int(r["epochs_total"]) for r in seed_commit_reports)
    total_admitted = sum(int(r["ring2_admitted_theories"]) for r in seed_commit_reports)
    total_p1 = sum(int(r["atlas_p1_edges_admitted"]) for r in seed_commit_reports)
    total_p2 = sum(int(r["atlas_p2_bridges_admitted"]) for r in seed_commit_reports)
    elapsed_ns = time.perf_counter_ns() - t0_ns

    summary = {
        "schema": "HUNT_C_DISCOVERY_SUMMARY_V1",
        "manifest_sha256": man_sha,
        "device_name": device_name,
        "hip_runtime_version": hip_ver,
        "peak_vram_bytes": int(peak_vram),
        "slot_vram_limit_bytes": GR.SLOT_VRAM_LIMIT_BYTES,
        "elapsed_ns": int(elapsed_ns),
        "hsaco_audits": hsaco_audits,
        "replay_and_chunk_invariance_v1": replay_v1,
        "replay_and_chunk_invariance_v2": replay_v2,
        "sleep_consolidation_cycle_1": sleep_cycle_1,
        "sleep_consolidation_cycle_2": sleep_cycle_2,
        "online_int8_retraining": retrain_report,
        "totals": {
            "seeds": len(seed_commit_reports),
            "evolutionary_epochs": total_epochs,
            "gpu_candidate_evaluations": total_gpu_evals,
            "ring2_admitted_theories": total_admitted,
            "atlas_p1_edges_total": total_p1,
            "atlas_p2_bridges_total": total_p2,
            "wmma_sublaunches_total": sum(int(r["wmma_sublaunches"]) for r in seed_commit_reports),
            "sleep_total_delta_mdl_nodes": int(sleep_cycle_1["delta_mdl_nodes"]) + int(sleep_cycle_2["delta_mdl_nodes"]),
            "sleep_total_egraph_steps_saved": int(sleep_cycle_1["total_egraph_steps_saved"]) + int(sleep_cycle_2["total_egraph_steps_saved"]),
        },
        "seeds": seed_commit_reports,
        "posthoc_expanded": {
            "classical_corpus_sha256": corpus_sha,
            "classical_corpus_count": corpus_count,
            "aggregate_state_counts": agg_states,
            "unique_true_aliens_global": len(ranked_true_aliens),
            "unique_true_aliens_by_family_stratum": dict(sorted(by_fam_aliens.items())),
            "aggregate_holdout_hits": agg_holdouts,
            "top_classical_reclassifications": dict(
                sorted(agg_reclass.items(), key=lambda kv: (-kv[1], kv[0]))[:30]
            ),
            "per_seed": posthoc_per_seed,
        },
    }
    HUNT_C_ROOT.joinpath("hunt_c_discovery_summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(
        f"[Hunt C COMPLETE] epochs={total_epochs}, gpu_evals={total_gpu_evals}, "
        f"admitted={total_admitted}, agg_states={agg_states}, "
        f"unique_true_aliens={len(ranked_true_aliens)}, by_fam={by_fam_aliens}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
