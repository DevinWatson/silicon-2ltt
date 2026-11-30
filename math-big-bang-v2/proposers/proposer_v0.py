"""Pure-Integer Zero-Float Online Unbiased Evolutionary `Proposer v0` (`PROPOSAL_RING.md`).

Implements `spec/PROPOSAL_RING.md` byte-for-byte with ZERO holdout priors:
  * Parses L2-resident `AISlot` mirror (`256 B` records, verifying `slot_checksum64`).
  * Emits `64 B` `ProposalSlot` records (`<QQIBBBBIIQQIIQ`) + `64 B` `ProposalBatchHeader`
    (`<8sQII32sQ`) with content-addressed `ProposalBatchCID = BLAKE3_derive("SG3:PROPOSAL_BATCH",
    header[0..24] || slots_bytes)`.
  * 100% blind to human syllabus & holdouts: ZERO hardcoded holdout names, ZERO holdout
    tables, ZERO holdout dimension priors (`param_shape = 0` on blind generation).
    Multi-epoch evolutionary mutation/composition/crossover is driven strictly by generic
    Archive-S/T/P pure-integer fitness (`mdl_gain_q10`, `bridge_flow_q10`, `eff_depth_q10`,
    and `SemSig-v3` `anchor_lsh64` novelty rarity) via deterministic `SplitMix64` tournament
    selection.
  * Matched-budget `emit_uniform_random_batch(...)` uses the exact same uniform blind
    generator space (`op_mode = OP_MODE_BLIND_GEN`, `param_shape = 0`) with zero evolution.

Strictly ZERO floats; NEVER imports `proposers.train` or `atlas.posthoc_tags`.
"""

from __future__ import annotations

import struct
import sys
from pathlib import Path
from typing import Dict, List, NamedTuple, Optional, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from gpu_runtime import SplitMix64, blake3_derive_key, blake3_u64  # noqa: E402

PROPOSAL_SLOT_SIZE: int = 64
PROPOSAL_BATCH_MAGIC: bytes = b"PRING3\x01\x00"
PROPOSAL_BATCH_HDR_SIZE: int = 64
CTX_PROPOSAL_BATCH: str = "SG3:PROPOSAL_BATCH"

AISLOT_SIZE: int = 256
AISLOT_COUNT: int = 16384
CTX_SG3_AISLOT: str = "SG3:AISLOT"
AISLOT_FLAG_ARCHIVE_S: int = 1 << 0
AISLOT_FLAG_ARCHIVE_T: int = 1 << 1
AISLOT_FLAG_ARCHIVE_P: int = 1 << 2
AISLOT_FLAG_OCCUPIED: int = 1 << 5

# `op_mode` values (`PROPOSAL_RING.md` §1)
OP_MODE_BLIND_GEN: int = 0
OP_MODE_MUTATE_PARAM: int = 1
OP_MODE_COMPOSE: int = 2
OP_MODE_CROSSOVER: int = 3
OP_MODE_CEGAR_REFINE: int = 4

# `ProposalSlot.flags` bits (`PROPOSAL_RING.md` §1)
PFLAG_PREFER_REVERSIBLE: int = 1 << 0
PFLAG_PREFER_PARTIAL: int = 1 << 1
PFLAG_LSB_ELSE_MSB: int = 1 << 2
PFLAG_ENABLE_GPSYNC_T2: int = 1 << 3

PROPOSER_V0_KERNEL_ID: int = 100
RANDOM_ABLATION_KERNEL_ID: int = 101


class ParsedAISlot(NamedTuple):
    slot_idx: int
    canon_class_cid: bytes
    semsig: Tuple[int, ...]
    anchor_lsh64: int
    canon_key: int
    admitted_epoch: int
    eff_depth_q10: int
    bridge_flow_q10: int
    mdl_gain_q10: int
    sat_popcount: int
    def_mask: int
    param_shape: int
    dyn_desc: int
    family_id: int
    archive_flags: int
    deg_in: int
    deg_out: int
    compact_payload: bytes


class ProposalSlot(NamedTuple):
    proposal_id: int
    parent_slot_hash: int
    epoch: int
    family_id: int
    stratum: int
    op_mode: int
    flags: int
    def_mask: int
    param_shape: int
    seed_mix: int
    target_anchor_mask: int
    priority_q10: int
    budget_steps: int
    reserved: int = 0

    def pack(self) -> bytes:
        raw = struct.pack(
            "<QQIBBBBIIQQIIQ",
            int(self.proposal_id) & 0xFFFFFFFFFFFFFFFF,
            int(self.parent_slot_hash) & 0xFFFFFFFFFFFFFFFF,
            int(self.epoch) & 0xFFFFFFFF,
            int(self.family_id) & 0xFF,
            int(self.stratum) & 0xFF,
            int(self.op_mode) & 0xFF,
            int(self.flags) & 0xFF,
            int(self.def_mask) & 0xFFFFFFFF,
            int(self.param_shape) & 0xFFFFFFFF,
            int(self.seed_mix) & 0xFFFFFFFFFFFFFFFF,
            int(self.target_anchor_mask) & 0xFFFFFFFFFFFFFFFF,
            int(self.priority_q10) & 0xFFFFFFFF,
            int(self.budget_steps) & 0xFFFFFFFF,
            0,
        )
        assert len(raw) == PROPOSAL_SLOT_SIZE
        return raw

    @classmethod
    def unpack(cls, raw: bytes) -> "ProposalSlot":
        if len(raw) != PROPOSAL_SLOT_SIZE:
            raise ValueError(f"ProposalSlot must be 64 B, got {len(raw)}")
        return cls(*struct.unpack("<QQIBBBBIIQQIIQ", raw))


class ProposalBatch(NamedTuple):
    batch_epoch: int
    buffer_idx: int
    fence_seq: int
    batch_cid: bytes
    header_bytes: bytes
    slots_bytes: bytes
    slots: Tuple[ProposalSlot, ...]

    def full_bytes(self) -> bytes:
        return self.header_bytes + self.slots_bytes


def pack_aislot_record(
    *,
    canon_class_cid: bytes,
    semsig: Sequence[int],
    anchor_lsh64: int,
    canon_key: int,
    admitted_epoch: int,
    eff_depth_q10: int,
    bridge_flow_q10: int,
    mdl_gain_q10: int,
    sat_popcount: int,
    def_mask: int,
    param_shape: int,
    dyn_desc: int,
    family_id: int,
    archive_flags: int,
    deg_in: int = 0,
    deg_out: int = 0,
    compact_payload: bytes = b"",
) -> bytes:
    """Pack one 256 B `AISlot` record with exact `BLAKE3_u64("SG3:AISLOT", body[:248])` checksum."""
    cid32 = (canon_class_cid + (b"\x00" * 32))[:32]
    sig16 = tuple(int(semsig[i]) & 0xFFFFFFFFFFFFFFFF for i in range(16))
    cp32 = (compact_payload + (b"\x00" * 32))[:32]
    body = struct.pack(
        "<32s16QQQIIIIIIIIHHHH32s",
        cid32,
        *sig16,
        int(anchor_lsh64) & 0xFFFFFFFFFFFFFFFF,
        int(canon_key) & 0xFFFFFFFFFFFFFFFF,
        int(admitted_epoch) & 0xFFFFFFFF,
        int(eff_depth_q10) & 0xFFFFFFFF,
        int(bridge_flow_q10) & 0xFFFFFFFF,
        int(mdl_gain_q10) & 0xFFFFFFFF,
        int(sat_popcount) & 0xFFFFFFFF,
        int(def_mask) & 0xFFFFFFFF,
        int(param_shape) & 0xFFFFFFFF,
        int(dyn_desc) & 0xFFFFFFFF,
        int(family_id) & 0xFFFF,
        (int(archive_flags) | AISLOT_FLAG_OCCUPIED) & 0xFFFF,
        int(deg_in) & 0xFFFF,
        int(deg_out) & 0xFFFF,
        cp32,
    )
    assert len(body) == 248
    chk = blake3_u64(CTX_SG3_AISLOT, body)
    return body + struct.pack("<Q", chk)


def parse_aislot_image(image_bytes: bytes, *, verify_checksums: bool = True) -> List[ParsedAISlot]:
    """Parse occupied 256 B `AISlot` records from an Atlas / evolutionary L2 mirror image."""
    if len(image_bytes) % AISLOT_SIZE != 0:
        raise ValueError(f"AISlot image len {len(image_bytes)} not multiple of 256 B")
    n_slots = len(image_bytes) // AISLOT_SIZE
    out: List[ParsedAISlot] = []
    for i in range(n_slots):
        off = i * AISLOT_SIZE
        chunk = image_bytes[off : off + AISLOT_SIZE]
        if chunk[:32] == b"\x00" * 32:
            continue
        vals = struct.unpack("<32s16QQQIIIIIIIIHHHH32sQ", chunk)
        chk = vals[32]
        if verify_checksums:
            expected = blake3_u64(CTX_SG3_AISLOT, chunk[:248])
            if chk != expected:
                raise ValueError(f"AISlot[{i}] checksum mismatch: {chk:016x} != {expected:016x}")
        aflags = vals[28]
        if (aflags & AISLOT_FLAG_OCCUPIED) == 0:
            continue
        out.append(
            ParsedAISlot(
                slot_idx=i,
                canon_class_cid=vals[0],
                semsig=vals[1:17],
                anchor_lsh64=vals[17],
                canon_key=vals[18],
                admitted_epoch=vals[19],
                eff_depth_q10=vals[20],
                bridge_flow_q10=vals[21],
                mdl_gain_q10=vals[22],
                sat_popcount=vals[23],
                def_mask=vals[24],
                param_shape=vals[25],
                dyn_desc=vals[26],
                family_id=vals[27],
                archive_flags=aflags,
                deg_in=vals[29],
                deg_out=vals[30],
                compact_payload=vals[31],
            )
        )
    return out


def pack_proposal_batch(
    batch_epoch: int,
    slots: Sequence[ProposalSlot],
    *,
    fence_seq: int = 1,
    buffer_idx: Optional[int] = None,
) -> ProposalBatch:
    """Pack `ProposalSlot`s into a content-addressed `ProposalBatch` with exact `ProposalBatchCID`."""
    buf_idx = (int(batch_epoch) & 1) if buffer_idx is None else (int(buffer_idx) & 1)
    slots_tuple = tuple(slots)
    slots_bytes = b"".join(s.pack() for s in slots_tuple)
    prefix24 = struct.pack(
        "<8sQII",
        PROPOSAL_BATCH_MAGIC,
        int(batch_epoch) & 0xFFFFFFFFFFFFFFFF,
        len(slots_tuple) & 0xFFFFFFFF,
        buf_idx & 0xFFFFFFFF,
    )
    batch_cid = blake3_derive_key(CTX_PROPOSAL_BATCH, prefix24 + slots_bytes)
    hdr = struct.pack(
        "<8sQII32sQ",
        PROPOSAL_BATCH_MAGIC,
        int(batch_epoch) & 0xFFFFFFFFFFFFFFFF,
        len(slots_tuple) & 0xFFFFFFFF,
        buf_idx & 0xFFFFFFFF,
        batch_cid,
        int(fence_seq) & 0xFFFFFFFFFFFFFFFF,
    )
    assert len(hdr) == PROPOSAL_BATCH_HDR_SIZE
    return ProposalBatch(
        batch_epoch=int(batch_epoch),
        buffer_idx=buf_idx,
        fence_seq=int(fence_seq),
        batch_cid=batch_cid,
        header_bytes=hdr,
        slots_bytes=slots_bytes,
        slots=slots_tuple,
    )


def _extract_slot_stratum(slot: ParsedAISlot) -> int:
    # Stratum stamped in bits 28..29 of `param_shape` by `bb3_genesis.hip` (`stratum << 28`)
    return (slot.param_shape >> 28) & 3


class ProposerV0:
    """100% pure-integer unbiased evolutionary Proposer v0 (ZERO holdout priors/tables).

    Reads generic Archive-S/T/P `AISlot` records and applies uniform blind generation
    (`param_shape = 0`) plus k=3 tournament-selected evolutionary mutation, 2-entry
    composition, 2-parent crossover, and local defect-refinement across all 5 mathematical
    families (`0..4`) x 4 architectural strata (`0..3`).
    """

    def __init__(self, seed_u64: int) -> None:
        self.seed_u64 = int(seed_u64) & 0xFFFFFFFFFFFFFFFF
        self._fence_seq: int = 0

    @staticmethod
    def _fitness_key(slot: ParsedAISlot, lsh_freq: Dict[int, int]) -> Tuple[int, int, int, int]:
        # Pure generic fitness: higher (mdl_gain + bridge_flow + rarity), lower eff_depth_q10
        freq = lsh_freq.get(slot.anchor_lsh64, 1)
        rarity_bonus = 1024 // freq if freq > 0 else 1024
        is_t_bonus = 512 if (slot.archive_flags & AISLOT_FLAG_ARCHIVE_T) else 0
        total_fit = int(slot.mdl_gain_q10) + int(slot.bridge_flow_q10) + rarity_bonus + is_t_bonus
        return (total_fit, -int(slot.eff_depth_q10), int(slot.sat_popcount), -int(slot.slot_idx))

    def emit_batch(
        self,
        epoch: int,
        batch_size: int,
        aislot_image: bytes = b"",
        *,
        work_start: int = 0,
    ) -> ProposalBatch:
        """Generate `batch_size` unbiased blind + evolutionary `AISlot`-guided proposals for `epoch`."""
        occupied = parse_aislot_image(aislot_image) if aislot_image else []
        lsh_freq: Dict[int, int] = {}
        by_niche: Dict[Tuple[int, int], List[ParsedAISlot]] = {}
        for s in occupied:
            lsh_freq[s.anchor_lsh64] = lsh_freq.get(s.anchor_lsh64, 0) + 1
            niche = (s.family_id % 5, _extract_slot_stratum(s))
            by_niche.setdefault(niche, []).append(s)

        for nk in by_niche:
            by_niche[nk].sort(key=lambda s: self._fitness_key(s, lsh_freq), reverse=True)
        global_elites = sorted(occupied, key=lambda s: self._fitness_key(s, lsh_freq), reverse=True)

        def _tournament(pool: Sequence[ParsedAISlot], rng: SplitMix64) -> ParsedAISlot:
            n_p = len(pool)
            best = pool[int(rng.next_u64() % n_p)]
            best_k = self._fitness_key(best, lsh_freq)
            for _ in range(2):
                cand = pool[int(rng.next_u64() % n_p)]
                ck = self._fitness_key(cand, lsh_freq)
                if ck > best_k:
                    best = cand
                    best_k = ck
            return best

        slots: List[ProposalSlot] = []
        for idx in range(batch_size):
            wid = work_start + idx
            rng = SplitMix64.for_work(self.seed_u64, epoch, PROPOSER_V0_KERNEL_ID, wid)
            r0 = rng.next_u64()
            r1 = rng.next_u64()
            r2 = rng.next_u64()

            # Balanced round-robin across all 5 families x 4 generic strata
            fam_id = idx % 5
            stratum = (idx // 5) & 3
            niche_pool = by_niche.get((fam_id, stratum))

            # 12.5% fresh uniform random exploration always; 87.5% evolutionary mutation/crossover when parents exist
            do_blind = (not global_elites) or ((r0 & 7) == 0) or (niche_pool is None and ((r0 & 3) == 1))
            if do_blind:
                slots.append(
                    ProposalSlot(
                        proposal_id=wid,
                        parent_slot_hash=0,
                        epoch=epoch,
                        family_id=fam_id,
                        stratum=stratum,
                        op_mode=OP_MODE_BLIND_GEN,
                        flags=PFLAG_ENABLE_GPSYNC_T2,
                        def_mask=0xFFFFFFFF,
                        param_shape=0,  # ZERO holdout dimension prior!
                        seed_mix=r1,
                        target_anchor_mask=0,
                        priority_q10=2048 + int(r2 & 511),
                        budget_steps=64 + int((r1 >> 16) & 191),
                        reserved=0,
                    )
                )
                continue

            pool = niche_pool if niche_pool else global_elites
            parent_a = _tournament(pool, rng)
            eff_fam = parent_a.family_id % 5
            eff_strat = _extract_slot_stratum(parent_a) if niche_pool is None else stratum

            mode_sel = int((r0 >> 3) & 7)
            if mode_sel <= 3:
                op_mode = OP_MODE_MUTATE_PARAM
                target_mask = parent_a.anchor_lsh64
            elif mode_sel <= 5:
                op_mode = OP_MODE_COMPOSE
                target_mask = parent_a.anchor_lsh64
            elif mode_sel == 6 and len(pool) >= 2:
                op_mode = OP_MODE_CROSSOVER
                parent_b = _tournament(pool, rng)
                target_mask = int(parent_b.slot_idx) & 0xFFFFFFFFFFFFFFFF
            else:
                op_mode = OP_MODE_CEGAR_REFINE
                target_mask = parent_a.anchor_lsh64

            priority = min(1_048_576, 4096 + int(parent_a.mdl_gain_q10) + int(parent_a.bridge_flow_q10))
            slots.append(
                ProposalSlot(
                    proposal_id=wid,
                    parent_slot_hash=int(parent_a.slot_idx) & 0xFFFFFFFFFFFFFFFF,
                    epoch=epoch,
                    family_id=eff_fam,
                    stratum=eff_strat,
                    op_mode=op_mode,
                    flags=PFLAG_ENABLE_GPSYNC_T2,
                    def_mask=parent_a.def_mask if parent_a.def_mask != 0 else 0xFFFFFFFF,
                    param_shape=parent_a.param_shape,
                    seed_mix=r1,
                    target_anchor_mask=target_mask,
                    priority_q10=priority,
                    budget_steps=64 + int((r1 >> 16) & 191),
                    reserved=0,
                )
            )

        self._fence_seq += 1
        return pack_proposal_batch(epoch, slots, fence_seq=self._fence_seq)

    def emit_uniform_random_batch(
        self,
        epoch: int,
        batch_size: int,
        *,
        work_start: int = 0,
    ) -> ProposalBatch:
        """Matched-budget uniform-random ablation baseline (exact same blind generator, zero evolution)."""
        slots: List[ProposalSlot] = []
        for idx in range(batch_size):
            wid = work_start + idx
            rng = SplitMix64.for_work(self.seed_u64, epoch, RANDOM_ABLATION_KERNEL_ID, wid)
            r0 = rng.next_u64()
            r1 = rng.next_u64()
            slots.append(
                ProposalSlot(
                    proposal_id=wid,
                    parent_slot_hash=0,
                    epoch=epoch,
                    family_id=idx % 5,
                    stratum=(idx // 5) & 3,
                    op_mode=OP_MODE_BLIND_GEN,
                    flags=PFLAG_ENABLE_GPSYNC_T2,
                    def_mask=0xFFFFFFFF,
                    param_shape=0,  # Exact same unbiased blind space as ProposerV0 Epoch 1!
                    seed_mix=r1,
                    target_anchor_mask=0,
                    priority_q10=1024,
                    budget_steps=64 + int((r0 >> 24) & 191),
                    reserved=0,
                )
            )
        self._fence_seq += 1
        return pack_proposal_batch(epoch, slots, fence_seq=self._fence_seq)


if __name__ == "__main__":
    p = ProposerV0(0xACFF8462B46A4094)
    b1 = p.emit_batch(epoch=1, batch_size=32)
    b2 = p.emit_uniform_random_batch(epoch=1, batch_size=32)
    assert len(b1.header_bytes) == 64 and len(b1.slots_bytes) == 32 * 64
    assert len(b1.batch_cid) == 32 and b1.batch_cid != b2.batch_cid
    assert all(s.param_shape == 0 and s.op_mode == OP_MODE_BLIND_GEN for s in b1.slots)
    assert all(s.param_shape == 0 and s.op_mode == OP_MODE_BLIND_GEN for s in b2.slots)

    # Verify evolutionary tournament selection & crossover when AISlots exist
    fake_slots = b"".join(
        pack_aislot_record(
            canon_class_cid=bytes([k + 1]) * 32,
            semsig=[k + 1] * 16,
            anchor_lsh64=0x100 + k,
            canon_key=0x200 + k,
            admitted_epoch=1,
            eff_depth_q10=1024,
            bridge_flow_q10=2048 + k * 64,
            mdl_gain_q10=4096 + k * 128,
            sat_popcount=256,
            def_mask=0xFFFFFFFF,
            param_shape=(k & 3) << 28,
            dyn_desc=1,
            family_id=k % 5,
            archive_flags=AISLOT_FLAG_ARCHIVE_S | AISLOT_FLAG_ARCHIVE_T,
            compact_payload=bytes([k]) * 32,
        )
        for k in range(20)
    )
    b3 = p.emit_batch(epoch=2, batch_size=64, aislot_image=fake_slots)
    modes = {s.op_mode for s in b3.slots}
    assert OP_MODE_MUTATE_PARAM in modes and OP_MODE_COMPOSE in modes and OP_MODE_BLIND_GEN in modes

    p_dup = ProposerV0(0xACFF8462B46A4094)
    b1_dup = p_dup.emit_batch(epoch=1, batch_size=32)
    assert b1_dup.batch_cid == b1.batch_cid
    print(f"proposer_v0 self-test PASS: batch_cid={b1.batch_cid.hex()[:16]}... modes={sorted(modes)}")
