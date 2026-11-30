"""Unit tests for strictly-causal feature encoding invariance & offline/online parity.

Verifies:
1. `proposers.train.lakatos_selfplay.encode_mtraj_record_features` and
   `hunts.hunt_c_alien.retrain_int8.encode_mtraj_record_i8` are strictly invariant to
   post-hoc ground-truth fields (`delta_mdl_q10`, `action_outcome`, `FLAG_NEGATIVE_ACTION`).
2. Offline `.mtraj` feature encoding and online `AISlot` feature encoding
   (`proposers.wmma_proposer.encode_aislot_features_i8`) produce byte-for-byte identical
   64-byte `int8` feature vectors for matching causal inputs.
"""

from __future__ import annotations

import struct
import sys
import unittest
from pathlib import Path
from typing import Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from hunts.hunt_c_alien import retrain_int8  # noqa: E402
from proposers import mtraj_io  # noqa: E402

from proposers import wmma_proposer as WP  # noqa: E402
from proposers.train import lakatos_selfplay  # noqa: E402


def _make_record(
    *,
    delta_mdl_q10: int,
    action_outcome: int,
    flags: int,
    family_id: int = 2,
    work_id: int = 17,
    canon_key: int = 0x1122334455667788,
    epoch: int = 5,
    candidate_cid: bytes = b"\xAB" * 32,
) -> mtraj_io.MtrajRecord:
    return mtraj_io.MtrajRecord(
        traj_seq=1,
        seed_u64=42,
        epoch=epoch,
        work_id=work_id,
        proposal_batch_cid=b"\x01" * 32,
        candidate_cid=candidate_cid,
        mpay_offset=0,
        mpay_len=8,
        mpay_shard_id=0,
        delta_mdl_q10=delta_mdl_q10,
        action_outcome=action_outcome,
        family_id=family_id,
        flags=flags,
        canon_key=canon_key,
        record_mac64=0,
    )


def _semsig_word_with_popcount(pc: int) -> int:
    if pc <= 0:
        return 0
    if pc >= 64:
        return 0xFFFFFFFFFFFFFFFF
    return (1 << pc) - 1


class TestCausalFeatureInvariance(unittest.TestCase):
    def test_invariant_to_posthoc_ground_truth_fields(self) -> None:
        payload = bytes((10, 20, 30, 40, 50, 60, 70, 80))

        rec_pos = _make_record(
            delta_mdl_q10=16384,
            action_outcome=8,
            flags=0,
        )
        rec_neg = _make_record(
            delta_mdl_q10=-8192,
            action_outcome=1,
            flags=mtraj_io.FLAG_NEGATIVE_ACTION,
        )
        rec_zero = _make_record(
            delta_mdl_q10=0,
            action_outcome=5,
            flags=mtraj_io.FLAG_NEGATIVE_ACTION | 0x4,
        )

        # lakatos_selfplay int8 encoder
        f_ls_pos = lakatos_selfplay.encode_mtraj_record_features(
            rec_pos, payload, op_mode_hint=3, flags_hint=1
        )
        f_ls_neg = lakatos_selfplay.encode_mtraj_record_features(
            rec_neg, payload, op_mode_hint=3, flags_hint=1
        )
        f_ls_zero = lakatos_selfplay.encode_mtraj_record_features(
            rec_zero, payload, op_mode_hint=3, flags_hint=1
        )

        b_ls_pos = f_ls_pos.tobytes()
        self.assertEqual(len(b_ls_pos), 64)
        self.assertEqual(b_ls_pos, f_ls_neg.tobytes())
        self.assertEqual(b_ls_pos, f_ls_zero.tobytes())

        # retrain_int8 bytes encoder
        f_rt_pos = retrain_int8.encode_mtraj_record_i8(
            rec_pos, payload, op_mode_hint=3, flags_hint=1
        )
        f_rt_neg = retrain_int8.encode_mtraj_record_i8(
            rec_neg, payload, op_mode_hint=3, flags_hint=1
        )
        f_rt_zero = retrain_int8.encode_mtraj_record_i8(
            rec_zero, payload, op_mode_hint=3, flags_hint=1
        )

        self.assertEqual(len(f_rt_pos), 64)
        self.assertEqual(f_rt_pos, f_rt_neg)
        self.assertEqual(f_rt_pos, f_rt_zero)

        # Exact byte parity between lakatos_selfplay, retrain_int8, and wmma_proposer
        f_wp = WP.encode_mtraj_record_causal_i8(
            rec_pos, payload, op_mode_hint=3, flags_hint=1
        )
        self.assertEqual(b_ls_pos, f_rt_pos)
        self.assertEqual(f_rt_pos, f_wp)

    def test_offline_online_causal_encoder_parity(self) -> None:
        """Verify identical 64-byte features between offline causal encoder and online AISlot encoder."""
        family_id = 3
        stratum = 2
        canon_key = 0x0F1E2D3C4B5A6978
        epoch = 4
        def_mask = 0x00FF00FF
        dyn_desc = 0x12345678
        param_shape = (stratum << 28) | 0x0000ABCD
        payload_8b = struct.pack("<II", dyn_desc, param_shape)
        semsig_pcs: Tuple[int, ...] = tuple((16 + i) for i in range(16))
        semsig_words = tuple(_semsig_word_with_popcount(pc) for pc in semsig_pcs)
        semsig_densities = [((pc * 4) - 128) for pc in semsig_pcs]

        slot = WP.P0.ParsedAISlot(
            slot_idx=0,
            canon_class_cid=b"\x02" * 32,
            semsig=semsig_words,
            anchor_lsh64=0xDEAD,
            canon_key=canon_key,
            admitted_epoch=epoch,
            eff_depth_q10=1536,
            bridge_flow_q10=1024,
            mdl_gain_q10=4096,
            sat_popcount=192,
            def_mask=def_mask,
            param_shape=param_shape,
            dyn_desc=dyn_desc,
            family_id=family_id,
            archive_flags=WP.P0.AISLOT_FLAG_ARCHIVE_T,
            deg_in=0,
            deg_out=0,
            compact_payload=b"",
        )
        lsh_freq = {0xDEAD: 2}

        online_bytes = WP.encode_aislot_features_i8(
            slot, lsh_freq, op_mode_hint=2, flags_hint=5
        )
        unified_bytes = WP.encode_causal_features_i8(
            family_id=family_id,
            stratum=stratum,
            canon_key=canon_key,
            mdl_gain_q10=4096,
            bridge_flow_q10=1024,
            eff_depth_q10=1536,
            sat_popcount=192,
            rarity=512,
            arch_val=80,
            epoch=epoch,
            def_mask_popcount=def_mask.bit_count(),
            semsig_densities=semsig_densities,
            payload_8b=payload_8b,
            op_mode_hint=2,
            flags_hint=5,
        )
        self.assertEqual(len(online_bytes), 64)
        self.assertEqual(online_bytes, unified_bytes)


if __name__ == "__main__":
    unittest.main()
