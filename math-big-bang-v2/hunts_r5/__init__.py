"""Round-5 3-Slot World-Record Sprint Package (`hunts_r5`).

Dedicated pure-silicon Round-5 GPU slots (zero floats, zero-axiom Module-A dual-CCX
certification, strict per-`run_id` isolation, and 7-field cryptographic receipt binding):

  * Slot 0 (`hunt_id = 1`, `ramsey_wr`): Dedicated Ramsey World-Record Hunter
  * Slot 1 (`hunt_id = 2`, `sbox_wr`): Dedicated Multi-Basis AES & S-Box World-Record Hunter
  * Slot 2 (`hunt_id = 3`, `etp_native`): ETP Sharp n=8..16 Magma + Bool7 MC + BV Hunter
"""

from __future__ import annotations

from pathlib import Path
from typing import Tuple

ROUND: int = 5
HUNT_NAMES: Tuple[str, ...] = ("ramsey_wr", "sbox_wr", "etp_native")
R5_OUT_ROOT: Path = Path(r"E:\math-big-bang-v2\hunts_r5")
