"""Frontier Track `PvsNP`: Native Module-A Complexity Core, 3-Barrier Guard & Rungs 1-3 Engine.

Clean-Sheet Master Plan v3.4 (Phase 3 Wave 1 — `2LTT-Silicon` x `SILICON-GENESIS`).
100% pure-integer Cert-Plane package (zero floats, zero `bench/` imports, `axiom_mask = 0x0000`).
"""

from __future__ import annotations

from .circuit_mod_a import (
    BASIS_B2,
    BASIS_MON,
    BASIS_U2,
    C99_BIN,
    FRONTIER_OUT_DIR,
    PVSNP3ST_MAGIC,
    PVSNPCKT_MAGIC,
    PVSNPGEL_MAGIC,
    RUST_BIN,
    CompPrelude,
    CircuitCore,
    build_rung1_circuit_slabs,
    pack_circuit_slice,
    pack_gate_elim_slice,
    pack_sat3_slice,
    verify_opposite_ccx_parity,
)

__all__ = [
    "BASIS_B2",
    "BASIS_U2",
    "BASIS_MON",
    "C99_BIN",
    "RUST_BIN",
    "FRONTIER_OUT_DIR",
    "PVSNPCKT_MAGIC",
    "PVSNP3ST_MAGIC",
    "PVSNPGEL_MAGIC",
    "CompPrelude",
    "CircuitCore",
    "pack_circuit_slice",
    "pack_sat3_slice",
    "pack_gate_elim_slice",
    "verify_opposite_ccx_parity",
    "build_rung1_circuit_slabs",
]
