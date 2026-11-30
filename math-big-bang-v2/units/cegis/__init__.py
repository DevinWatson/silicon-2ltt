"""Phase 3C `IW-CEGIS-EG` Inductive Dominoes & Predicative `IM-CO-CEGIS` Coinductive Bisimulation.

Spec: `spec/CEGIS_COINDUCTION_3C.md`, `spec/SEMANTIC_ORACLE_GATE.md` §§3.5, 4.
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`).
"""

from __future__ import annotations

from . import im_co_cegis
from . import iw_cegis_eg

__all__ = ["iw_cegis_eg", "im_co_cegis"]
