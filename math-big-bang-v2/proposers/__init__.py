"""Zero-Float Online Proposers & `.mtraj`/`.mpay` Trajectory I/O (Plan v3.3).

Hard Cert-Plane Laws:
  * Strictly ZERO floats anywhere in online `proposers/` modules.
  * NEVER imports `proposers.train` or `atlas.posthoc_tags`.
"""

from __future__ import annotations

from . import mtraj_io, proposer_v0

__all__ = [
    "mtraj_io",
    "proposer_v0",
]
