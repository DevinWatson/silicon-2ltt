"""4-Plane, 5-Zoom Pure-Silicon Mathematical Atlas (Plan v3.3).

Hard Cert-Plane Laws:
  * Strictly ZERO floats anywhere in this package.
  * NEVER imports `atlas.posthoc_tags` (strictly subprocess-isolated!) or `proposers.train`.
"""

from __future__ import annotations

from . import alien_cards, atlas_store, mih_index, ring2_cert, tarjan_fca, wl_canon

__all__ = [
    "alien_cards",
    "atlas_store",
    "mih_index",
    "ring2_cert",
    "tarjan_fca",
    "wl_canon",
]
