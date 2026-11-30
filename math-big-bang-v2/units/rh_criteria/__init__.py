"""Frontier Track `RH-Min`: Positivity Criteria, Carry-Dictionary & Beurling Litmus Engine.

Clean-Sheet Master Plan v3.4 (Phase 3 Wave 1).
100% Zero-Float Cert-Plane Compliant (`axiom_mask = 0x0000`, `caps = 0`).

Scope Disclaimer: NO route to RH is claimed. Finite-width positivity matrices, finite-index
Li/Lagarias/Robin checks, carry-defect statistics, and Beurling falsifier results say nothing
about the location of Riemann zeta zeros.
"""

from .weil_positivity import (
    MAGIC_WEIL,
    WEIL_PAPER_INPUTS,
    build_weil_slabs,
    compute_weil_toeplitz_dball,
    run_weil_delta_mdl_benchmark,
)
from .li_lagarias_robin import (
    MAGIC_LAGARIAS_ROBIN,
    MAGIC_LI,
    build_li_lagarias_robin_slabs,
    compute_li_coefficients_dball,
)
from .carry_dictionary import (
    HSACO_RH_CARRY,
    run_carry_dictionary_gpu_suite,
)
from .beurling_falsifier import (
    run_beurling_litmus_suite,
)

__all__ = [
    "HSACO_RH_CARRY",
    "MAGIC_LAGARIAS_ROBIN",
    "MAGIC_LI",
    "MAGIC_WEIL",
    "WEIL_PAPER_INPUTS",
    "build_li_lagarias_robin_slabs",
    "build_weil_slabs",
    "compute_li_coefficients_dball",
    "compute_weil_toeplitz_dball",
    "run_beurling_litmus_suite",
    "run_carry_dictionary_gpu_suite",
    "run_weil_delta_mdl_benchmark",
]
