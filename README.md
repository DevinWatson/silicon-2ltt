# `silicon-2ltt`

[![CI](https://github.com/DevinWatson/silicon-2ltt/actions/workflows/ci.yml/badge.svg)](https://github.com/DevinWatson/silicon-2ltt/actions/workflows/ci.yml)

Pure-silicon two-level type theory (`2LTT-SILICON-A`) with deterministic 64-bit `SilVM-0` register reflection, dual independent `C99 == no_std Rust` proof checkers, a zero-Mathlib Lean 4.36.0 soundness proof + binary `.slab` -> Lean 4 certificate bridge, and goal-directed extremal combinatorics / flag-algebra / circuit certification pipelines.

## Core Architecture

- **Module A (`2LTT-SILICON-A`, `caps = 0`, opcodes `0x01..0x70`)**: Stratified fibrant (`F`) / strict (`S`) two-level type theory with bounded universes, Large-Index Hybrid `IW`, stratified equality (`IdF`/`Jf` vs `EqS`/`Js`/`Ks`), and deterministic 64-bit `Word64` / `WordSlice` / `SilVM-0` reflection ([`math-big-bang-v2/spec/2LTT-SILICON-A.md`](math-big-bang-v2/spec/2LTT-SILICON-A.md), [`math-big-bang-v2/spec/SLIR-v3.md`](math-big-bang-v2/spec/SLIR-v3.md)).
- **Dual Independent Checkers (`C99 == no_std Rust`)**:
  - C99: [`math-big-bang-v2/check/siv3_check.c`](math-big-bang-v2/check/siv3_check.c) (`-std=c99 -O2 -Wall -Wextra -Werror`, zero floating-point instructions).
  - Rust: [`math-big-bang-v2/crates/siv3-kernel/`](math-big-bang-v2/crates/siv3-kernel/) (`#![no_std]`, `#![forbid(unsafe_code)]`, zero external dependencies) + `siv3-wire` + `siv3-cli`.
- **Zero-Mathlib Lean 4.36.0 Metatheory & `.slab` -> Lean 4 Bridge**:
  - [`math-big-bang-v2/metatheory_lean4/`](math-big-bang-v2/metatheory_lean4/) proves constructive semantic soundness and relative consistency (`silicon_2ltt_a_consistent`, zero `Classical.choice`, zero `sorry`, zero warnings under `lake build --wfail`) for `2LTT-SILICON-A` and all 30 primitive silicon axioms (`0x53..0x70`).
  - [`math-big-bang-v2/tools/export_slab_to_lean4.py`](math-big-bang-v2/tools/export_slab_to_lean4.py) parses binary Module-A `.slab` slabs directly into [`Silicon2LTT/ExportedCerts.lean`](math-big-bang-v2/metatheory_lean4/Silicon2LTT/ExportedCerts.lean) (8 flagship golden slabs / 32 items verified semantically valid with `#print axioms <= [propext, Quot.sound]`).
  - [`Silicon2LTT/TournamentInducibility.lean`](math-big-bang-v2/metatheory_lean4/Silicon2LTT/TournamentInducibility.lean) + [`math-big-bang-v2/units/tourn5_exact/`](math-big-bang-v2/units/tourn5_exact/) prove all **6 exact rational 5-vertex tournament asymptotic inducibilities** (`T5_00 = 1`, `T5_04 = 5/16`, `T5_06 = 15/128`, `T5_08 = 3/8`, `T5_09 = 1/16`, `T5_11 = 1/16`, plus the `12/12`-sharp `T5_06` quasirandomness-forcing SOS identity) end-to-end in both `SLIR-v3` `.slab` binaries and zero-Mathlib Lean 4.36.0 (`all_six_exact_5vertex_tournament_inducibilities`, zero `Classical.choice`, zero `sorry`).
- **Goal-Directed Combinatorics, Circuits & Flag-Algebra Certification**:
  - [`math-big-bang-v2/hunts_r2/`](math-big-bang-v2/hunts_r2/), [`hunts_r3/`](math-big-bang-v2/hunts_r3/), [`hunts_r5/`](math-big-bang-v2/hunts_r5/), and [`novel_targets_20261124/`](math-big-bang-v2/novel_targets_20261124/) cover bilinear tensor rank (`GF(2)`, `Z`, `F_3`), Boolean/S-box straight-line programs (`SBOXSLP5`), equational magma sharpness, constant-weight binary codes `A(n, d, w)` (annotated against August 2026 Rosin & Echols `arXiv:2608.13906`), Ramsey/Schur witnesses, and exact rational tournament flag-algebra SDP certificates.
- **Visualizer & v1 Archive**:
  - [`math-big-bang-v2-visualizer/`](math-big-bang-v2-visualizer/): read-only `127.0.0.1` local explorer separating `Strict Improvement Over Literature` from `Certified Known Bound / Calibration`.
  - [`silicon-big-bang-20261118/`](silicon-big-bang-20261118/): archived v1 GPU + Lean 4 arithmetic certification history (including Summits 5–6).

## Component Status & Scope

- **Archived / Deprecated (`Hunt C` / `SILICON-GENESIS` / `WMMAProposer`)**: `proposers/wmma_proposer.py`, `proposers/train/lakatos_selfplay.py`, and `hunts/hunt_c_alien/retrain_int8.py` are archived research prototypes (their feature encoders are unified and strictly causal, regression-tested in `tests/test_causal_feature_invariance.py`).
- **Frozen Arithmetic Benchmarks (Finite-`N` RH Positivity Tracks)**: All finite-`N` Weil/Barner–Weil, NBBD/Vasyunin, Li, Lagarias–Robin, and Hermitian Gershgorin tracks across `math-big-bang-v2` and `silicon-big-bang-20261118` are frozen fixed-width arithmetic benchmarks and make no analytic claim regarding the zeros of `zeta(s)` or `L(s, chi)`.
- **Experimental Opt-In (Module B Cubical, `caps = 1`)**: [`math-big-bang-v2/check_b/siv3_cubical_check.c`](math-big-bang-v2/check_b/siv3_cubical_check.c) and [`math-big-bang-v2/crates/siv3-cubical/`](math-big-bang-v2/crates/siv3-cubical/) (`#![no_std]`, `#![forbid(unsafe_code)]`) are experimental opt-in extensions; Module A (`caps = 0`) is the mechanized soundness target.

## Quick Verification (Linux / macOS)

```bash
# 1. C99 dual checkers + golden G001.slab R_N parity
gcc -std=c99 -O2 -Wall -Wextra -Werror -o /tmp/siv3_check math-big-bang-v2/check/siv3_check.c
gcc -std=c99 -O2 -Wall -Wextra -Werror -o /tmp/siv3_cubical_check math-big-bang-v2/check_b/siv3_cubical_check.c
/tmp/siv3_check verify math-big-bang-v2/units/golden/G001.slab --nonce 00000000000000000000000000000000
/tmp/siv3_cubical_check verify math-big-bang-v2/units/golden/G001.slab --nonce 00000000000000000000000000000000

# 2. Rust workspace + siv3-cubical release tests
(cd math-big-bang-v2 && CARGO_TARGET_DIR=/tmp/siv3-target cargo test --workspace --release)
(cd math-big-bang-v2 && CARGO_TARGET_DIR=/tmp/siv3-target cargo test --manifest-path crates/siv3-cubical/Cargo.toml --release)

# 3. Verifier Tier-0 self-test (26/26 canaries) & causal encoder invariance tests
(cd math-big-bang-v2 && python3 -B verify_v3.py --self-test && python3 -B -m unittest -v tests/test_causal_feature_invariance.py)

# 4. Lean 4.36.0 metatheory & exported .slab certificates (0 sorry, 0 warnings)
(cd math-big-bang-v2/metatheory_lean4 && lake build --wfail)
```

## License

Dual-licensed under either of:

- Apache License, Version 2.0 ([`LICENSE-APACHE`](LICENSE-APACHE))
- MIT License ([`LICENSE-MIT`](LICENSE-MIT))

at your option.
