# `SELFPLAY_3A.md` — Lakatos Prover/Falsifier PFSP Anti-Collusion Self-Play & Blinded Benchmark Protocol (v3.4)

**Status:** ACTIVE FOR PHASE 3 WAVE 1 (`math-big-bang-v2`, Clean-Sheet Master Plan v3.4)
**Offline Trainer Sandbox:** `proposers/train/` (float QAT permitted ONLY here; strictly write-jailed to `E:\math-big-bang-v2\train_out\` and enforced by `verify_v3.py` Tier-1 `TRAIN_WRITE_JAIL`)
**Online Evaluator & Benchmark:** `proposers/wmma_proposer.py`, `tests/test_wmma_int8_3a.py` -> `evidence/step3a_wmma_selfplay.json`

---

## 1. Zero-Leakage Boundary & Write-Jail Law

1. **Strict Write-Jail (`verify_v3.py` Tier 1):** Every file under `proposers/train/` is audited by `verify_v3._check_train_write_jail`:
   - Zero writes anywhere outside `E:\math-big-bang-v2\train_out\`.
   - Zero string literals referencing forbidden repository paths (`evidence/`, `units/`, `check/`, `crates/`, `atlas/`, `spec/`, `kernels/`, `archive-v1/`).
   - Zero imports from `proposers.train` are allowed anywhere on the Cert/Discovery Plane (`IMPORT_DAG_VIOLATION` in Tier 1).
2. **Strict Holdout Isolation:**
   - `proposers/train/` NEVER reads `atlas/posthoc_tags.py`, holdout definitions, or post-hoc classification outputs.
   - All training signals originate strictly from read-only `.mtraj`/`.mpay` trajectories (`E:\math-big-bang-v2\mtraj\`) and genuine opposite-CCX Ring-2 `DeltaMDL` proof-compression rewards.

---

## 2. Offline `.mtraj` Ingestion & Ring-2 `DeltaMDL` Reward Grounding

### 2.1 Real `.mtraj` / `.mpay` Read-Only Ingestion
The trainer reads MAC-verified `128 B` `.mtraj` records (`MTRAJ-v1.md`) across `E:\math-big-bang-v2\mtraj\seed_*\traj_*_joined.mtraj` (and associated `.mpay` negative-action payload frames):
- Positive records (`ADMIT_ARCHIVE_S`, `ADMIT_ARCHIVE_T`, `ADMIT_ARCHIVE_P`, `ADMIT_ALIEN_NOVEL`) supply joined `delta_mdl_q10 > 0` targets for the **Prover**.
- Negative records (`REJECT_GEN`, `REJECT_GPSYNC`, `REJECT_EGRAPH`, `REJECT_MODEL_LT2`, `REJECT_RING2`, `FLAG_NEGATIVE_ACTION = 1`) supply counterexample failure-mode targets (`delta_mdl_q10 < 0`) for the **Falsifier**.

### 2.2 Opposite-CCX Ring-2 `DeltaMDL` Proof-Compression Rewards
Every self-play campaign executes concrete Ring-2 proof-compression verification episodes (storing ephemeral `.slab` files strictly under `E:\math-big-bang-v2\train_out\tmp_ring2\`):
- Evaluates uncompressed vs. consolidated `.slab` proofs through BOTH `E:\math-big-bang-v2\bin\c99\siv3_check_gcc_o2.exe` (CCX mask `0x00ff`) and `E:\math-big-bang-v2\cargo-target\release\siv3.exe` (CCX mask `0xff00`) with a fresh 128-bit CSPRNG `--nonce`.
- Awards exact integer `DeltaMDL` proof-compression reward:

```math
R _ {\Delta \mathrm{MDL}} = 1024 \cdot (N _ {\mathrm{before}} - N _ {\mathrm{after}}) \quad \text{iff } R _ N^{\mathrm{C99}} = R _ N^{\mathrm{Rust}} \ \land \ \mathrm{ClaimCID} _ {\mathrm{after}} = \mathrm{ClaimCID} _ {\mathrm{before}}
```

Any Ring-2 rejection or `ClaimCID` drift yields `0` compression reward and triggers a hard failure in training validation.

---

## 3. Lakatos Prover vs. Falsifier PFSP Anti-Collusion League

To prevent degenerate co-adaptation where a Prover and Falsifier mutually collude on trivial actions, training runs a **Prioritized Fictitious Self-Play (PFSP)** league (Vinyals et al., 2019; Lakatos proof-and-refutation game):

1. **Dual `2.2M`-Parameter Networks (`64 -> 1024 -> 1024 -> 1024 -> 32`, QAT `INT8_Q16`):**
   - **Prover $P _ \theta$:** Maps 64-dim signed `int8` context features to action logits (`op_mode`, `family_id`, `stratum`, mutation flags) plus predicted `DeltaMDL` value head.
   - **Falsifier $F _ \phi$:** Maps identical 64-dim context features to failure-class logits (`REJECT_*` vs. `ADMIT_*`) and adversarial refutation risk score.
   - Quantization-Aware Training (QAT) inserts Straight-Through Estimator `INT8_Q16` fake quantization on every linear layer during forward/backward updates so exported `INT8_Q16` `.mweights` preserve trained ranking accuracy.
2. **League Pool & PFSP Matchmaking:**
   - Stores historical checkpoint snapshots $\{P _ 0, P _ 1, \dots, P _ t\}$ and $\{F _ 0, F _ 1, \dots, F _ t\}$, plus a **frozen anchor opponent** grounded directly on the immutable `.mtraj` ground-truth labels and Ring-2 `DeltaMDL` verifier.
   - Opponent sampling weights follow quadratic hard-opponent prioritization:
     ```math
     w _ i \propto (1 - p _ {\mathrm{win}}(P _ t, F _ i))^2
     ```
     forcing the Prover to beat its hardest historical Falsifiers and forcing the Falsifier to track the hardest historical Provers.
3. **Explicit Anti-Collusion Gate (Strict 80/20 Held-Out Validation Split):**
   - Original `.mtraj` records are partitioned deterministically BEFORE augmentation via `BLAKE3_u64("SG3:SPLIT8020", seed_u64 || traj_seq) % 5 == 0` into an 80% training/calibration split and an unseen 20% held-out validation split (zero augmented twin leakage).
   - At the end of training, the exported quantized `INT8_Q16` Prover $P _ {\mathrm{final}}$ and Falsifier $F _ {\mathrm{final}}$ are evaluated in pure integer arithmetic strictly on the unseen 20% held-out validation split (never in-sample and never only against each other!).
   - Asserts `final_prover_anchor_acc_bps >= 7500` and `final_falsifier_anchor_acc_bps >= 7500` (with strict improvement over initial untrained snapshots `P_0`, `F_0`), guaranteeing non-collusive out-of-sample generalization.

---

## 4. Honest Blinded Live RX 7900 XTX Benchmark & Scaling Protocol

Executed live in `tests/test_wmma_int8_3a.py` (`--check-only` read-only default; `--write-receipt` writes `evidence/step3a_wmma_selfplay.json`):

1. **Blinded Matched-Budget Comparison (`WMMAProposer` vs. `ProposerV0` vs. Uniform Random):**
   - Identical pre-registered seed (`BENCH_V3_ALPHA_SEED[0]`), identical logical work budget (`epochs x work_per_epoch`), identical `bb3_genesis.hsaco` + `bb3_lattice_bridge.hsaco` evaluator, and identical Ring-2 `Spec_AtlasWitness` opposite-CCX certification (`siv3_check_gcc_o2.exe == siv3.exe`).
   - Reports exact honest integer metrics (`ring2_verified_classes`, `gate_t_unique_count`, `mean_mdl_q10`, `top_mdl_q10`, `wmma_vs_random_bps`, `wmma_vs_v0_bps`, zero float-strings).
2. **Local RX 7900 XTX Scaling Check (Master Plan v3.4 Playbook Rule #6):**
   - Measures exact pure-integer discovery + WMMA inference throughput and Ring-2 yield across two orders of magnitude: **`10^4` (`10,240`)** vs. **`10^5` (`102,400`)** evaluations on the local RX 7900 XTX under `GpuSlotLease` (`<= 6 GiB` VRAM/slot).
   - Records wall time (`ns`), `evals_per_sec`, `wmma_gops_equiv`, peak VRAM bytes, and honest scaling monotonicity without extrapolating claims beyond finite benchmark data.

---

## 5. Paper Inputs & Scope Boundary

- **Paper Inputs:**
  1. Lakatos (1976), *Proofs and Refutations* — conceptual Prover/Falsifier dialectic (algorithmic heuristic; zero proof claims).
  2. Vinyals et al. (2019), *Grandmaster level in StarCraft II using multi-agent reinforcement learning* — PFSP league opponent prioritization (algorithmic heuristic; evaluated empirically via frozen Ring-2 anchor).
  3. Jacob et al. (2018), *Quantization and Training of Neural Networks for Efficient Integer-Arithmetic-Only Inference* — integer QAT & fixed-point dyadic re-quantization (verified bit-exact on `gfx1100` `v_wmma_i32_16x16x16_iu8` vs. CPU integer replay).
- **Scope Disclaimer:** Phase-3A `INT8` WMMA self-play is a pure-silicon search & proof-compression accelerator. Neural proposals are untrusted hints until certified by the Dual Clean-Room CPU Ring-2 TCB (`C99 == Rust` on opposite L3 CCXs). Finite benchmark improvements say nothing about open conjectures or Riemann zeta zeros.
