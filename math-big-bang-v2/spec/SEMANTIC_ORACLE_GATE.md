# `SEMANTIC_ORACLE_GATE.md` — Anti-"Verified Garbage" & Independent Cross-Oracle Contract (v3.3)

**Status:** FROZEN FOR STEP 1A (`math-big-bang-v2`, Plan v3.3)
**Invoked By:** `verify_v3.py` Tier 4 in Phases `2A`, `2B`, and `3C` via clean-room `tests/oracles/`.
**Isolation Law:** `tests/oracles/` runs strictly **off the Cert Plane** (and may use host-installed `python-flint 0.9.0` and `sympy 1.14.0` strictly as independent external cross-oracles). Cert-Plane modules (`check/`, `crates/`, `units/`, `atlas/`, `gpu_runtime.py`, `run_bb3_genesis.py`, online `proposers/`) MUST NEVER import `tests.oracles`, `flint`, or `sympy`.

---

## 1. Threat Model — "Verified Garbage"

Dual-CPU Ring-2 `R _ N` parity (`Checker A C99 == Checker B Rust`) at `axiom_mask = 0x0000` certifies only that a `.slab` proof term is well-typed under `2LTT-Silicon` Module A. It does **not** by itself rule out **Verified Garbage**: a reflective `SilVM-0` checker whose accompanying `Spec` `DEF` is vacuous, mis-quantified, off-by-one, or misaligned with raw mathematical inputs.

To make Verified Garbage mathematically uncheatable, every reflective checker and infinite engine MUST pass **three independent gates**:
1. **Ring-2 Module-A `Spec(bad) -> Empty` Proofs (`axiom_mask = 0x0000`)** — internal anti-vacuity;
2. **Clean-Room Raw-Input `WORD_SLICE_LIT` Re-Decoders & Host Cross-Oracles (`tests/oracles/`)** — external semantic fidelity;
3. **20-Mutant Semantic Kill Gate (`20 / 20` Killed)** — proving the oracle suite actually catches semantic bugs that still pass Ring-2 `R _ N` parity!

---

## 2. Gate 1 — Mandatory Ring-2 Module-A `Spec(bad) -> Empty` Proofs (`axiom_mask = 0x0000`)

Every reflective checker family MUST ship valid positive proofs **AND** Ring-2-verified Module-A proofs (`axiom_mask = 0x0000`, `caps = 0`, `C99 == Rust` bit-exact `R _ N`) of **`Spec(bad) -> Empty`** on concrete false instances. Because any vacuous `Spec` cannot entail `Empty`, these proofs mathematically eliminate vacuous specifications.

| Family | Phase | Negative Proof ID | Required Ring-2 Theorem (`axiom_mask = 0x0000`) | Failure Class Eliminated |
| :--- | :-: | :--- | :--- | :--- |
| **`G-PSYNC-REL`** | `2A` | `ANTI-VAC-GPSYNC-1` | `Spec _ GPSYNC(BinNat _ add, BinNat _ xor) -> Empty` via concrete carry trace `0b11 + 0b01 = 0b100 != 0b10` | Missing `BinNat` carry-flush / truncated stream denotation |
| **`G-PSYNC-REL`** | `2A` | `ANTI-VAC-GPSYNC-2` | `Spec _ GPSYNC(COMP(f, g), COMP(g, f)) -> Empty` on non-commuting Mealy transducers `f, g` | Reversed `COMP` operand order in `denote` |
| **`G-PSYNC-REL`** | `2A` | `ANTI-VAC-GPSYNC-3` | `Spec _ GPSYNC(lag _ 16 _ or _ stutter _ bot) -> Empty` (`lag = 16 > 15` / infinite `⊥`-stutter) | Lag cap bypass / unproductive `⊥`-stutter |
| **`S1024`** | `2A` | `ANTI-VAC-S1024-1` | `Spec _ S1024(W _ indef) -> Empty` on $W = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$ (padded to $1024 \times 1024$) via signed witness $c = (1, -1, 0, \dots, 0)^T$ ($c^T W c = -2 < 0$) | Unsigned `Nat`/`Word64` quantifier or `j < i`-only off-diagonal bug |
| **`S1024`** | `2A` | `ANTI-VAC-S1024-2` | `Spec _ S1024(W _ asym _ or _ wrap) -> Empty` on asymmetric $W _ {0,1} \neq W _ {1,0}$ and `Word64`-wraparound trap matrix | Missing symmetry check / 64-bit modular wraparound |
| **`LRAT`** | `2A` | `ANTI-VAC-LRAT-1` | `Spec _ LRAT _ UNSAT(cnf _ sat) -> Empty` via explicit Boolean assignment $\sigma$ with `eval _ cnf(cnf _ sat, σ) = true` | Flipped literal polarity / off-by-one DIMACS indexing / vacuous `eval _ cnf` |
| **`EProof`** | `2B` | `ANTI-VAC-EPROOF-1` | `Spec _ EProof(AssocOnly, a * b = b * a) -> Empty` via 2-element left-zero semigroup `x * y = x` | Applying AC commutativity to associative-only ops |
| **`EProof`** | `2B` | `ANTI-VAC-EPROOF-2` | `Spec _ EProof(ACOnly, x * x = x) -> Empty` via $(\mathbb{Z} _ 2, +)$ witness | `ACBagPool` set-dedup injecting false idempotence |
| **`EProof`** | `2B` | `ANTI-VAC-EPROOF-3` | `Spec _ EProof(PartialDiv, unguarded _ 1 _ div _ 0) -> Empty` + cross-sort `INST` rejection | `DefMask` guard bypass / cross-sort substitution |
| **`EProof`** | `2B` | `ANTI-VAC-EPROOF-4` | `Spec _ EProof(Fredkin, swapped _ outputs) -> Empty` (`CSWAP(0, 1, 0) = (0, 1, 0) != (0, 0, 1)`) | Unordered multi-output hyperedge wire matching |
| **`ContinuumCert`** | `3C` | `ANTI-VAC-CONT-1` | Explicit Ring-2 `RealIM` inhabitance proofs for `0`, `-1`, `1/3`, and `sqrt(2)` (nested Cauchy `DBall<L>` witnesses) | Empty/dyadic-only `RealIM` making universal claims vacuous |
| **`ContinuumCert`** | `3C` | `ANTI-VAC-CONT-2` | `Spec _ Continuum(1 + 2^{-600} <= 1) -> Empty` across `L ∈ {1, 2, 4, 8}` | Missing `+1` ULP sticky bit when right-shift $d \ge 64 \cdot L$ |
| **`ContinuumCert`** | `3C` | `ANTI-VAC-CONT-3` | `Spec _ ChartCover(gapped _ cover) -> Empty` ($\delta _ {ij} < 0$) and `Spec _ BanachRadii(r _ star _ le _ 0) -> Empty` | Missing chart-overlap check / non-positive Banach radius |

---

## 3. Gate 2 — Clean-Room Raw-Input Re-Decoders & Independent Cross-Oracles (`tests/oracles/`)

### 3.1 Clean-Room `WORD_SLICE_LIT` Byte-Exact Re-Decoding
For every certified `.slab` in Phases 2A, 2B, and 3C:
1. A clean-room parser in `tests/oracles/` reads the **original raw external artifact** (`.cnf`, `.lrat`, integer matrix table, Mealy/wiring DAG spec, E-graph problem, or dyadic ball input) without importing any code from `units/` or `proposers/`.
2. It independently encodes the raw input into the canonical `WordSlice` byte representation frozen by the problem schema.
3. It reads the certified `.slab` Zone-A `WordSliceArena` directly and asserts **byte-for-byte equality** (`raw_reencoded_slice == slab_word_slice_lit`).
4. Any discrepancy halts CI even if Dual-CPU Ring-2 `R _ N` parity returned `OK`.

### 3.2 `DBall<L>` Independent `python-flint 0.9.0` (`flint.arb`) Cliff Suite (`10^4` Cases, Phase 3C)
Host runtime verified: `python-flint 0.9.0` (`flint.arb`, `flint.fmpz_mat`, `flint.fmpq`) and `sympy 1.14.0`.

- **Frozen `DBall<L>` Binary Word Layout ($L \in \{1, 2, 4, 8\}$):**
  - `w0: u64` packs `[e _ m: i30 (bits 0..29) | sign: 1 (bit 30) | trap: 1 (bit 31) | e _ r: i30 (bits 32..61) | log2 _ L: 2 (bits 62..63)]`.
  - Mandatory explicit `i30` two's-complement sign extension (`if (x & (1 << 29)): x -= (1 << 30)`), clamping valid exponents to $|e _ m|, |e _ r| \le 2^{28}$ (setting `trap = 1` outside bounds).
  - `w1: u64 = r _ m` (unsigned 64-bit radius mantissa), `w2..w{L+1}: u64 = m[0..L-1]` (unsigned $64 L$-bit little-endian center mantissa).
  - **Mandatory Sticky-Bit Law:** Because `SilVM-0` defines `w64_shr(x, s >= 64) = 0`, right-shifting ANY non-zero $64 L$-bit mantissa by $d \ge 64 L$ MUST set the `+1` ULP sticky bit into the outward-rounded radius `r _ m` (and propagate carry/exponent bump on `r _ m == 2^{64} - 1` or set `trap = 1` on exponent overflow).
- **Oracle Test Matrix (`10,000` Deterministic Cases):**
  - Covers all $L \in \{1, 2, 4, 8\}$ across `add`, `sub`, `mul`, `div`, `neg`, `sub_interval`, and polynomial `TaylorZonoModel` evaluation.
  - Explicitly hits cliff regimes: shift distances $d \in \{0, 1, 63, 64, 64L - 1, 64L, 64L + 1, 600\}$; exponent extremes $e _ m, e _ r \in \{-2^{28}, -1, 0, 1, 2^{28}, 2^{28}+1\}$; `r _ m = 0xFFFFFFFFFFFFFFFF`; `trap = 1` propagation on both left and right operands.
  - Independent `flint.arb` evaluator (working precision $\ge 1024$ bits) verifies that every non-trapped `DBall<L>` output strictly encloses the exact `flint.arb` result ball (`exact_arb in decoded_dball`), and that `trap == 1` triggers on every exponent overflow or zero-containing divisor.

### 3.3 Exact Algebra & Matrix Cross-Oracles (`flint.fmpz_mat`, `flint.fmpq`, `sympy.groebner`)
- **`S1024` PSD Cross-Oracle (Phase 2A):** Re-parses the raw integer matrix into `flint.fmpz_mat` / `flint.fmpq` and performs exact rational $L D L^T$ / Sylvester principal-minor verification (ZERO floating-point `numpy.linalg.eigvalsh`!). Confirms every certified PSD instance has all rational pivots $\ge 0$ and every negative instance has an explicit integer vector $c \in \mathbb{Z}^{1024}$ with $c^T W c < 0$.
- **Smith Normal Form & Gröbner Cross-Oracles (Phase 3C):** Cross-checks `SNF` unimodular certificates $U A V = S$ via `flint.fmpz_mat` (`det(U) in {-1, 1}`, `det(V) in {-1, 1}`, exact `U * A * V == S`, divisibility $s _ i \mid s _ {i+1}$ matching `A.snf()`), and ideal membership / Nullstellensatz certificates via `sympy.groebner(..., domain=QQ)` / `ZZ`.

### 3.4 Decidable Infinite-Group Cross-Oracles (`BS(2, 3)` and Higman $H _ 4$, Phase 3C)
1. **Baumslag–Solitar $BS(2, 3) = \langle a, b \mid a b^2 a^{-1} = b^3 \rangle$:**
   - Independent arbitrary-precision Python Britton's Lemma normal-form oracle tested on pinch chains up to **`k = 106`** (where $2^{106}$ and $3^{106}$ far exceed signed/unsigned 64-bit integer widths, immediately catching any `i64`/`u64` truncation bug!).
   - Asserts 100% parity on positive word-identity proofs and non-triviality refutations across `k ∈ {1, 2, 10, 40, 64, 106}`.
2. **Higman 1951 Group $H _ 4 = \langle a, b, c, d \mid a b a^{-1} = b^2, b c b^{-1} = c^2, c d c^{-1} = d^2, d a d^{-1} = a^2 \rangle$:**
   - Independent CPU power-circuit verifier tested on:
     - All 4 defining relators (`a b a^{-1} b^{-2} = 1`, `b c b^{-1} c^{-2} = 1`, `c d c^{-1} d^{-2} = 1`, `d a d^{-1} a^{-2} = 1`);
     - Non-trivial commutator `[a, b] != 1`;
     - Canonical **length-63 tower word $t _ 5 = b^{2^{65536}}$** (confirming exact power-circuit representation, non-triviality $t _ 5 \neq 1$, and exact identity $t _ 5 \cdot t _ 5^{-1} = 1$ with zero carry/borrow compaction corruption);
     - Differential fuzzing on small-height tower words ($h \le 4$) against explicit Python big-`int` expansion.

### 3.5 `IM-CO-CEGIS` & `Σ _ 1^0` Horn-Polarity Negative Test Suites (Phase 3C)
1. **`IM-CO-CEGIS` Mandatory Locks & Negative Tests:**
   - **Initial-Carry Lock (`c _ 0 = 0`):** Every lag-invariant bisimulation MUST initialize carry state at $c _ 0 = 0$.
     - *Negative Test `IM-NEG-1`:* Feed `r = 2, B = 1, c _ 0 = 1, d _ 1 = 0^\omega, d _ 2 = 1^\omega` (which preserves $c _ k = 1 \in [-1, 1]$ for all $k$); checker and oracle MUST reject (blocking the false $0 = 1$ bisimulation!).
   - **Explicit MSB vs. LSB Recurrence Split:**
     - **MSB (Archimedean / RealIM):** $c _ 0 = 0$, $c _ {k+1} = r \cdot c _ k + d _ 1(k) - d _ 2(k) \in [-B, B]$.
     - **LSB (2-adic / Carry-Save):** $c _ 0 = 0$, $d _ 1(k) + c _ k = d _ 2(k) + r \cdot c _ {k+1}$, $c _ k \in [-B, B]$.
     - *Negative Test `IM-NEG-2`:* Apply MSB rule to an LSB 2-adic witness (and vice versa); MUST reject!
   - **Unfolded-`DEF` Causal `COIH` Guard (`depth >= 1`):**
     - *Negative Test `IM-NEG-3`:* Hide `tail` inside a transparent `DEF` wrapper to disguise an unguarded coinductive self-call; unfolded-`DEF` causal check MUST reject!
   - **Signed-Digit Apartness Threshold (`>= 3`):**
     - *Negative Test `IM-NEG-4`:* Feed redundant equal signed-digit streams whose prefix discrepancy is $|P _ k| = 2$ (`0.1(-1)(-1)...` vs. `0.011...`); $\Sigma _ 1^0$ refuter MUST NOT refute at $|P _ k| = 2$, and may emit a refutation ONLY at $|P _ k| \ge 3$.
2. **`Σ _ 1^0` Horn-Polarity & CRDT `CertifiedRefuted` Negative Tests:**
   - **Horn-Polarity Guard:** $\Sigma _ 1^0$ refutation-only oracles ($\mathbb{Z} _ p$, $\mathbb{Z}[[x]]$, signed-digit $\mathbb{R}$, finite-support 1D CA) are strictly restricted to positive equations or Horn clauses whose **premises are Ring-2-proved**, NEVER satisfied only up to finite truncation!
     - *Negative Test `SIGMA1-NEG-1`:* Feed $\forall x, p^k x = 0 \to x = 0$ with $x = 1 \in \mathbb{Z} / p^k \mathbb{Z}$ (which satisfies the premise mod $p^k$ while $x \neq 0$); refuter MUST reject!
   - **Syntactic `CertifiedRefuted` Lock:** CRDT Admission admits `CertifiedRefuted(ProofCID)` for `ClaimCID(A)` ONLY when Zone-A root type is syntactically `Π (_ : A), Empty` with exact `(canon_hash(A), caps, axiom_mask, univ_arity)`.
     - *Negative Test `SIGMA1-NEG-2`:* Feed `Π (_ : Lift A), Empty` or `Π (_ : A), Empty` with mismatched `caps`/`axiom_mask`; CRDT Admission MUST reject!
     - *Negative Test `SIGMA1-NEG-3`:* Feed a Tier-3 finite-model LRAT `UNSAT(n)` certificate tagged as `CertifiedRefuted`; CRDT Admission MUST reject (finite `UNSAT(n)` NEVER refutes infinite satisfiability!).

---

## 4. Gate 3 — Exact 20-Mutant Semantic Kill Matrix (`20 / 20` Killed Mandatory)

Each mutant below injects a single realistic semantic bug that **STILL PASSES Dual-CPU Ring-2 `R _ N` parity at `axiom_mask = 0x0000`**. CI (`verify_v3.py`) plants each mutant into a temporary test build/artifact in its corresponding phase and **FAILS THE BUILD** unless `tests/oracles/` + Gate-1 negative proofs kill **`20 / 20` (`100%`)**!

| ID | Phase | Target Subsystem | Planted Semantic Bug (Passes Ring-2 `R _ N`!) | Mandatory Killing Check |
| :-: | :-: | :--- | :--- | :--- |
| **`SM-01`** | `2A` | `S1024` | Quantify vector $c$ over unsigned `Nat`/`Word64` instead of signed `Int` | `ANTI-VAC-S1024-1` (`[[1,2],[2,1]]` at `(1,-1)`) + `flint.fmpz_mat` |
| **`SM-02`** | `2A` | `S1024` | Sum only upper-triangle `j < i` off-diagonals without doubling (`2 * W _ {ij}`) | `ANTI-VAC-S1024-1` + `flint.fmpz_mat` |
| **`SM-03`** | `2A` | `S1024` | Omit matrix symmetry check ($W _ {ij} = W _ {ji}$) or allow 64-bit wrap in quadratic form | `ANTI-VAC-S1024-2` + `flint.fmpz_mat` |
| **`SM-04`** | `2A` | `LRAT` | Shared literal polarity flip (`+v <-> -v`) in both encoder and `eval _ cnf` | Raw-input `.cnf` `WORD_SLICE_LIT` re-decoder + `ANTI-VAC-LRAT-1` |
| **`SM-05`** | `2A` | `LRAT` | Shared 0-based vs. 1-based DIMACS variable index off-by-one dropping clause 0 | Raw-input `.cnf`/`.lrat` `WORD_SLICE_LIT` re-decoder |
| **`SM-06`** | `2A` | `G-PSYNC-REL` | Reverse `COMP(f, g)` order in `denote` (`g(f(x))` vs. `f(g(x))`) | `ANTI-VAC-GPSYNC-2` + raw Mealy re-decoder |
| **`SM-07`** | `2A` | `G-PSYNC-REL` | Truncate `BinNat` stream without carry-flush lemma (equating `add` and `xor`) | `ANTI-VAC-GPSYNC-1` (`0b11 + 0b01 = 0b100`) |
| **`SM-08`** | `2A` | `G-PSYNC-REL` | Allow lag `16` or infinite `⊥`-stuttering in safety relation $R \subseteq \{0, 1, \bot\}^k$ | `ANTI-VAC-GPSYNC-3` |
| **`SM-09`** | `2B` | `EProof` | Deduplicate `ACBagPool` as a set instead of a multiset (injecting $x * x = x$) | `ANTI-VAC-EPROOF-2` ($(\mathbb{Z} _ 2, +)$ witness) |
| **`SM-10`** | `2B` | `EProof` | Lower associative-only operator through commutative AC bag rule (`ab = ba`) | `ANTI-VAC-EPROOF-1` (2-element left-zero semigroup) |
| **`SM-11`** | `2B` | `EProof` | Drop `DefMask` guard check on partial-op rewrite (`1 / 0`) or cross-sort `INST` | `ANTI-VAC-EPROOF-3` |
| **`SM-12`** | `2B` | `EProof` | Match multi-output hyperedge outputs as an unordered set (swapping `Fredkin` wires) | `ANTI-VAC-EPROOF-4` (`CSWAP(0, 1, 0)`) |
| **`SM-13`** | `2B` | `Atlas` | Skip `>= 2`-element witness gate OR drop WL individualization (colliding Shrikhande vs. `4x4` Rook) | `ATLAS-v3.md` §3 witness gate + §5.3 Shrikhande/`4x4` Rook test |
| **`SM-14`** | `3C` | `DBall<L>` | Omit `+1` ULP sticky bit when right-shift $d \ge 64 L$ on non-zero mantissa | `ANTI-VAC-CONT-2` (`1 + 2^{-600} <= 1`) + `flint.arb` cliff suite |
| **`SM-15`** | `3C` | `DBall<L>` | Omit `i30` sign-extension on packed `e _ r` or drop `trap = 1` propagation | `flint.arb` `10^4`-case negative-exponent & `trap` oracle |
| **`SM-16`** | `3C` | `ContinuumCert` | Allow `ChartCover` gap ($\delta _ {ij} < 0$) or `BanachRadiiCert` $r^* \le 0$ | `ANTI-VAC-CONT-3` + `flint.arb` |
| **`SM-17`** | `3C` | `IM-CO-CEGIS` | Omit mandatory $c _ 0 = 0$ initialization (certifying `0 = 1` via $c _ k = 1$) | `IM-NEG-1` (`r = 2, B = 1, c _ 0 = 1`) |
| **`SM-18`** | `3C` | `IM-CO-CEGIS` | Swap MSB/LSB carry recurrence OR fail to unfold `DEF` before `COIH` guard check | `IM-NEG-2` + `IM-NEG-3` |
| **`SM-19`** | `3C` | `Σ _ 1^0` / CRDT | Accept mod-$p^k$ premise in Horn clause, signed-digit $|P _ k| = 2$, `Lift A -> Empty`, or `UNSAT(n)` as `CertifiedRefuted` | `SIGMA1-NEG-1`, `SIGMA1-NEG-2`, `SIGMA1-NEG-3`, `IM-NEG-4` |
| **`SM-20`** | `3C` | `BS(2,3)` / `H _ 4` | Use 64-bit `i64` exponent in `BS(2,3)` OR drop borrow/compaction guard in $H _ 4$ power circuit | `BS(2,3)` `k = 106` oracle + $H _ 4$ length-63 $t _ 5 = b^{2^{65536}}$ oracle |

### 4.1 Phase Accounting & Receipt Format
Every semantic gate run emits a strict zero-float JSON receipt (`evidence/semantic_oracle_phase_<p>.json`) containing:
- `phase`: `"2a"`, `"2b"`, or `"3c"`
- `anti_vacuity_proofs_verified`: integer count + exact `ClaimCID` & `R _ N` pairs for every `ANTI-VAC-*` proof in that phase
- `raw_redecode_checked`: integer count of `WORD_SLICE_LIT` artifacts byte-exact matched
- `oracle_cases_passed`: exact integer counts (`flint_arb_cases`, `fmpz_mat_cases`, `bs23_cases`, `h4_cases`, `im_neg_cases`, `sigma1_neg_cases`)
- `mutants_tested` & `mutants_killed`: exact integer counts (requiring `mutants_killed == mutants_tested`, reaching `20 / 20` by Phase 3C!)
- `scope_disclaimer` & `paper_inputs` (mandatory per `AGENTS.md`)
