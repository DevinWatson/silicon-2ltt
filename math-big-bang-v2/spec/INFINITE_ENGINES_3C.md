# `INFINITE_ENGINES_3C.md` — Frozen Specification for Phase 3C Finite-Model, Infinite-Witness & Exact-Algebra Foundry

**Status:** ACTIVE (Phase 3 Wave 2, Clean-Sheet Master Plan v3.4)
**Owner:** `v3-3c-inf-alg`
**Companion Contracts:** [SEMANTIC_ORACLE_GATE.md](SEMANTIC_ORACLE_GATE.md), [V3_MASTER_PLAN.md](V3_MASTER_PLAN.md), [SLIR-v3.md](SLIR-v3.md)
**Zero-Float Law:** 100% pure-integer binary arithmetic on the Cert Plane (`units/infinite/`, `kernels/bb3_mace4_tier1.hip`, `SilVM-0` bytecode, `.slab` Zone-A payloads, `tests/test_3c_foundry.py`, `evidence/*.json`). Clean-room cross-validation uses `python-flint 0.9.0` and `sympy 1.14.0` strictly off the Cert Plane inside `tests/oracles/oracle_3c_foundry.py` with ZERO imports from `units/`, `kernels/`, `atlas/`, `proposers/`, `bench/`, `check/`, `crates/`, or `verify_v3`.

---

## 1. 3-Tier Finite-Model & Countermodel Engine ($n \le 64$)

### 1.1 Tier 1 — GPU LDS Mace4 Engine ($2 \le n \le 16$)
- **Source & Binary:** `kernels/bb3_mace4_tier1.hip` compiled with ROCm 6.4 (`hipcc --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror`) to `E:\math-big-bang-v2\hsaco\bb3_mace4_tier1.hsaco`.
- **Hardware & Safety Envelope (AMDGCN `gfx1100` Wave32):**
  - `0` floating-point instructions, `0` scratch bytes, `16,384 B` LDS ($\le 32,768$ B budget), $\le 96$ VGPRs, audited by `verify_v3.inspect_hsaco_file`.
  - Runs exclusively under `gpu_runtime.py` `GpuSlotLease` (`Global\CodexThetaDisplayGPU-slots-v1`).
  - Bit-exact `GPU == CPU` BLAKE3 replay across all 15 domain orders $n \in \{2, \dots, 16\}$ and exact `B == B // 4` chunk-invariance at $n \in \{6, 12, 16\}$.
- **Supported Finite Algebraic Countermodel Theories (`theory_id`):**
  - `0`: Non-commutative associative semigroup ($n \ge 2$).
  - `1`: Non-commutative associative monoid with two-sided identity `0` ($n \ge 3$).
  - `2`: Non-associative commutative quasigroup / symmetric Latin square ($n \ge 3$).
  - `3`: Non-Abelian finite group (e.g., $S _ 3$ at $n = 6$, dihedral/symmetric/direct-product orders $n \in \{6, 8, 10, 12, 14, 16\}$).

### 1.2 Tier 2 — Pure-Integer WalkSAT Local Search ($17 \le n \le 64$)
- **Implementation:** `units/infinite/finite_model_3tier.py` (`walksat_cnf_pure_int`, `walksat_quasigroup_model_pure_int`) using deterministic `SplitMix64` PRNG and integer break-count heuristics (ZERO floats).
- **Verified Benchmarks:** Finds and exhaustively checks genuine models at $n \in \{20, 32, 64\}$ for both relational non-transitive CNF theories and non-associative commutative quasigroups, exporting the $n = 20$ quasigroup into a Ring-2 `FMODV301` slab (`pos_fmod_tier2_n20.slab`).

### 1.3 Tier 3 — BVE + Host `cadical.exe 2.1.2` LRAT `FiniteUnsat(n)`
- **Pipeline:** Pure-integer Bounded Variable Elimination (`bve_preprocess_cnf`) followed by host `cadical.exe 2.1.2 --lrat --no-binary` and independent pure-integer RUP LRAT verification (`verify_lrat_proof_pure_int`).
- **Soundness Lock (`SIGMA1-NEG-3`):** Every Tier-3 UNSAT certificate is tagged strictly as `FiniteUnsat(n)` with `admissible_as_certified_refuted = False`. Finite-domain unsatisfiability NEVER implies infinite unsatisfiability and is hard-rejected by the CRDT `CertifiedRefuted` admission gate.
- **Verified Instances:** `comm_idemp_quasigroup(n = 4)` (impossible for even $n$) and `non_abelian_group(n = 4)` (every group of order 4 is Abelian), both producing RUP-verified `.cnf`/`.lrat` proofs exported alongside the slabs.

---

## 2. Decidable Infinite Witness Foundry

### 2.1 Baumslag–Solitar Group $BS(2, 3)$ (`units/infinite/bs23_britton.py`)
- **Presentation:** $BS(2, 3) = \langle a, b \mid a b^2 a^{-1} = b^3 \rangle$.
- **Exact Britton's Lemma Normal Form:** Right-sweep HNN normal form maintaining a pinch-free stack of pairs $(r _ i, \varepsilon _ i)$ and trailing $b$-exponent $m \in \mathbb{Z}$:
  ```math
  b^{3q + r} a = b^r a b^{2q} \;\;(r \in \{0, 1, 2\}), \qquad
  b^{2q + r} a^{-1} = b^r a^{-1} b^{3q} \;\;(r \in \{0, 1\}),
  ```
  with exact HNN pinches $a^{-1} b^{3q} a = b^{2q}$ and $a b^{2q} a^{-1} = b^{3q}$.
- **Zero 64-Bit Truncation (`k = 106`):** Inside `SilVM-0` (`BS23V301`), all $b$-exponents are represented as exact signed 256-bit (4-limb little-endian) two's-complement integers with explicit overflow traps on every addition, negation, and multiplication by `2` or `3`. Exact division by `3` uses limb-by-limb exact reciprocal multiplication (`0xAAAAAAAAAAAAAAAB`, `0x5555555555555555`) with verified remainder $r \in \{0, 1, 2\}$.
- **Verified Sweep:** Tested across $k \in \{1, 2, 10, 40, 64, 106\}$ on identity words $a^k b^{2^k} a^{-k} b^{-3^k} = 1$, non-trivial conjugates $a^k b^{2^k} a^{-k} = b^{3^k} \neq 1$ (where $2^{106}$ has 107 bits and $3^{106}$ has 169 bits, both overflowing signed and unsigned 64-bit integers), stuck last-pinch words, and off-by-one words.

### 2.2 Higman 1951 Group $H _ 4$ (`units/infinite/higman_h4.py`)
- **Presentation:**
  ```math
  H_4 = \langle a, b, c, d \mid a b a^{-1} = b^2,\; b c b^{-1} = c^2,\; c d c^{-1} = d^2,\; d a d^{-1} = a^2 \rangle.
  ```
- **Reduced Power-Circuit Representation (`H4PCV301`):**
  - Vertices $u \in \{0, \dots, N - 1\}$ ($N \le 32$) form a topologically ordered DAG where $\Lambda(0) = 0$ ($\varepsilon(0) = 1$) and for $u \ge 1$:
    - $\Lambda(u)$ uses only vertices $< u$ (strict acyclicity);
    - Every vertex coefficient is 2-bit encoded (`00 = 0`, `01 = +1`, `10 = -1`; `11` rejected), compact Non-Adjacent Form (NAF), and strictly positive ($\varepsilon(\Lambda(u)) > 0$);
    - Strictly increasing order $\Lambda(u) > _ {\mathrm{lex}} \Lambda(u - 1)$;
    - **Strict Carry/Borrow Compaction Guard (`is_succ`):** Bit $u$ of `is_succ_mask` is `1` **if and only if** $\mathrm{compact\_add}(\Lambda(u - 1), 1) = \Lambda(u)$. Every carry/borrow compaction step inside `SilVM-0` (`sub_compact_add`) verifies `is_succ[i + 1] == 1` (and `is_succ[i + 2] == 1` for NAF push-up) before transferring weight across adjacent vertices.
- **Verified Benchmarks & Fuzzing:**
  - All 4 defining relators $= 1$ (`pos_h4_relator_{0..3}.slab`).
  - Non-trivial commutator $[a, b] = b \neq 1$ (`pos_h4_commutator_ab_nontriv.slab`).
  - Canonical length-63 tower word $t _ 5 = b^{2^{65536}}$ (`6` power-circuit vertices representing $1, 2, 4, 16, 65536, 2^{65536}$ with `is_succ_mask = 0x06`): proved non-trivial $t _ 5 \neq 1$ (`pos_h4_tower_t5_nontriv.slab`) AND proved $t _ 5 \cdot t _ 5^{-1} = 1$ (length 126, `pos_h4_tower_t5_times_inv.slab`).
  - Differential fuzzing for $h \le 4$ (`5` towers $t _ 0 \dots t _ 4$, `200` random power-circuit arithmetic operations, `32` conjugated $H _ 4$ words) cross-checked against Python big-`int` expansion.

### 2.3 $\Sigma _ 1^0$ Refutation-Only Oracles, Horn-Polarity & CRDT Admission Locks (`units/infinite/sigma1_refuters.py`)
- **Supported Domains (`SIGM1V31`):**
  1. `DOM_ZP = 1`: Finite-truncation $p$-adic refutation in $\mathbb{Z} / p^k \mathbb{Z}$ ($p \le 97$, $k \le 6$).
  2. `DOM_ZSERIES = 2`: Formal power series $\mathbb{Z}[[x]]$ coefficient discrepancy at witness degree $d$.
  3. `DOM_SIGNED_REAL = 3`: Signed-digit real stream apartness over $d _ i \in \{-1, 0, +1\}$ requiring strict $|P _ k| \ge 3$ where $P _ {j+1} = 2 P _ j + (d _ {1,j} - d _ {2,j})$.
  4. `DOM_CA1D = 4`: Finite-support 1D elementary cellular automaton quiescent rule discrepancy ($000 \mapsto 0$).
  5. `DOM_CRDT_LOCK = 5`: Formalized `SilVM-0` enforcement of SLIR-v3 §8.3 CRDT `CertifiedRefuted` admission rules.
- **Mandatory Negative Locks (`SEMANTIC_ORACLE_GATE.md` §3.5):**
  - **`SIGMA1-NEG-1`:** Horn clauses (`is_horn == 1`) require `premise_ring2_proved == 1`. Rejects $\forall x,\; p^k x = 0 \to x = 0$ with $x = 1 \in \mathbb{Z} / p^k \mathbb{Z}$ (`anti_vac_sigma1_neg1_modpk_horn.slab`).
  - **`IM-NEG-4`:** Signed-digit real streams with $|P _ k| = 2$ (e.g., `[+1, -1, -1, -1]` vs `[-1, +1, +1, +1]`, both equal to $1/8$) are NOT apart; strict threshold $|P _ k| \ge 3$ is mandatory (`anti_vac_sigma1_imneg4_apart2.slab`).
  - **`SIGMA1-NEG-2`:** CRDT `CertifiedRefuted` admission checks the raw Zone-A `.slab` DAG directly (`crdt_admit_certified_refuted_from_slab`) and requires exact `canon_hash(domain) == canon_hash(target_A)`, `codomain == Empty`, and exact equality on `(caps, axiom_mask, univ_arity)`. Rejects `Pi (_ : Lift A), Empty` and any mismatched `(caps, axiom_mask)` (`crdt_refute_lock_probe.slab`, `anti_vac_sigma1_neg2_lift_caps.slab`).
  - **`SIGMA1-NEG-3`:** Rejects any Tier-3 `FiniteUnsat(n)` LRAT certificate presented for `CertifiedRefuted` admission (`anti_vac_sigma1_neg3_finite_unsat.slab`).

---

## 3. Overflow-Safe 128-Bit Exact Algebra in `SilVM-0` (`units/infinite/snf_groebner.py`)

### 3.1 Unimodular Smith Normal Form (`SNFV3010`)
- **Certificate Format:** Encodes `(m, n, U, U_inv, A, V, V_inv, S, quots)` ($1 \le m, n \le 6$, $r = \min(m, n)$).
- **In-VM Verification Guarantees (ZERO `mod 2^64` Wraparound Holes):**
  - Explicit magnitude bound $|x| \le 2^{40}$ on every matrix entry and quotient (allowing $2^{32} \times 2^{32}$ exploit matrices to reach the 128-bit ALU and be caught cleanly!).
  - Signed 128-bit multiply-accumulate (`mul_wide` with two's-complement sign correction and carry-propagated 128-bit addition) verifies ALL four exact matrix equations over $\mathbb{Z}$ (checking BOTH `acc_lo` AND `acc_hi == 0`!):
    1. $U \cdot U _ {\mathrm{inv}} = I _ m$ (certifying $\det(U) \in \{-1, +1\}$ over $\mathbb{Z}$);
    2. $V \cdot V _ {\mathrm{inv}} = I _ n$ (certifying $\det(V) \in \{-1, +1\}$ over $\mathbb{Z}$);
    3. $U \cdot A \cdot V = S$ (with exact intermediate $T = U \cdot A$ verified to fit in $|T _ {ij}| \le 2^{40}$ with exact sign-extended high word!);
    4. $S$ is diagonal with $S _ {ii} \ge 0$, zero tail after first zero diagonal entry, and exact divisibility $S _ {i,i} \cdot q _ i = S _ {i+1,i+1}$ in 128-bit arithmetic for every $i < r - 1$.
- **Verified Instances & Live Exploits:** Full-rank $3 \times 3$ (`[2, 6, 12]`), rank-deficient $3 \times 4$ (`[2, 6, 0]`), and $4 \times 4$ (`[1, 2, 6, 30]`) certified in Ring-2; live exploits blocked for forged $\det(U) = 2$, forged $U A V \neq S$, non-divisible $\mathrm{diag}(2, 3)$, and $2^{32}$ wraparound $U = \begin{pmatrix} 1 & 2^{32} \\ 2^{32} & 1 \end{pmatrix}$ where $\det(U) = 1 - 2^{64} \equiv 1 \pmod{2^{64}}$.

### 3.2 Multivariate Gröbner & Hilbert Nullstellensatz Certificates (`GROEBV31`)
- **Certificate Format:** Encodes `(mode, num_vars, num_polys, denom_D, target_G, (F_0, Q_0), ..., (F_{M-1}, Q_{M-1}))` with 8-bit-per-variable packed monomials ($e _ i \in \{0, \dots, 31\}$, mask `(m & 0xE0E0E0E0E0E0E0E0) == 0` preventing any cross-byte carry on monomial addition!).
- **In-VM Verification Guarantees:**
  - `mode == 1` (Hilbert Nullstellensatz UNSAT): enforces `target_len == 1`, `target_monomial == 0`, `target_coeff != 0`, `denom_D == 1`.
  - `mode == 2` (Ideal Membership over $\mathbb{Q}[x _ 0, \dots, x _ {v-1}]$): enforces $1 \le D \le 2^{40}$, verifying $\sum _ k Q _ k F _ k = D \cdot G$.
  - Maintains a sparse 128-bit signed accumulator table `(monomial, acc_lo, acc_hi)` (`256` slots) in `SilVM-0` memory, adding $-D \cdot G$ and every cross-term $Q _ k \cdot F _ k$ with exact signed 128-bit `mul_wide`, and accepting iff EVERY table entry has `acc_lo == 0` AND `acc_hi == 0`!
- **Verified Instances & Live Exploits:** 3-variable nonlinear Hilbert Nullstellensatz (`x*y - 1, y*z - 1, x - z + 1 -> c = 1`), twisted cubic rational ideal membership (`2*y - 2*x^2, 3*z - 3*x^3 |- 6*(y^3 - z^2)` with $D = 6$), and live exploits blocked for zero constant $c = 0$ and $(2^{32} x)(2^{32} x) + 1 \equiv 1 \pmod{2^{64}}$.

---

## 4. Frozen Zone-A `WordSlice` Schemas & 35 Ring-2 `.slab` Artifacts

All 35 certified `.slab` slabs (`25` positive + `10` anti-vacuity `Pi (_ : Spec), Empty`, all at `slab_caps = 0`, `axiom_mask = 0`, `dead_slices = 0`, `uncovered_arena_words = 0`) are verified by opposite-CCX Dual-CPU Ring-2 parity (`siv3_check_gcc_o2.exe == siv3.exe`) and exported to `E:\math-big-bang-v2\phase3c_foundry\`:

| Schema Magic (Hex / ASCII) | Module | Positive Slabs | Anti-Vacuity Slabs (`Pi(_:Spec), Empty`) |
| :--- | :--- | :-: | :-: |
| `0x464D4F4456333031` (`FMODV301`) | `finite_model_3tier.py` | 2 (`tier1_s3`, `tier2_n20`) | 1 (`bad_assoc`) |
| `0x4253323356333031` (`BS23V301`) | `bs23_britton.py` | 6 (`pinch_id`/`nontriv` at `k=10,64,106`) | 1 (`k106_false_triv`) |
| `0x4834504356333031` (`H4PCV301`) | `higman_h4.py` | 7 (`relator_0..3`, `[a,b]`, `t_5`, `t_5*t_5^-1`) | 1 (`forged_succ_guard`) |
| `0x5349474D31563331` (`SIGM1V31`) | `sigma1_refuters.py` | 4 (`zp`, `zseries`, `signed_real`, `ca1d`) + 1 (`crdt_probe`) | 4 (`neg1`, `imneg4`, `neg2`, `neg3`) |
| `0x534E465633303130` (`SNFV3010`) | `snf_groebner.py` | 3 (`3x3`, `3x4_rankdef`, `4x4`) | 2 (`2p32_wrap`, `nondiv`) |
| `0x47524F4542563331` (`GROEBV31`) | `snf_groebner.py` | 2 (`nullstellensatz_3var`, `twisted_cubic`) | 1 (`2p32_wrap`) |

---

## 5. Clean-Room Semantic Oracle & Live Mutant Kill Gate (`SM-19` & `SM-20`)

`tests/oracles/oracle_3c_foundry.py` runs strictly off the Cert Plane (ZERO imports from `units/`, `kernels/`, `atlas/`, `proposers/`, `bench/`, `check/`, `crates/`, `verify_v3`), decodes 100% of mathematical payloads directly from Zone-A binary `.slab` bytes, enforces `dead_slices == 0` and `uncovered_arena_words == 0`, cross-checks SNF against `flint.fmpz_mat.snf()`, Gröbner against `sympy.groebner(..., domain=QQ)`, Tier-3 LRAT files via a clean-room RUP verifier, independent $BS(2, 3)$ & $H _ 4$ oracles, executes `10/10` live adversarial probes directly on Zone-A extracted `SilVM-0` bytecode (incl. composite `p = 4` `DOM_ZP` and stray `arg_m` bits in `H4PCV301`) + `2/2` 1-bit Zone-A tamper rejections (`12/12` total), and kills BOTH live Ring-2-passing semantic mutants:

| Mutant ID | Planted Semantic Bug (Genuinely Passes Ring-2 `C99 == Rust` at `axiom_mask = 0`!) | Independent Clean-Room Killer |
| :-: | :--- | :--- |
| **`SM-19`** | Drops $\Sigma _ 1^0$ Horn-premise lock (`SIGMA1-NEG-1`), weakens signed-digit apartness to `\|P _ k\| >= 2` (`IM-NEG-4`), and drops CRDT `Lift A`/caps (`SIGMA1-NEG-2`) & `FiniteUnsat(n)` (`SIGMA1-NEG-3`) locks | Zone-A binary `SIGM1V31` decoder verifies Ring-2 acceptance, then catches all 4 lock violations directly from Zone-A words |
| **`SM-20`** | (`SM-20a`) Truncates $BS(2, 3)$ exponents to signed `i64` (falsely proving $a^{106} b^{2^{106}} a^{-106} = 1$); (`SM-20b`) drops `is_succ` compaction guard in Higman $H _ 4$ (falsely accepting forged `is_succ_mask = 0x3E` on $t _ 5$) | Zone-A binary decoders run independent arbitrary-precision Britton reducer ($b^{3^{106}} \neq 1$) and clean-room `is_succ` power-circuit validator |

---

## 6. Paper Inputs & Scope Disclaimer

- **Paper Inputs:**
  1. `SEMANTIC-ORACLE-V3.3`: `spec/SEMANTIC_ORACLE_GATE.md` (§§2, 3.3, 3.4, 3.5, 4).
  2. `BRITTON-1963`: J. L. Britton, *The word problem*, Ann. of Math. 77(1), 16–32 (1963).
  3. `HIGMAN-1951`: G. Higman, *A finitely generated infinite simple group*, J. London Math. Soc. 26, 61–64 (1951).
  4. `MUW-2012`: A. Myasnikov, A. Ushakov, D. W. Won, *Power circuits, exponential algebra, and time complexity*, IJAC 22(6) (2012).
  5. `DLU-2013`: V. Diekert, J. Laun, A. Ushakov, *Efficient algorithms for highly compressed data: The word problem in Higman's group is in P*, IJAC 23(6) (2013).
  6. `SMITH-1861`: H. J. S. Smith, *On systems of linear indeterminate equations and congruences*, Phil. Trans. R. Soc. 151, 293–326 (1861).
  7. `HILBERT-1893`: D. Hilbert, *Ueber die vollen Invariantensysteme*, Math. Ann. 42, 313–373 (1893).
  8. `BUCHBERGER-1965`: B. Buchberger, *Ein Algorithmus zum Auffinden der Basiselemente des Restklassenringes*, PhD Thesis, Univ. Innsbruck (1965).
  9. `CADICAL-LRAT-2017`: M. J. H. Heule, W. A. Hunt Jr., N. Wetzler, *Efficient Verified UNSAT Proof Checking* (LRAT format, CaDiCaL 2.1.2).
- **Scope Disclaimer:** The Phase 3C Infinite Witness & Exact Algebra Foundry produces machine-checked finite countermodels ($n \le 64$), decidable infinite word-problem and $\Sigma _ 1^0$ witnesses ($BS(2, 3)$, $H _ 4$, $\mathbb{Z} _ p$, $\mathbb{Z}[[x]]$, signed-digit $\mathbb{R}$, 1D CA), and exact SNF/Gröbner algebraic certificates verified in Ring-2 opposite-CCX `SilVM-0`. Tier-3 LRAT `FiniteUnsat(n)` certificates prove unsatisfiability ONLY at finite cardinality $n$ and NEVER establish infinite refutation. No unproved conjecture or route to the Riemann Hypothesis is claimed.
