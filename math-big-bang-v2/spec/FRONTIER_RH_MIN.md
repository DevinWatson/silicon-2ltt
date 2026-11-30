# `FRONTIER_RH_MIN.md` — Frontier Track `RH-Min`: Positivity Criteria, Carry-Dictionary ($\mathbb{F} _ 2[x]$ vs. $\mathbb{Z}$), & Beurling-Prime Litmus Engine

**Status:** ACTIVE (Phase 3 Wave 1, Clean-Sheet Master Plan v3.4)
**Owner:** `v3-3c-rhmin`
**Companion Contracts:** [V3_MASTER_PLAN.md](V3_MASTER_PLAN.md), [DBALL_CONTINUUM_3C.md](DBALL_CONTINUUM_3C.md), [SEMANTIC_ORACLE_GATE.md](SEMANTIC_ORACLE_GATE.md)

> [!IMPORTANT]
> **Mandatory Scope Disclaimer (`AGENTS.md` 2026-11-07 & 2026-11-11):**
> **NO route to a proof or disproof of the Riemann Hypothesis is claimed by this track.** Finite-width Weil positivity ($W _ N \succeq 0$), finite-index Li non-negativity ($\lambda _ n \ge 0$), finite-$n$ Lagarias/Robin checks, carry-defect statistics comparing $\mathbb{F} _ 2[x]$ and $\mathbb{Z}$, and Beurling pseudo-prime falsification experiments are certified finite engineering/laboratory data and **say nothing about the location of Riemann zeta zeros**. All literature equivalences to RH remain explicitly listed in `paper_inputs` until formalised and machine-checked.

---

## 1. Alignment with Master Plan v3.4's 6-Rule Frontier Proof-Mining Playbook

1. **Rule #1 (`DeltaMDL` Parametric Inductive-Lift Law):**
   Rejects flat finite-table memorization. Benchmarks real Ring-2 opposite-CCX C99==Rust verified naive unrolled full-matrix `.slab`s against ONE constant-size ($O(1)$ `324`-word) looped 128-bit signed Toeplitz-$LDL^T$ `SilVM-0` verifier (`WEILV301` `mode == 3`) across growing widths $N \in \{4, 8, 16, 32\}$, requiring strictly positive and monotone growing $\Delta \mathrm{MDL} > 0$ on both raw slice bits and actual Ring-2 Zone-A bytes.
2. **Rule #2 (Dual-Player Adversarial Beurling-Prime Off-Line-Zero Falsifier):**
   Every candidate positivity or cancellation invariant is evaluated simultaneously on three arithmetic worlds:
   - **World A ($\mathbb{F} _ 2[x]$):** Carry-free polynomial arithmetic (`clmul_wide` / `xor`), where the function-field Riemann Hypothesis is a theorem (Weil 1948), the Frobenius map is strictly linear ($(a \oplus b)^2 = a^2 \oplus b^2$), and the characteristic-2 curve Weil matrix is built from the genuine Deuring–Waterhouse elliptic curve family over $\mathbb{F} _ 8$ via exact integer Frobenius trace recurrences alongside true irreducible $\mathbb{F} _ 2[x]$ prime powers.
   - **World B ($\mathbb{Z}$):** True carried integer primes (`mul_wide` / `add_carry`).
   - **World C (Adversarial Beurling Pseudo-Primes):** Explicit Beurling generalized prime systems constructed with **known off-line zeros** $\beta _ 0 > 1/2$ (including both clustered-prime-mass Weil-indefinite systems and distinct non-integer PNT-preserving off-line-zero systems).
   Any candidate lemma that **still passes on World C** (such as diagonal-only Weil positivity $W _ {00} > 0$, Chebyshev density bounds, or Mertens-type prime-sum bounds) is **deterministically pruned**; only discriminating invariants that pass on Worlds A/B and fail on World C are retained.
3. **Rule #3 (Two-Speed Falsifiable Staircase):**
   Separates calibrated finite-width positivity & exact arithmetic benchmarks (Weil $W _ N$, Li $\lambda _ 1 \dots \lambda _ 8$, Lagarias/Robin $\Pi _ 1^0$) from exploratory carry-defect and `qN = M^k + R` path-quadric structural measurements.
4. **Rule #4 (Anti-Bloat Modular Consolidation):**
   All Module-A proof builders reuse compact `KIND_DEF` combinators, shared `DBall<L>` encodings, and fixed-size `WordSlice` schemas (`< 1,000,000 B` per repo file; heavy slabs stored exclusively under `E:\math-big-bang-v2\frontier_rhmin\`).
5. **Rule #5 (Permanent Ring-2 Anti-Vacuity `ANTI-VAC-RH-1..3`):**
   Every RH criterion formalized in Module A (`axiom_mask = 0x0000`, `caps = 0`) ships BOTH concrete positive witnesses AND Ring-2 opposite-CCX `C99 == Rust` proofs of `Spec(bad) -> Empty`.
6. **Rule #6 (Measured Local RX 7900 XTX Scaling Check):**
   Runs `kernels/bb3_rh_carry.hip` (`E:\math-big-bang-v2\hsaco\bb3_rh_carry.hsaco`, 0 FP, 0 scratch, Wave32, VGPR $\le 96$) via `gpu_runtime.GpuSlotLease` at $N _ 1 = 16,384$ and $N _ 2 = 262,144$ logical work items, enforcing 100% bit-exact GPU==CPU BLAKE3 replay, chunk invariance ($B$ vs. $B // 4$), and positive local scaling throughput.

---

## 2. Native Module-A Positivity & $\Pi _ 1^0$ Criteria (`units/rh_criteria/`)

### 2.1 Weil Explicit-Formula Quadratic Form ($W _ N \succeq 0$)
Using compactly supported boxcar basis functions $h _ i(u) = \mathbf{1} _ {[-T/2 + i \Delta,\; -T/2 + (i+1)\Delta]}(u)$ on $[-T/2, T/2]$ ($\Delta = T / N$), the symmetrized convolution $g _ k(v) = \frac{1}{2}(g _ {ij}(v) + g _ {ij}(-v))$ ($k = |i - j|$) yields an $N \times N$ symmetric Toeplitz matrix $W _ {ij} = w _ {|i-j|}$ where:

```math
W(g) = \int_{-T}^{T} g(u) \cdot 2 \cosh(u/2)\, du - 2 \sum_{p^m \le e^T} \frac{\log p}{p^{m/2}}\, g(m \log p) + W_{\mathrm{arch}}(g),
```

with exact closed-form tail in the archimedean term:

```math
W_{\mathrm{arch}}(g) = g(0) \left(-\log(8\pi) - \frac{\pi}{2} - \gamma + \log\frac{1 + e^{-\Delta/2}}{1 - e^{-\Delta/2}} + 2\arctan(e^{-\Delta/2})\right) + \int_{0}^{T} \frac{2 e^{-v/2}\,(g(0) - g(v))}{1 - e^{-2v}}\, dv.
```

- Entries are computed purely in `DBall<4>` (256-bit mantissa, zero floats) and projected to an exact scaled integer matrix $W _ {\mathrm{int}} \in \mathbb{Z}^{N \times N}$ with certified error margin absorbed strictly inward for positive PSD checks and outward for refutations.
- **Positive Ring-2 Proof:** `Spec_Weil_PSD(W_Z_N)` certifies exact signed 128-bit integer $LDL^T + R _ {\mathrm{SDD}}$ positivity for true integer primes across $N \in \{4, 8, 16, 32\}, T = 2$ using ONE constant-size (`324`-word) looped `SilVM-0` program (`WEILV301` `mode == 3`, strict magnitude bounds eliminating `mod 2^64` wraparound).
- **`ANTI-VAC-RH-1`:** Syntactic `Pi (_ : Spec_Weil_PSD(W_beurling_offline)), Empty` on an explicit Beurling off-line-zero Weil matrix using an explicit signed integer vector $c \in \mathbb{Z}^8$ proving $c^T W _ {\mathrm{beurling}} c < 0$!

### 2.2 Li's Criterion ($\lambda _ n \ge 0$)
From $\xi(s) = (1 - s)\,\pi^{-s/2}\,\Gamma(1 + s/2)\,(-\zeta(s))$ analytic at $s = 0$, the coefficients $\sigma _ j = -j [s^j] \log(2\xi(s))$ determine:

```math
\lambda_n = \sum_{j=1}^{n} \binom{n}{j} (-1)^{j-1} \sigma_j.
```

- Pure-integer `DBall<4>` computes $\eta^{(m)}(0)$ via Hasse's globally convergent Euler-accelerated series with certified outward truncation error, producing strict `DBall<4>` enclosures for $\lambda _ 1, \dots, \lambda _ 8$ (`lambda _ 1 > 0.02309 > 0`, ..., `lambda _ 8 > 1.4657 > 0`).
- **Positive Ring-2 Proof:** `Spec_Li_NonNeg(li_pos_1_to_8)` certifies $\lambda _ n > 0$ for $n = 1 \dots 8$ via exact `DBall<4>` sign/radius separation.
- **`ANTI-VAC-RH-2`:** Syntactic `Pi (_ : Spec_Li_NonNeg(synthetic_neg_seq)), Empty` on an explicit witness sequence containing $\lambda _ k < 0$ (modeled on a synthetic off-line zero pair).

### 2.3 Lagarias & Robin $\Pi _ 1^0$ Integer Criteria
- **Lagarias (2002):** $\sigma(n) \le H _ n + \exp(H _ n)\ln(H _ n)$ for all $n \ge 1$ (with equality only at $n = 1$). Certified via exact `DBall<4>` rational harmonic sum $H _ n$ and certified `dball_exp`/`dball_ln` enclosures for $n \in \{1, 2, 6, 12, 60, 5040\}$.
- **Robin (1984):** $\sigma(n) < e^\gamma n \ln(\ln(n))$ for all $n > 5040$. Certified positively for $n \in \{5041, 7560, 10080\}$ via `DBall<4>` + `SilVM-0` + Module A.
- **`ANTI-VAC-RH-3`:** Syntactic `Pi (_ : Spec_Robin_AllN(5040)), Empty` via exact `DBall<4>` verification that $\sigma(5040) = 19344 > 19238 > e^\gamma \cdot 5040 \cdot \ln(\ln(5040)) \approx 19237.06$!

---

## 3. Carry-Dictionary ($\mathbb{F} _ 2[x]$ vs. $\mathbb{Z}$) & HIP Kernel ABI (`kernels/bb3_rh_carry.hip`)

Compiled to `E:\math-big-bang-v2\hsaco\bb3_rh_carry.hsaco` (`gfx1100`, Wave32, 0 FP, 0 scratch, VGPR $\le 96$):

1. **`bb3_rh_carry_twin_eval`:** For each `work_id = start_work_id + tid`, draws `(a, b, N)` via canonical `SplitMix64(BLAKE3_u64("SG3:RNG", seed || epoch || kernel_id || work_id))` and computes:
   - Carry-less product `(cl_lo, cl_hi) = clmul64(a, b)` ($\mathbb{F} _ 2[x]$) vs. carried product `(mul_lo, mul_hi) = mul64(a, b)` ($\mathbb{Z}$), plus exact carry-defect mask and Hamming weight;
   - Frobenius linearity check: `clmul(a ^ b, a ^ b) ^ clmul(a, a) ^ clmul(b, b) == 0` ($\mathbb{F} _ 2[x]$ defect identically `0`) vs. $\mathbb{Z}$ squaring cross-carry defect;
   - Elementary **`qN = M^k + R`** path-quadric decomposition ($k \in \{2, 3\}$, $q \in \{1, 3, 5, 7\}$) via pure-integer bit-exact $k$-th root (zero `v_sqrt`!) comparing carried residual $R = q N - M^k$ against carry-less polynomial residual $R _ {\mathbb{F} _ 2}$ and divisor-carry defect $\Delta _ \sigma(N)$.
   - Output record `CarryTwinRec` (64 B aligned, 8 `u64` words).
2. **`bb3_rh_beurling_litmus_eval`:** Evaluates signed integer quadratic forms $c^T W c$ (exact 128-bit accumulation) simultaneously against $W _ {\mathbb{F} _ 2[x]}$, $W _ {\mathbb{Z}}$, and $W _ {\mathrm{Beurling}}$ (32 B `BeurlingEvalRec` per candidate).
3. **`bb3_rh_dball_batch_add`:** Parallel exact `DBall<1>` outward-rounded addition with `i30` sign extension, `|e| <= 2^28` trap bounds, and `+1` ULP sticky bit at $d \ge 64$ (24 B = 3 `u64` words per `DBall<1>` output).

---

## 4. Frozen `WordSlice` Schemas for Clean-Room `RH-Min` Re-Decoding

| Schema Magic (Hex / ASCII) | Purpose |
| :--- | :--- |
| `0x5745494C56333031` (`WEILV301`) | Exact symmetric integer-scaled Weil matrix $W _ N$, optional LDLT factors, or negative witness $c$ |
| `0x4C49435256333031` (`LICRV301`) | Exact `DBall<4>` Li coefficient sequence $\lambda _ 1 \dots \lambda _ K$ |
| `0x4C41475256333031` (`LAGRV301`) | Exact `DBall<4>` Lagarias & Robin check payloads (`n`, `sigma(n)`, `H _ n` / `e^gamma`, RHS enclosure) |

---

## 5. Paper Inputs (Literature Equivalences Explicitly Tracked)

1. `WEIL-1952`: A. Weil, *Sur les "formules explicites" de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund, 1952.
2. `BOMBIERI-2000`: E. Bombieri, *The Riemann Hypothesis*, Clay Mathematics Institute Millennium Problem Description, 2000.
3. `LI-1997`: X.-J. Li, *The positivity of a sequence of numbers and the Riemann hypothesis*, J. Number Theory 65(2), 325–333, 1997.
4. `BOMBIERI-LAGARIAS-1999`: E. Bombieri, J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*, J. Number Theory 77(2), 274–287, 1999.
5. `ROBIN-1984`: G. Robin, *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*, J. Math. Pures Appl. 63, 187–213, 1984.
6. `LAGARIAS-2002`: J. C. Lagarias, *An elementary problem equivalent to the Riemann hypothesis*, Amer. Math. Monthly 109(6), 534–543, 2002.
7. `DMV-2006`: H. G. Diamond, H. L. Montgomery, U. M. A. Vorhauer, *Beurling primes with large oscillation*, Math. Ann. 334, 1–36, 2006.
8. `WEIL-1948`: A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Hermann, Paris, 1948 (RH for function fields over $\mathbb{F} _ q$).
