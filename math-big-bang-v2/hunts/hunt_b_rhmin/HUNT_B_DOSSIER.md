# Frontier Hunt B Dossier (`RH-Min`): High-Width Ring-2 Weil Positivity ($N = 32 \to 256$), Schur/Verblunsky Mining, $10^8$-Eval Carry-Dictionary vs. 6-Beurling Falsification, & High-CA Robin/Lagarias + Li $1 \dots 32$

**Hunt ID:** `hunt_b_rhmin`  
**Pre-Compute Mechanism Card:** [MECHANISM_CARD.md](MECHANISM_CARD.md) (`MC-HUNT-B-RHMIN-20261123`)  
**Master Evidence Receipt:** [hunt_b_rhmin.json](../../evidence/hunts/hunt_b_rhmin.json) (`84,005 B`, `verdict = PASS`, `JSON_VIOLS = 0`, `BIND_VIOLS = 0`)  
**Clean-Room Verifiers:** [verify_hunt_b.py](verify_hunt_b.py) + [oracle_hunt_b.py](../../tests/oracles/oracle_hunt_b.py) (`python-flint 0.9.0`, `sympy 1.14.0`)  
**Ring-2 Dual Checkers:** Standalone C99 (`siv3_check_gcc_o2.exe`) == Rust (`siv3.exe`) on opposite L3 CCXs with fresh 128-bit CSPRNG `--nonce`, `axiom_mask = 0x0000`, `slab_caps = 0`, `0` dead `WORD_SLICE_LIT`s, `0` uncovered `WordSliceArena` words across **11/11** exported `.slab` slabs (`E:\math-big-bang-v2\hunts\hunt_b\`).

> [!IMPORTANT]
> **Mandatory Scientific Scope Disclaimer (`AGENTS.md` 2026-11-07 & 2026-11-11):**
> **NO route to proving or disproving the Riemann Hypothesis is claimed by this hunt, and none is known.**
> Every artifact reported below is a certified finite binary/algebraic laboratory result:
> - Finite-width Weil positivity ($W _ {\mathbb{Z}, N} \succeq 0$ at $N \in \{32, 64, 128, 256\}$, $T = 2$) certifies positive definiteness only on a fixed test-function subspace of compact support $[-1, 1]$ and says **nothing** about whether off-line Riemann zeta zeros exist.
> - Finite-index Li positivity ($\lambda _ 1 \dots \lambda _ {32} > 0$) and finite-$n$ Lagarias/Robin inequalities on colossally abundant integers ($55440 \dots 6983776800$) say **nothing** about asymptotic positivity as $k \to \infty$ or $n \to \infty$.
> - Passing a 6-system adversarial Beurling falsifier is a **necessary** sanity filter to eliminate weak proof-mining lemmas, **not** a sufficient condition for RH.
> - All literature equivalences (`WEIL-1952`, `BOMBIERI-2000`, `LI-1997`, `BOMBIERI-LAGARIAS-1999`, `ROBIN-1984`, `LAGARIAS-2002`, `DMV-2006`, `WEIL-1948`, `ALAOGLU-ERDOS-1944`) remain strictly isolated as unformalised `paper_inputs`.

---

## 1. Executive Summary

| Objective | Certified Deliverable | Key Verified Metrics | Ring-2 & Clean-Room Oracle Status |
| :--- | :--- | :--- | :--- |
| **B1** | $O(1)$-code looped 128-bit `SilVM-0` Toeplitz-$LDL^T + R _ {\mathrm{SDD}}$ Weil positivity across $N \in \{32, 64, 128, 256\}$ ($T = 2$) & Schur/Verblunsky pivot mining | Constant **`319` program words** at all 4 widths; $N = 256$ `zone_a = 278,528 B` vs. `1,561,037,160 B` naive unrolled LB (**`5,604.59x` Zone-A compression**, **`5,828.91x` slice-bit compression**; naive exceeds `MAX_SLICE_WORDS = 2,097,152` for $N \ge 64$); Verblunsky spikes $\kappa _ k^2$ lock onto $\ln(5) \approx 1.609$ and $\ln(7) \approx 1.946$; spectral gap anomaly $\lambda _ {\min}(W _ {256}) \ll D _ {255}$ discovered | **4/4** opposite-CCX C99==Rust PASS (`0` dead slices); **4/4** `flint.fmpz_mat` exact $Q^2 W - L D L^T$ SDD + independent 512-bit `flint.arb` LDLT PASS |
| **B2** | Live RX 7900 XTX carry-dictionary (`F_2[x]` vs. `Z` + `qN = M^k + R`, $k \in \{2, 3, 4\}$) + 6-Beurling Weil-16 screen + 36-invariant pruning + Ring-2 universal theorem promotion | **`100,663,296`** carry evals (**`563.3M` evals/s**, `0` $\mathbb{F} _ 2$ Frobenius errs, `0` $\mathbb{F} _ 2$ right-dist errs, `0` $qN = M^k + R$ envelope viols) + **`33,554,432`** 6-Beurling Weil-16 evals (`4,194,304` vecs $\times$ `8` mats, **`799.4M` quad/s**, `F2_neg = 0`, `Z_neg = 0`, `B1..B6_neg = [1270, 6423, 15367, 28914, 22369, 514067]`, `2 MiB` peak VRAM); **`26/36`** invariants deterministically PRUNED, **`5`** retained (`6/6` kills), **`5`** promoted into **12 CLOSED Ring-2 universal/coinductive theorems** | `0` HSACO FP/scratch viols; bit-exact GPU==CPU prefix & tail replay + `B == B//4` invariance; **3/3** promoted slabs opposite-CCX PASS (`0` undischarged `OP_PI`/`OP_IDF` premises); `flint.fmpz_mat` confirms `F_2, Z` SPD and **6/6** Beurling indefinite |
| **B3** | Ring-2 `DBall<4>` Li positivity $\lambda _ 1 \dots \lambda _ {32} > 0$ (`n_hasse = 180`), 7 high-CA Lagarias & Robin integers (`55440..6983776800`, 14 certs) with in-VM factored prime-power $\sigma(n)$ verifier (`LAGF301`), + anti-vacuity refutations | Li `1..32` (`119` prog words, `7,797` VM steps); `ANTI-VAC` Beurling-5 $\sigma _ 0 = 7/8$ negative at 14 indices (`k = 7, 8, 9, ...`); 7 consecutive CA integers $> 5040$ up to $6,983,776,800$ (`2,559` prog words, in-VM trial-division primality + exact $\prod p _ i^{e _ i}$ & $\sigma(n)$); `ANTI-VAC` factored Robin($5040$) refutation | **4/4** slabs opposite-CCX PASS; `flint.arb_series` (1024-bit) verifies all 32 Li balls; `sympy.isprime`/`divisor_sigma` + `flint.arb.digamma` verify all 14 CA entries + `5040` |
| **B4** | Clean-room off-Cert-Plane verifier, live Zone-A exploit probes, live 1-bit tamper probes, & `verify_v3` Tier-1/HSACO/receipt audit | **11/11** slabs audited (`0` dead slices, `0` uncovered arena words); **6/6** extracted Zone-A bytecode soundness exploits blocked; **2/2** live 1-bit `.slab` tamper flips rejected by both C99 and Rust; **`0`** Tier-1 / HSACO / JSON / receipt-binding violations; **`0`** `__pycache__` | **VERDICT = PASS** (`verify_hunt_b.py` + `oracle_hunt_b.py`) |

---

## 2. Objective B1 — High-Width Ring-2 Weil Positivity ($N = 32 \to 256$), Real $\Delta\mathrm{MDL}$, & Schur/Verblunsky Mining

### 2.1 Architecture & Soundness Bounds (Zero `mod 2^64` Holes)

Phase 3's looped `WEILV301` checker (`324` words) computed all $N^2$ entries without exploiting lower-triangle symmetry, which would exceed `MAX_SLAB_VM_STEPS = 2^30` ($1,073,741,824$) at $N = 256$. In [weil_highwidth.py](weil_highwidth.py), we built ONE constant **`319`-word** symmetry-optimized, register-resident looped 128-bit signed `SilVM-0` verifier supporting any $N \in [1, 256]$ (`WEILV301` `mode == 3`) with `B.slice_zero(1040)` (`0` dead slices!).

During $N = 256$ construction, we empirically found that `scale_pow2 = 34` ($w _ 0 = 463,129,736 < 2^{29}$) and witness denominator $Q = 2^{24} = 16,777,216$ were needed to clear the tiny minimum eigenvalue $\lambda _ {\min}(W _ {256})$ (see §2.3). Accordingly, we refined the pre-compute card bounds from $(Q \le 2^{20}, |L| \le 2^{24})$ to $(Q \le 2^{28}, |L| \le 2^{30})$, which remain **100% overflow-proof in exact signed 128-bit arithmetic**:
- $Q \in [1, 2^{28}] \implies Q^2 \le 2^{56} < 2^{64}$ (exact unsigned 64-bit);
- $|w _ d| \le 2^{30} \implies |Q^2 w _ d| \le 2^{86} \ll 2^{126}$;
- $|L _ {i,k}| \le 2^{30} \implies |L _ {i,k} L _ {j,k}| \le 2^{60} < 2^{63}$ (exact two's-complement signed 64-bit!) and $|L _ {i,j} Q| \le 2^{58} < 2^{63}$;
- $D _ k \in [1, 2^{30}] \implies |\sum _ {k=0}^{j} L _ {i,k} L _ {j,k} D _ k| \le 256 \cdot 2^{90} = 2^{98} \ll 2^{126}$ (28 bits of headroom below signed 128-bit overflow!), and row sums $|R _ {i,j}|$ stay $< 2^{107} \ll 2^{128}$ with an explicit unsigned 128-bit carry-out rejection guard.

### 2.2 Certified Scaling & Real $\Delta\mathrm{MDL}$ Compression Table ($N = 32 \to 64 \to 128 \to 256$, $T = 2$)

| Width $N$ | `scale_pow2` | Gershgorin Shift | Witness $Q$ / `diag_shift` | Looped Prog / Data Words | Naive Unrolled Prog Words | Zone A (B) vs. Naive LB (B) | $\Delta\mathrm{MDL}$ Slice Bits (`comp_x100`) | Zone-A Comp (`x100`) | `SilVM-0` Steps (CCX ms) | Slab Merkle Root (16 hex) | Opposite-CCX $R _ N$ (16 hex) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **32** | 24 | 91 | $16,384$ / $1,205$ | **319** / 565 | 447,912 (live Ring-2) | **16,384** vs. 3,608,576 (live) | 28,743,232 (`50904`, **509.04x**) | `22025` (**220.25x**) | 544,437 (116 ms) | `b6a2841588c4363a` | `607bab7bbb407dd6` |
| **64** | 28 | 483 | $262,144$ / $2,903$ | **319** / 2,149 | 3,275,560 (`> MAX_SLICE`) | **28,672** vs. 26,278,760 | 210,006,592 (`133055`, **1,330.55x**) | `91653` (**916.53x**) | 3,595,317 (468 ms) | `a191ee64344de3c8` | `67a2f042d33a49b6` |
| **128** | 30 | 905 | $1,048,576$ / $1,660$ | **319** / 8,389 | 24,983,080 (`> MAX_SLICE`) | **77,824** vs. 200,136,040 | 1,600,465,472 (`287275`, **2,872.75x**) | `257164` (**2,571.64x**) | 25,868,085 (3,367 ms) | `74ed41abe1475105` | `b58863141623d1eb` |
| **256** | 34 | 3,279 | $16,777,216$ / $3,134$ | **319** / 33,157 | 194,997,288 (`> MAX_SLICE`) | **278,528** vs. 1,561,037,160 | 12,486,089,280 (`582891`, **5,828.91x**) | `560459` (**5,604.59x**) | 195,652,917 (24,608 ms) | `fad6762fd38669af` | `2fb5bf0b440a9a7f` |

Every slab was independently re-decoded from raw Zone-A `WORD_SLICE_LIT`s by `tests/oracles/oracle_hunt_b.py` and verified via exact `flint.fmpz_mat` $Q^2 W - L D L^T$ SDD AND independent 512-bit `flint.arb` LDLT. Note that for $N \ge 64$, the naive unrolled verifier exceeds SLIR-v3's `MAX_SLICE_WORDS = 2,097,152` and cannot even be represented, whereas the constant-code `319`-word looped verifier certifies $N = 256$ in **`278 KiB`** and **`24.6 s`** across opposite L3 CCXs.

### 2.3 Structural Discovery: Schur/LDLT Pivot Monotonicity, Log-Prime Verblunsky Spikes, & the $\lambda _ {\min} \ll D _ {N-1}$ Spectral Anomaly

Mining the unshifted Toeplitz Schur/LDLT factorizations $W _ {\mathbb{Z}, N} = L D L^T$ (independently confirmed to $\le 2$ micro-units by 512-bit `flint.arb` LDLT) revealed three sharp mathematical structures:

1. **Strict Szegő Pivot Monotonicity ($D _ 0 \ge D _ 1 \ge \dots \ge D _ {N-1} > 0$) at All Four Widths:**

| Width $N$ | $D _ 0$ ($\times 10^{-6}$) | $D _ {N/2}$ ($\times 10^{-6}$) | $D _ {N-1}$ ($\times 10^{-6}$) | $D _ {N-1} / D _ 0$ (ppm) | $D _ {N-1} / D _ {N/2}$ (ppm) | Dominant Lag-1 Multiplier $L _ {i, i-1}$ Tail (ppm) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **32** | 91,676 | 35,641 | 27,723 | 302,403 | 777,848 | $-1,122,964$ (spread 38,972) |
| **64** | 65,790 | 30,282 | 22,129 | 336,358 | 730,761 | $-1,118,649$ (spread 65,394) |
| **128** | 43,298 | 25,208 | 17,108 | 395,115 | 678,659 | $-1,000,423$ (spread 158,510) |
| **256** | 26,958 | 19,091 | 13,192 | 489,369 | 691,024 | $-793,483$ (spread 160,217) |

2. **Verblunsky Reflection Spikes $\kappa _ k^2 = (D _ {k-1} - D _ k) / D _ {k-1}$ Lock onto Exact Log-Primes $\ln(p)$:**
   Aside from the boundary step $k = 1$ ($u = T/N$, driven by the sharp diagonal Archimedean spike), the highest-amplitude interior Levinson–Durbin reflection coefficients at high resolution lock directly onto the prime-power support of the explicit formula inside $u \in (0, 2]$:
   - At $N = 64$: $k = 34 \implies u = 68/64 = 1.062500$ (adjacent to $\ln 3 \approx 1.098612$, $\kappa^2 = 46,708\text{ ppm}$).
   - At $N = 128$: **$k = 102 \implies u = 204/128 = 1.593750$** ($\ln 5 \approx 1.609438$, **$\kappa^2 = 61,970\text{ ppm}$** — the single largest spike across the entire matrix!), **$k = 124 \implies u = 248/128 = 1.937500$** ($\ln 7 \approx 1.945910$, $\kappa^2 = 21,771\text{ ppm}$), and $k = 65 \implies u = 1.015625$ ($\ln 3$ shoulder, $\kappa^2 = 18,976\text{ ppm}$).
   - At $N = 256$: **$k = 248 \implies u = 496/256 = 1.937500$** ($\ln 7 \approx 1.945910$, **$\kappa^2 = 29,343\text{ ppm}$**), **$k = 205 \implies u = 410/256 = 1.601562$** ($\ln 5 \approx 1.609438$, **$\kappa^2 = 23,181\text{ ppm}$**), and $k = 244 \implies u = 1.906250$ ($\ln 7$ shoulder, $\kappa^2 = 11,999\text{ ppm}$).

3. **Critical Engineering Finding — The $\lambda _ {\min}(W _ N) \ll D _ {N-1}$ Spectral Gap Anomaly:**
   Although the last Schur pivot $D _ {255} \approx 0.013192$ remains nearly half of $D _ 0$ ($48.94\%$), binary-searching the exact positive-definiteness threshold of $W _ {256} - \delta I$ revealed $\lambda _ {\min}(W _ {256}) \approx 6,268 \cdot 2^{-34} \approx 3.65 \times 10^{-7}$ — **over $36,000\times$ smaller than $D _ {255}$**! This explains why naive `+2`/entry rounding shifts fail completely at $N \ge 64$, and why exact tight nearest-rounding plus dyadic Gershgorin radius accumulation (`gershgorin_shift = 3,279 < 6,268`) was essential to certify $N = 256$ without losing positivity.

---

## 3. Objective B2 — $10^8$-Eval RX 7900 XTX Carry-Dictionary & 6-System Beurling Pruning

### 3.1 Live RX 7900 XTX Execution & Bit-Exact Replay Telemetry

Kernel [bb3_hunt_b_carry.hip](bb3_hunt_b_carry.hip) compiled cleanly (`-Wall -Wextra -Werror`) to `E:\math-big-bang-v2\hunts\hsaco\bb3_hunt_b_carry.hsaco` (`31,176 B`, `verify_v3.inspect_hsaco_file` = **`0` violations**: `0` FP ops, `0` scratch/spills, Wave32, LDS $\le 32\text{ KiB}$, VGPR $\le 96$) and executed on **AMD Radeon RX 7900 XTX** (`runtime_ver = 60551382`, peak VRAM = **`2,097,152 B` = `2 MiB` $\ll 6\text{ GiB}$ slot cap**) inside `GpuSlotLease`:

| GPU Kernel Stage | Logical Evaluations | Throughput | GPU Kernel Wall Time | Prefix & `B == B//4` BLAKE3 (exact match) | Tail Replay BLAKE3 (exact match) | Key Exact Integer Totals |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| `bb3_hunt_b_carry_scan_agg` (`seed = 0x48554e5442524831`, 24 chunks $\times$ $2^{22}$) | **`100,663,296`** | **`563,255,922` / s** | 178.7 ms | `e72d7e84ec03ff18...` (`== B//4`, `== CPU`) | `05c2dfc08962534f...` (`wid >= 100,659,200`, `== CPU`) | **`frob_f2_err = 0`**, `frob_z_nz = 100,663,296`; **`dist_f2_err = 0`**, `dist_z_nz = 100,663,296`; **`quadric_env_viol = 0`** ($k \in \{2, 3, 4\}$); exact $R = 0$ hits: `k2 = 421`, `k3 = 6`, `k4 = 1`, `f2_zero = 0`; `|R| <= M`: `50,342,635` (50.01%); mean carry popcount: `mul = 60.89 bits`, `add = 30.99 bits`, `qN = 11.94 bits`; XOR digest `0x1d173d26f887b2b6` |
| `bb3_hunt_b_beurling6_eval` (`seed = 0x48554e5442424555`, $2^{22}$ vecs $\times$ 8 mats) | **`33,554,432`** | **`799,362,309` / s** | 42.0 ms | `909876c2af3c28cc...` (`== B//4`, `== CPU`) | `dd40a1edb0a276f0...` (`== CPU`) | **`F2_neg = 0`**, **`Z_neg = 0`**; **all 6 Beurling systems caught with strictly negative quadratic forms**: `B1 = 1,270`, `B2 = 6,423`, `B3 = 15,367`, `B4 = 28,914`, `B5 = 22,369`, `B6 = 514,067` (every negative vector simultaneously positive on $\mathbb{F} _ 2$ and $\mathbb{Z}$!) |

### 3.2 Six-System Adversarial Beurling Falsifier Suite ($\sigma _ 0 \in \{5/8, 3/4, 7/8\}$)

Using the exact zero-mass-preserving off-line Weil shift $\Delta K _ {\beta, \gamma}(u) = (\cosh(\beta u) - 1)\cos(\gamma u)$ (note: $\Delta K(0) = 0$, $\Delta K \equiv 0 \iff \beta = 0$, and negative eigenvalues scale as $\beta^2 = (\sigma _ 0 - 1/2)^2$ in exact `1 : 4 : 9` ratio across $\sigma _ 0 \in \{5/8, 3/4, 7/8\}$; `gamma` on `Beurling-2` and `Beurling-4` was calibrated to $3/4$ and $3/2$ so every system exhibits a certified negative Li coefficient within $k \le 32$):

| System | Off-Line $\sigma _ 0$ | $\gamma$ | Calibrated $\mu$ (`/100`) | GPU Neg Vecs ($/ 2^{22}$) | `flint.fmpz_mat` First Non-Pos Pivot | `flint.arb` First Neg Li $k$ (Count in $1..32$) | Chebyshev PNT Band |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`Beurling-1`** | **$5/8$** | $1$ | 20,000 | **1,270** | Pivot **7** (passes $7 \times 7$!) | **$k = 20$** (4 neg) | PASS (fooled) |
| **`Beurling-2`** | **$5/8$** | $3/4$ | 20,000 | **6,423** | Pivot **7** (passes $7 \times 7$!) | **$k = 5$** (10 neg) | PASS (fooled) |
| **`Beurling-3`** | **$3/4$** | $1$ | 10,000 | **15,367** | Pivot **6** (passes $6 \times 6$!) | **$k = 7$** (12 neg) | PASS (fooled) |
| **`Beurling-4`** | **$3/4$** | $3/2$ | 5,000 | **28,914** | Pivot **5** (passes $5 \times 5$!) | **$k = 20$** (4 neg) | PASS (fooled) |
| **`Beurling-5`** | **$7/8$** | $1$ | 5,000 | **22,369** | Pivot **6** (passes $6 \times 6$!) | **$k = 7$** (14 neg) | PASS (fooled) |
| **`Beurling-6`** | **$7/8$** | $3/2$ | 2,500 | **514,067** | Pivot **4** (passes $4 \times 4$!) | **$k = 10$** (10 neg) | PASS (fooled) |

### 3.3 Complete 36-Invariant Automatic Beurling Pruning Table (`P` = Passed/Fooled, `X` = Killed)

| ID | Candidate Invariant | $\mathbb{F} _ 2$ | $\mathbb{Z}$ | `B1` ($5/8$) | `B2` ($5/8$) | `B3` ($3/4$) | `B4` ($3/4$) | `B5` ($7/8$) | `B6` ($7/8$) | Kills | Decision |
| :--- | :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :--- |
| `I01` | Weil diagonal $W _ {0,0} > 0$ | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I02` | Weil trace $\mathrm{tr}(W) > 0$ | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I03` | $2 \times 2$ adjacent minor ($d = 1$) | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I04` | $2 \times 2$ lag-2 minor ($d = 2$) | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I05` | $2 \times 2$ lag-3 minor ($d = 3$) | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I06` | $2 \times 2$ lag-4 minor ($d = 4$) | 1 | 1 | P | P | P | P | P | X | 1/6 | **PRUNED** |
| `I07` | Leading $3 \times 3$ principal minors | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I08` | Leading $4 \times 4$ principal minors | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I09` | Leading $6 \times 6$ principal minors | 1 | 1 | P | P | P | X | P | X | 2/6 | **PRUNED** |
| `I10` | Fixed alternating probe $(1, -1, \dots)$ | 1 | 1 | P | P | P | P | P | X | 1/6 | **PRUNED** |
| `I11` | Fixed constant probe $(1, 1, \dots)$ | 1 | 1 | P | P | P | X | P | X | 2/6 | **PRUNED** |
| `I12` | Fixed even-index probe | 1 | 1 | P | P | P | P | P | X | 1/6 | **PRUNED** |
| `I13` | Fixed odd-index probe | 1 | 1 | P | P | P | P | P | X | 1/6 | **PRUNED** |
| `I14` | Fixed linear-gradient probe $(i - 7)$ | 1 | 1 | P | X | X | P | X | P | 3/6 | **PRUNED** |
| `I15` | Fixed 3-tap sparse probe | 1 | 1 | P | P | P | P | P | X | 1/6 | **PRUNED** |
| `I16` | Frobenius norm $\|W\| _ F^2 > 0$ | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I17` | Chebyshev PNT band $[1/2, 3/2]$ | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I18` | Mertens prime-power weight positivity | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I19` | Li positivity $\lambda _ 1 > 0$ | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I20` | Truncated Li $\lambda _ {1..4} > 0$ | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I21` | Truncated Li $\lambda _ {1..6} > 0$ | 1 | 1 | P | X | P | P | P | P | 1/6 | **PRUNED** |
| `I22` | **Phase-3 Li $\lambda _ {1..8} > 0$** | 1 | 1 | **P** | X | X | **P** | X | **P** | **3/6** | **PRUNED** (fooled by `B1`, `B4`, `B6`!) |
| `I23` | Truncated Li $\lambda _ {1..12} > 0$ | 1 | 1 | **P** | X | X | **P** | X | X | 4/6 | **PRUNED** (fooled by `B1`, `B4`!) |
| `I24` | Truncated Li $\lambda _ {1..16} > 0$ | 1 | 1 | **P** | X | X | **P** | X | X | 4/6 | **PRUNED** (fooled by `B1`, `B4`!) |
| `I25` | Li initial growth $\lambda _ 2 > \lambda _ 1$ | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I26` | Lag-1 dominance $|W _ {0,1}| < W _ {0,0}$ | 1 | 1 | P | P | P | P | P | P | 0/6 | **PRUNED** |
| `I27` | **Full $16 \times 16$ GPU Weil PSD ($2^{22}$ vecs)** | 1 | 1 | X | X | X | X | X | X | **6/6** | **RETAINED** |
| `I28` | **Full $16 \times 16$ Schur/LDLT all $D _ k > 0$** | 1 | 1 | X | X | X | X | X | X | **6/6** | **RETAINED** |
| `I29` | **Verblunsky stability $0 < D _ k \le D _ {k-1}$** | 1 | 1 | X | X | X | X | X | X | **6/6** | **RETAINED** |
| `I30` | **Hunt B Li $\lambda _ {1..32} > 0$** | 1 | 1 | X | X | X | X | X | X | **6/6** | **RETAINED** |
| `I31` | **Joint Weil-16 + Li $1..32$ gate** | 1 | 1 | X | X | X | X | X | X | **6/6** | **RETAINED** |
| `I32` | $\mathbb{F} _ 2[x]$ `clmul_lo` XOR right-distributivity | 1 | 0 | X | X | X | X | X | X | 6/6 | **PROMOTED (Ring-2)** |
| `I33` | $\mathbb{F} _ 2[x]$ char-2 XOR annihilation $x \oplus x = 0$ | 1 | 0 | X | X | X | X | X | X | 6/6 | **PROMOTED (Ring-2)** |
| `I34` | Carried-$\mathbb{Z}$ Frobenius defect $(a+b)^2 = (a^2+b^2) + 2ab$ | 0 | 1 | P | P | P | P | P | P | — | **PROMOTED (Ring-2)** |
| `I35` | $qN = M^k + R$ exact step gaps $(M+1)^k - M^k$ ($k \in \{2,3,4\}$) | 1 | 1 | P | P | P | P | P | P | — | **PROMOTED (Ring-2)** |
| `I36` | Coinductive 2-adic LSB carry-save bisimulation (`IMBISIM1`) | 0 | 1 | P | P | P | P | P | P | — | **PROMOTED (Ring-2)** |

**Key Negative Lesson from Beurling Pruning:** Phase 3's `Li 1..8` criterion (`I22`) is fooled by **3 out of 6** adversarial Beurling systems (`Beurling-1` at $\sigma _ 0 = 5/8$, `Beurling-4` at $\sigma _ 0 = 3/4$, and even `Beurling-6` at $\sigma _ 0 = 7/8$), and even `Li 1..16` (`I24`) is fooled by both `Beurling-1` and `Beurling-4` ($k _ {\mathrm{first}} = 20$). Similarly, every fixed-probe vector and every leading principal minor up to $6 \times 6$ is defeated. Only full-width positivity (`I27..I29`) and extended Li (`I30`, $k = 1..32$) killed all 6/6 — and even those remain strictly finite-width / finite-index necessary filters!

### 3.4 Twelve Promoted 100% Closed Universal & Coinductive Ring-2 Theorems

Built in [carry_universal_theorems.py](carry_universal_theorems.py) with `axiom_mask = 0x0000`, `slab_caps = 0`, `0` dead slices, and syntactically verified by `oracle_hunt_b.py` to have **ZERO undischarged `OP_PI`/`OP_IDF` hypotheses** (`11/11` universal theorems start with pure `Word64`/`Nat` `OP_PI` binders terminating directly in `OP_IDF = 0x28`):

| Ring-2 Slab | Items | Zone A (B) | Merkle Root (16 hex) | Opposite-CCX $R _ N$ (16 hex) | Closed Theorems Certified (`C99 == Rust`) |
| :--- | :---: | :---: | :--- | :--- | :--- |
| `univ_w64_f2_carry_free.slab` | **7** | 16,384 | `3e78814a3b9f4032` | `1a6bcf9297a51e4b` | `w64_xor_self_zero` ($\forall x, x \oplus x = 0$), `w64_xor_zero_r`, `w64_xor_comm`, `w64_xor_assoc`, `w64_shl_xor`, `w64_clmul_lo_zero_r`, `w64_clmul_lo_xor_right` ($\forall a\,b\,c : \mathrm{Word64}$ — all $2^{192}$ triples via `w64_bin_rec` + `ax_w64_ext` + `ax_w64_clmul_lo_spec`!) |
| `univ_nat_z_quadric_frob.slab` | **4** | 20,480 | `2ec902882da8bc12` | `f193f3a9965d4d2a` | `nat_z_frobenius_defect` ($\forall a\,b : \mathbb{N}, (a+b)^2 = (a^2+b^2) + 2ab$), `nat_quadric_step_k2` ($(m+1)^2 = m^2 + 2m + 1$), `nat_quadric_step_k3` ($(m+1)^3 = m^3 + 3m^2 + 3m + 1$), `nat_quadric_step_k4` ($(m+1)^4 = m^4 + 4m^3 + 6m^2 + 4m + 1$) |
| `im_cocegis_2adic_carry_save.slab` | **1** | 12,288 | `d0a7301f2a571296` | `7937b5aa0304f9c0` | `im_cocegis_2adic_carry_save_bisim` (`IMBISIM1`, `MODE_LSB`, $r = 2$, $c _ 0 = 0$, $B = 1$, 2 carry states $\{0, 1\}$, 6 transitions obeying $d _ 1 + c _ q = d _ 2 + 2 c _ {q'}$) |

---

## 4. Objective B3 — Exact Ring-2 `DBall<4>` Li $\lambda _ 1 \dots \lambda _ {32}$ & High-CA Factored Lagarias/Robin

Built in [high_ca_robin_li32.py](high_ca_robin_li32.py), extending both Li (`k = 1..32`) and Lagarias/Robin (all **7 consecutive colossally abundant integers $> 5040$** up to $6,983,776,800$, exceeding our pre-registered 5-integer target):

1. **Li Positivity $\lambda _ 1 \dots \lambda _ {32} > 0$ (`pos_li_nonneg_1_to_32.slab`):**
   - Computed with `n_hasse = 180` and Cauchy-circle outward remainder $|R _ N(m)| \le (N + 5) \cdot 2^{m + 2 - N}$ in pure-integer `DBall<4>`; checked by a `119`-word looped `SilVM-0` `LICRV301` verifier (`7,797` VM steps, Merkle `29547315a13e74f1`, $R _ N$ `8977b5b15990f951`).
   - Independently cross-checked at **1024-bit precision** via `flint.arb_series` in `oracle_hunt_b.py` (`32/32` strict containment and $\mathrm{lo}(\lambda _ k) > 0$).
   - **Anti-Vacuity (`anti_vac_huntb_li_beurling5.slab`, Merkle `7c766722ebead78b`):** Syntactic `Pi (_ : Spec_Li), Empty` refuting the real `DBall<4>` Li sequence of `Beurling-5` ($\sigma _ 0 = 7/8$), negative at 14 indices $k \in \{7, 8, 9, 14, 15, 16, 21, 22, 23, 24, 28, 29, 30, 31\}$.

2. **High-CA Factored Prime-Power Lagarias & Robin (`pos_high_ca_lagarias_robin.slab`, `LAGF301`):**
   - Unlike naive trust-$\sigma(n)$ tables, our `2,559`-word looped `SilVM-0` `LAGF301` verifier proves **inside the VM** for every entry: (i) strictly ascending prime factors $p _ 1 < \dots < p _ m \le 65535$, (ii) exhaustive binary shift-subtract trial-division primality of every $p _ j$, (iii) overflow-checked exact 64-bit reconstruction $\prod p _ j^{e _ j} = n$ and $\prod (1 + p _ j + \dots + p _ j^{e _ j}) = \sigma(n)$, and (iv) `SilVMDBallALU` verification of $\mathrm{rhs} - \sigma(n) > 0$!
   - Certified all **7 consecutive CA stress integers $> 5040$** (14 total Lagarias + Robin certs; Merkle `66649528167d5452`, $R _ N$ `4c61210426714953`, `213,579` VM steps):

| Colossally Abundant $n$ | Prime Factorization (Checked In-VM + `sympy.isprime`) | Exact $\sigma(n)$ (Checked In-VM + `sympy.divisor_sigma`) | Lagarias (`flint.arb.digamma`) | Robin (`flint.arb`) |
| :---: | :--- | :---: | :---: | :---: |
| `5040` *(ANTI-VAC)* | $2^4 \cdot 3^2 \cdot 5 \cdot 7$ | `19,344` | *(holds)* | **VIOLATED (`Pi -> Empty`, Merkle `59fd5cfd643724a3`)** |
| **`55,440`** | $2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11$ | `232,128` | PASS (Ring-2 + Flint) | PASS (Ring-2 + Flint) |
| **`720,720`** | $2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ | `3,249,792` | PASS (Ring-2 + Flint) | PASS (Ring-2 + Flint) |
| **`1,441,440`** | $2^5 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ | `6,604,416` | PASS (Ring-2 + Flint) | PASS (Ring-2 + Flint) |
| **`4,324,320`** | $2^5 \cdot 3^3 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ | `20,321,280` | PASS (Ring-2 + Flint) | PASS (Ring-2 + Flint) |
| **`21,621,600`** | $2^5 \cdot 3^3 \cdot 5^2 \cdot 7 \cdot 11 \cdot 13$ | `104,993,280` | PASS (Ring-2 + Flint) | PASS (Ring-2 + Flint) |
| **`367,567,200`** | $2^5 \cdot 3^3 \cdot 5^2 \cdot 7 \cdot 11 \cdot 13 \cdot 17$ | `1,889,879,040` | PASS (Ring-2 + Flint) | PASS (Ring-2 + Flint) |
| **`6,983,776,800`** | $2^5 \cdot 3^3 \cdot 5^2 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19$ | `37,797,580,800` | PASS (Ring-2 + Flint) | PASS (Ring-2 + Flint) |

---

## 5. Objective B4 — Clean-Room Verification, Live Exploit Suite, & Tamper Audit

Executing [verify_hunt_b.py](verify_hunt_b.py) (which invokes [oracle_hunt_b.py](../../tests/oracles/oracle_hunt_b.py) as an isolated child subprocess with zero Cert-Plane imports) verified:

- **Static & Binary Hygiene:** `0` `verify_v3` Tier-1 violations across all Hunt B `.py`, `.hip`, `.md`, and `.json` files; `0` AMDGCN FP/scratch violations on `bb3_hunt_b_carry.hsaco`; `0` receipt-binding violations on `evidence/hunts/hunt_b_rhmin.json`; `0` `__pycache__` / `.pyc`; every file `< 1,000,000 B`.
- **Zone-A Coverage (`11/11` slabs):** `total_dead_slices = 0`, `total_uncovered_arena_words = 0`, `axiom_mask = 0x0000`, `slab_caps = 0`, opposite-CCX C99==Rust `parity_ok = True` on all 11 slabs.
- **Live Extracted-Bytecode Soundness Exploits (`6/6` BLOCKED):**
  1. `EX-WEIL-2P32-WRAP` (`2^32` wraparound in `WEILV301` `L` entry) $\to$ `r0 = 0` BLOCKED.
  2. `EX-WEIL-ZERO-PIVOT` ($D _ k = 0$ in `WEILV301`) $\to$ `r0 = 0` BLOCKED.
  3. `EX-LAGF-COMPOSITE-FACTOR` (injecting composite $p = 4$ in `LAGF301`) $\to$ `r0 = 0` BLOCKED.
  4. `EX-LAGF-DUPLICATE-PRIME` (repeating $p = 2, 2$ in `LAGF301`) $\to$ `r0 = 0` BLOCKED.
  5. `EX-LAGF-FORGED-SIGMA` (claiming forged lower $\sigma(55440) = 100000$) $\to$ `r0 = 0` BLOCKED.
  6. `EX-LAGF-FORGED-MARGIN-5040` (splicing positive margin onto Robin violation $n = 5040$) $\to$ `r0 = 0` BLOCKED.
- **Live 1-Bit `.slab` Tamper Probes (`2/2` REJECTED BY BOTH C99 AND RUST):**
  - Flipping 1 bit at byte offset `512` of temporary copies of `pos_weil_psd_z256.slab` and `pos_high_ca_lagarias_robin.slab` produced non-zero exit codes from **both** `siv3_check_gcc_o2.exe` (`rc != 0`) and `siv3.exe` (`rc != 0`).
