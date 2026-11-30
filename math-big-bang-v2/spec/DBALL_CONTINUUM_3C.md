# `DBALL_CONTINUUM_3C.md` — Frozen `DBall<L>` Binary Layout, `SilVM-0` Engine & `ContinuumCert` Specification (Phase 3C)

**Status:** ACTIVE (Phase 3 Wave 1, Clean-Sheet Master Plan v3.4)
**Owner:** `v3-3c-rhmin`
**Companion Contracts:** [SEMANTIC_ORACLE_GATE.md](SEMANTIC_ORACLE_GATE.md), [2LTT-SILICON-A.md](2LTT-SILICON-A.md)
**Zero-Float Law:** 100% pure-integer binary arithmetic on the Cert Plane (`units/dball/`, `SilVM-0` bytecode, `.slab` Zone-A payloads, `evidence/*.json`). Independent cross-validation uses `python-flint 0.9.0` (`flint.arb` at $\ge 1024$-bit working precision) strictly off the Cert Plane inside `tests/oracles/oracle_rh_dball.py`.

---

## 1. Frozen `DBall<L>` Binary Word Layout ($L \in \{1, 2, 4, 8\}$)

A `DBall<L>` value occupies exactly $L + 2$ unsigned 64-bit little-endian words (`u64`), representing a closed real interval $[c - r, c + r]$ or a propagated trap sentinel (`trap = 1`):

| Word Index | Field Layout (Little-Endian `u64`) | Semantics |
| :--- | :--- | :--- |
| `w0` | `bits[0..29]` = `e _ m : i30` (two's complement)<br>`bit[30]` = `sign : u1` (`0 = +`, `1 = -`)<br>`bit[31]` = `trap : u1` (`0 = valid`, `1 = trapped`)<br>`bits[32..61]` = `e _ r : i30` (two's complement)<br>`bits[62..63]` = `log2 _ L : u2` (`0->1, 1->2, 2->4, 3->8`) | Packed header word |
| `w1` | `r _ m : u64` | Unsigned 64-bit radius mantissa ($0 \le r _ m \le 2^{64} - 1$) |
| `w2 .. w{L+1}` | `m[0..L-1] : u64` | Unsigned $64 L$-bit little-endian center mantissa $M = \sum _ {i=0}^{L-1} m _ i \cdot 2^{64 i}$ |

### 1.1 Mandatory `i30` Sign Extension & Valid Exponent Envelope
1. **Explicit `i30` Two's-Complement Decode:** Both `e _ m` (`w0 & 0x3FFFFFFF`) and `e _ r` (`(w0 >> 32) & 0x3FFFFFFF`) MUST be sign-extended via:
   ```text
   decode_i30(raw30) = raw30 - (1 << 30)  if (raw30 & (1 << 29)) != 0  else raw30
   ```
   Omitting sign extension (treating `e _ r` or `e _ m` as unsigned `u30`) is a fatal semantic bug targeted by **`SM-15`**.
2. **Valid Exponent Envelope (`E_MAX = 2^28 = 268,435,456`):**
   Valid non-trapped balls require $|e _ m| \le 2^{28}$ and $|e _ r| \le 2^{28}$. Any input or arithmetic result whose exponent satisfies $|e _ m| > 2^{28}$ or $|e _ r| > 2^{28}$ MUST set `trap = 1`.
3. **Mathematical Denotation (when `trap == 0` and $|e _ m|, |e _ r| \le 2^{28}$):**
   ```math
   c = (-1)^{\mathrm{sign}} \cdot M \cdot 2^{e_m}, \qquad r = r_m \cdot 2^{e_r} \ge 0, \qquad \llbracket b \rrbracket = [c - r,\; c + r] \subset \mathbb{R}.
   ```
   When $M = 0$, canonical encoding sets `sign = 0` and `e _ m = 0` ($c = 0$ regardless of `sign` on decode).
4. **Trap Propagation Law:** If ANY operand of `neg`, `add`, `sub`, `mul`, `div`, `TaylorZonoModel`, or certificate check has `trap == 1` (or out-of-bounds exponent, or mismatched $L$), the output MUST have `trap == 1` (and boolean predicates `sub_interval` / `le_cert` / `lt_cert` MUST return `false`).

---

## 2. Mandatory `+1` ULP Sticky-Bit Law & Outward Rounding

Because `SilVM-0` defines `w64_shr(x, s) = 0` for $s \ge 64$, naive multi-limb right-shifting silently discards non-zero sub-ULP tails. Every `DBall<L>` operation obeys the **Strict Outward-Rounding & Sticky-Bit Law**:

1. **Mantissa Right-Shift Sticky Bit (`d >= 64 * L` and `0 < d < 64 * L`):**
   Whenever a non-zero $64 L$-bit center mantissa $M > 0$ at exponent $e _ {\mathrm{lo}}$ is aligned to exponent $e _ {\mathrm{hi}} = e _ {\mathrm{lo}} + d$:
   - If $d \ge 64 L$: shifted mantissa is `0`, and since $0 < M \cdot 2^{e _ {\mathrm{lo}}} < 2^{64 L + e _ {\mathrm{lo}}} \le 2^{e _ {\mathrm{hi}}}$, a mandatory **`+1` ULP sticky bit** (`1 * 2^{e _ hi}`) MUST be added into the outward-rounded radius `r _ m`.
   - If $0 < d < 64 L$: shifted mantissa is $M \gg d$; if any dropped bit `(M & ((1 << d) - 1)) != 0`, a mandatory **`+1` ULP sticky bit** (`1 * 2^{e _ hi}`) MUST be added into the outward-rounded radius `r _ m`.
   - Omitting the sticky bit when $d \ge 64 L$ is targeted by **`SM-14`** and **`ANTI-VAC-CONT-2`** (`1 + 2^{-600} <= 1`).
2. **Radius Carry & Overflow (`r _ m == 0xFFFFFFFFFFFFFFFF`):**
   When outward radius addition overflows 64 bits ($s = r _ 1 + r _ 2 + \mathrm{sticky} \ge 2^{64}$):
   - Shift right by 1 with upward ceiling rounding: $r _ {\mathrm{out}} = (s \gg 1) + (s \mathbin{\&} 1)$ and increment $e _ r \leftarrow e _ r + 1$.
   - Specifically, adding `+1` to `r _ m = 0xFFFFFFFFFFFFFFFF` yields `r _ m = 1 << 63` and `e _ r = e _ r + 1`.
   - If the bumped $e _ r > 2^{28}$, MUST set `trap = 1`.
3. **Exact Zero-Containing Divisor Guard (`div`):**
   Before computing `div(a, b)`, compute a strict lower bound $b _ {\min} \le |c _ b| - r _ b$. If $M _ b = 0$ or $|c _ b| \le r _ b$ (i.e., $0 \in \llbracket b \rrbracket$), `div(a, b)` MUST return `trap = 1`.
4. **Exact O(1)-Memory Dyadic Comparison (`sub_interval`, `le_cert`, `lt_cert`):**
   Comparing endpoints across arbitrary valid exponents $e \in [-2^{28}, 2^{28}]$ uses clustered top-down exact cancellation over at most 4 dyadic terms (peak integer width $\le 2,200$ bits, zero huge shifts, 100% exact).

---

## 3. Frozen `WordSlice` Schemas for `SilVM-0` & Clean-Room Re-Decoding

All `WORD_SLICE_LIT` inputs embedded in certified `.slab` artifacts under `E:\math-big-bang-v2\frontier_rhmin\` use explicit 64-bit ASCII magic headers so `tests/oracles/oracle_rh_dball.py` can re-encode and byte-exact verify every payload without importing `units/`:

| Schema Magic (Hex / ASCII) | Layout (`u64` words) | Purpose |
| :--- | :--- | :--- |
| `0x4442414C4C563331` (`DBALLV31`) | `[magic, op_code, L, a[0..L+1], b[0..L+1], c[0..L+1]]` | `DBall<L>` `add`/`sub`/`mul`/`neg`/`sub_interval`/`le_cert` & `ANTI-VAC-CONT-2` |
| `0x4348415254563331` (`CHARTV31`) | `[magic, L, num_charts, domain_lo[0..L+1], domain_hi[0..L+1], charts...]` | `ChartCover` positive & `ANTI-VAC-CONT-3a` (`delta _ {ij} < 0`) |
| `0x42414E4143483331` (`BANACH31`) | `[magic, L, x0[0..L+1], r_star[0..L+1], Y[0..L+1], Z0[0..L+1], Z1[0..L+1]]` | `BanachRadiiCert` positive & `ANTI-VAC-CONT-3b` (`r _ star <= 0`) |
| `0x5441594C4F523331` (`TAYLOR31`) | `[magic, L, deg, x[0..L+1], rem[0..L+1], coeffs[0..deg]..., target[0..L+1]]` | `TaylorZonoModel` positive enclosure check |
| `0x5245414C494D3331` (`REALIM31`) | `[magic, L, witness_id, ball[0..L+1]]` | Concrete `DBall<L>` witnesses for `0`, `-1`, `1/3`, `sqrt(2)` |

---

## 4. Ring-2 Module-A `ContinuumCert` Theorems (`axiom_mask = 0x0000`, `caps = 0`)

All theorems below are verified by opposite-CCX Dual-CPU Ring-2 parity (`siv3_check_gcc_o2.exe == siv3.exe`):

1. **`ANTI-VAC-CONT-1` (`RealIM` Inhabitance):**
   Formalizes Cauchy nested dyadic ball streams in Module A:
   ```text
   RealIM := Sigma (seq : Nat -> DyadicBall),
               (forall k : Nat, Nested(seq (succ k), seq k))
             /\ (forall k : Nat, RadLE2PowNegK(seq k, k))
   ```
   Ships explicit universally quantified (`forall k : Nat`) Module-A inhabitance proofs for **`0`**, **`-1`**, **`1/3`** (together with `forall k, 3 * lo(k) <= 2^k <= 3 * hi(k)`), and **`sqrt(2)`** (together with `forall k, lo(k)^2 <= 2 * 4^k < hi(k)^2`), plus concrete `DBall<L>` (`L in {1, 2, 4, 8}`) witnesses.
2. **`ANTI-VAC-CONT-2` (`1 + 2^{-600} <= 1 -> Empty` across ALL `L in {1, 2, 4, 8}`):**
   Syntactic `Pi (_ : Spec_Continuum_LE(L, 1 + 2^{-600}, 1)), Empty` proved in Module A for every $L \in \{1, 2, 4, 8\}$, linking the `SilVM-0` `DBall<L>` sticky-bit evaluator directly to the specification.
3. **`ANTI-VAC-CONT-3` (`ChartCover` & `BanachRadiiCert` Anti-Vacuity + Positives):**
   - `ANTI-VAC-CONT-3a`: Syntactic `Pi (_ : Spec_ChartCover(gapped_cover)), Empty` on an explicit cover with gap $\delta _ {01} = -1/4 < 0$.
   - `ANTI-VAC-CONT-3b`: Syntactic `Pi (_ : Spec_BanachRadii(r_star_le_0)), Empty` on an explicit instance with $r^* = 0$ (even with $Y = 0$).
   - Positive Ring-2 proofs: 4-chart overlapping cover of $[0, 1]$ ($\delta _ {ij} > 0$), `BanachRadiiCert` for $f(x) = x^2 - 2$ near $x _ 0 = 181/128$ with $r^* = 1/1024 > 0$, and degree-4 `TaylorZonoModel` enclosure of $\exp(x)$ on $[-1/4, 1/4]$.

---

## 5. Semantic Mutants Killed (`SM-14`, `SM-15`, `SM-16`)

| Mutant ID | Planted Bug (Passes Ring-2 `C99 == Rust`!) | Independent Killer |
| :-: | :--- | :--- |
| **`SM-14`** | Omit `+1` ULP sticky bit when right-shift $d \ge 64 L$ on non-zero mantissa | `ANTI-VAC-CONT-2` + `flint.arb` (`>= 1024`-bit) `10,000`-case cliff oracle |
| **`SM-15`** | Omit `i30` sign extension on packed `e _ r` OR drop `trap = 1` propagation | `flint.arb` `10,000`-case negative-exponent & trap-propagation cliff suite |
| **`SM-16`** | Allow `ChartCover` gap ($\delta _ {ij} < 0$) OR `BanachRadiiCert` $r^* \le 0$ | `ANTI-VAC-CONT-3a/b` + clean-room `flint.arb` raw `WORD_SLICE_LIT` oracle |

---

## 6. Paper Inputs & Scope Disclaimer

- **Paper Inputs:**
  1. `SEMANTIC-ORACLE-V3.3`: `spec/SEMANTIC_ORACLE_GATE.md` (§§2, 3.2, 4).
  2. `ARB-2017`: F. Johansson, *Arb: Efficient Arbitrary-Precision Midpoint-Radius Interval Arithmetic*, IEEE Trans. Comput. 66(8), 2017.
  3. `RADII-POLY-2007`: S. Day, J.-P. Lessard, K. Mischaikow, *Validated Continuation for Equilibria of PDEs*, SIAM J. Numer. Anal. 45(4), 2007.
- **Scope Disclaimer:** `DBall<L>` and `ContinuumCert` provide certified finite-precision outward interval enclosures and finite-width verified analysis artifacts; finite/fixed-width enclosures do not by themselves establish any unproved global conjecture or statement about Riemann zeta zeros.
