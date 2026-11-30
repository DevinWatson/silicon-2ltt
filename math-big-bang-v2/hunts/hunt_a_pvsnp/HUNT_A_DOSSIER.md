# Live RX 7900 XTX Frontier Hunt A (`PvsNP` Rung 3) — Research Dossier

**Hunt ID:** `hunt_a_pvsnp`
**Date:** 2026-11-23
**Mechanism Card:** [MECHANISM_CARD.md](MECHANISM_CARD.md)
**Sealed Evidence Receipt:** [hunt_a_pvsnp.json](../../evidence/hunts/hunt_a_pvsnp.json)
**Clean-Room Verifier:** [verify_hunt_a.py](verify_hunt_a.py)

> [!IMPORTANT]
> **Explicit Scope Disclaimer:** Every theorem certified in Hunt A is strictly a **Rung 3 linear circuit lower bound** over the full binary basis $B _ 2$ or the De Morgan / non-parity basis $U _ 2 = B _ 2 \setminus \{ \oplus, \leftrightarrow \}$. Neither the affine-disperser property $\mathrm{IsAffDisp}$ nor the hereditary $2$-mixed property $\mathrm{IsH2Mixed}$ escapes the Razborov--Rudich natural-proofs barrier (`RR97`), and **nothing in this dossier claims or proves `P != NP` or any super-polynomial circuit lower bound.**

---

## Executive Summary: Wave 1 vs. Hunt A Frontier Advance

Hunt A constructively discharges **Objective A1** (closing the Wave 1 conditional $B _ 2$ `2.5n` bound unconditionally AND pushing past it all the way to **$3n - 4d$**) and **Objective A2** (pushing $U _ 2$ unconditionally past Wave 1's $3n - 3$ parity ceiling to **$\frac{16}{5}n - \frac{17}{5}d$**, i.e., `3.20n` = `3276 q10`) as **100% CLOSED zero-axiom all-$n$ Ring-2 opposite-CCX (`C99 == Rust`) Module-A `.slab` proofs**, backed by **$14,700,064$ live RX 7900 XTX GPU evaluations**, **$31$ `CaDiCaL 2.1.2` exact-size benchmark queries** (`27` exact minimal SAT circuit witnesses + `2` exact UNSAT lower bounds `>= 8` + `2` bounded-cap queries), and **$9$ explicitly logged adversarial refutations**.

| Track / Basis | Wave 1 Closed Baseline | Hunt A Closed Theorem | Slope Gain (`q10`) | Axiom Mask / Caps | Undischarged `hstep` | Dead Slices |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Full binary $B _ 2$ (A1 target) | `MOD3 >= 2n - 3` (`2048 q10`); `2.5n` conditional | `AffDisp >= 5/2 n - 4d` (`2560 q10`, closed cor.) | `+512 q10` (`2n -> 5/2 n`) | `0x0000` / `0` | `0` | `0` |
| Full binary $B _ 2$ (A2 push) | `MOD3 >= 2n - 3` (`2048 q10`) | **`AffDisp >= 3n - 4d`** (`3072 q10`, closed all-$n$) | **`+1024 q10`** (`2n -> 3n`) | `0x0000` / `0` | `0` | `0` |
| Non-parity $U _ 2$ (A2 push) | `PARITY >= 3n - 3` (`3072 q10`) | **`H2Mixed >= 16/5 n - 17/5 d`** (`3276 q10`, closed all-$n$) | **`+204 q10`** (`3n -> 16/5 n`) | `0x0000` / `0` | `0` | `0` |

---

## 1. 100% Closed Machine-Checked All-$n$ Theorems

Every theorem below is independently verified on opposite L3 CCXs (`siv3_check_gcc_o2.exe` pinned to CCX 0 `0xff` == `siv3.exe` pinned to CCX 1 `0xff00`) with fresh 128-bit CSPRNG nonces, `axiom_mask = 0x0000`, `caps = 0`, `0` dead `WORD_SLICE_LIT`s, `0` unreferenced Zone-A arena words, `0` `OP_PI(dom=OP_PI)` higher-order step premises, `0` dummy `Nat` refls, and live 1-bit tamper rejection on both checkers.

### 1.1 Slab 1: Full-Basis $B _ 2$ Affine-Disperser Lower Bound (`3n - 4d`, `3072 q10`)

- **Builder Source:** [b2_affdisp_3n.py](b2_affdisp_3n.py) (`816,438 B`, `0` `verify_v3` violations)
- **Certified Slab:** `E:\math-big-bang-v2\hunts\hunt_a\hunt_a_b2_affdisp_3n.slab` (`376,832 B`, `482` imports, `4` items, `merkle_root = a046331e74ca6b0e7a3dd0ced48ef74d6586dc622cad5776725c12a50e6fe811`)
- **Sidecar:** `E:\math-big-bang-v2\hunts\hunt_a\hunt_a_b2_affdisp_3n.json`
- **Opposite-CCX Build Receipt `R_N`:** `525667dded4dd0c24f3dcb0944af76f9a8d8f25143b4b00241bdeabbdb9e3712`

```math
\forall d, n, s \in \mathbb{N},\; \forall f : \{0,1\}^{\mathbb{N}} \to \{0,1\},\; \forall C \in \mathrm{Circuit}(n, s),\;
\mathrm{IsAffDisp}(d, n, f) \to \mathrm{Computes}(n, s, C, f) \to 3n \le s + 4d.
```

```math
\forall d, n, s \in \mathbb{N},\; \forall f : \{0,1\}^{\mathbb{N}} \to \{0,1\},\; \forall C \in \mathrm{Circuit}(n, s),\;
\mathrm{IsAffDisp}(d, n, f) \to \mathrm{Computes}(n, s, C, f) \to 5n \le 2s + 8d.
```

**Proof Architecture (Demenkov--Kulikov Linear-Form Labeling Potential):**
Rather than keeping raw input wires fixed, each input slot carries an $\mathbb{F} _ 2$-affine form label, tracked by an active-label count $m \le n$. The inductive invariant proves $4n \le s + m + 4d$ by well-founded double induction on $(n, s)$:
1. **Degenerate / dead gate-0 deletion (`ds = 1, dm = 0`):** Drops $s$ strictly without raising $m$.
2. **XOR / XNOR gate-0 absorption (`ds = 1, dm = -1`):** Absorbs a top XOR/XNOR gate directly into the linear-form label table; $s + m$ is preserved while $s$ strictly decreases.
3. **AND-type gate-0 with external reader (`ds >= 3, dm = 1`):** Substituting the affine form fixing gate-0 to a constant eliminates gate-0, its downstream reader, and the external reader of the substituted input (`ds + dm >= 4` per 1 affine variable eliminated).
4. **AND-type gate-0 with both inputs unread (`ds >= 2, dm = 2`):** Substituting the affine form kills gate-0, its downstream reader, and retires two linear labels (`ds + dm >= 4`).
5. **Final subtraction:** Combining $4n \le s + m + 4d$ with $m \le n$ cancels $n$ to yield $3n \le s + 4d$ (`3072 q10`), and immediately implies the closed $5n \le 2s + 8d$ (`2560 q10`) corollary.
6. **Constructive Anti-Vacuity & Tight Witness:** Explicitly proves $\exists f,\; \mathrm{IsAffDisp}(2, 3, f) \wedge (\forall x,\; f(x) = \mathrm{MAJ} _ 3(x))$ (`item[2]`) and certifies the LIVE Zone-A `PVSNPCKT` 4-gate $B _ 2$ witness `[(6,2,3),(6,2,4),(8,5,6),(6,2,7)]` (`out_wire = 8`, `tt = 0xE8`) computing $\mathrm{MAJ} _ 3$ (`item[3]`).

| Item Index | Item Name | Role | Slope (`q10`) | Nodes | `ClaimCID` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `0` | `b2_affdisp_all_n_lb_3n_minus_4d` | Closed all-$n$ $B _ 2$ LB (`PVSNPGEL` LIVE) | `3072` (`3/1`) | `173` | `820b435ca3299091634a1a55001f9c4be530cac2a2ee372981389201b7d4dc88` |
| `1` | `b2_affdisp_all_n_lb_2p5n_cor` | Closed all-$n$ $B _ 2$ `5/2 n` corollary | `2560` (`5/2`) | `46` | `ee462bec2539582bb78f8234f9560083facac4b6bfbcedf3e097ab15346342e4` |
| `2` | `antivac_affdisp_maj3_d2_n3` | Constructive anti-vacuity (`MAJ_3`, $d=2, n=3$) | n/a | `22` | `1f97a40d03f43dcd45263a83e87150e71757d6ffa6b782a424d2d508ea4b958f` |
| `3` | `b2_maj3_witness_ub` | LIVE-bound 4-gate $B _ 2$ `MAJ_3` witness (`PVSNPCKT`) | n/a | `151` | `1fa626e6d879aacfd0e0f75b4f1fcefc053c22055817b71d87f11a451d0dcbb3` |

---

### 1.2 Slab 2: Non-Parity $U _ 2$ Hereditary $2$-Mixed Lower Bound (`16/5 n - 17/5 d`, `3276 q10`)

- **Builder Sources:** [u2_3p2n.py](u2_3p2n.py) (`495,607 B`), [u2_3p2n_slab.py](u2_3p2n_slab.py) (`490,457 B`), [u2_3p2n_build.py](u2_3p2n_build.py) (`782,864 B`) — all `< 1 MB`, `0` `verify_v3` violations
- **Certified Slab:** `E:\math-big-bang-v2\hunts\hunt_a\hunt_a_u2_3p2n.slab` (`1,064,960 B`, `1,351` imports, `3` items, `merkle_root = 56fbd0bf8f61d83c42d97cd552fa1a97b6cd10c86f9a3c8d237bb3ac0a3eff62`)
- **Sidecar:** `E:\math-big-bang-v2\hunts\hunt_a\hunt_a_u2_3p2n.json`
- **Opposite-CCX Build Receipt `R_N`:** `f7ac608818c1154411d7002a326bb1022f10f433422f306f0d7b5315e9a81621`

```math
\forall d, n, s \in \mathbb{N},\; \forall f : \{0,1\}^{\mathbb{N}} \to \{0,1\},\; \forall C \in \mathrm{Circuit}(n, s),\;
2 \le d \to \mathrm{IsH2Mixed}(d, n, f) \to \mathrm{InBasis}(U _ 2, C) \to \mathrm{Computes}(n, s, C, f) \to 16n \le 5s + 17d.
```

**Proof Architecture (Amortized Fanout-2 Potential $\Phi = 5s + F _ {\ge 2}$):**
Let $F _ {\ge 2}(n, s, C)$ count the number of input wires $x _ i$ ($0 \le i < n$) whose fanout in $C$ is at least $2$. Clearly $F _ {\ge 2}(n, s, C) \le n$. By well-founded double induction on $(n, s)$ using only single-variable constant restrictions (preserving $\mathrm{IsH2Mixed}(d, n, f)$ automatically), we prove the amortized potential invariant $17n \le 5s + F _ {\ge 2}(n, s, C) + 17d$:
1. **Prepasses 1 & 2 (`ds = 1, dF >= 0 -> dPhi >= 5`):** Any dead gate or degenerate gate (constant input, repeated wire, or degenerate $U _ 2$ op) is deleted directly without increasing $F _ {\ge 2}$.
2. **Active Top-Gate $g _ 0(x _ p, x _ q)$ (`wcnt(x _ p) >= 2`, `wcnt(x _ q) >= 2`, `wcnt(g _ 0) >= 1`):** Forced by `2-mixed` non-degeneracy and live-wire prepasses.
3. **Branches 1 & 2 (`wcnt(x _ p) + wcnt(g _ 0) >= 4` or symmetric on $x _ q$):** Setting the killing bit of $x _ p$ eliminates at least $3$ gates plus at least $2$ fanout-2 inputs (`dPhi >= 15 + 2 = 17`), or at least $4$ gates with `dF >= 0` (`dPhi >= 20`).
4. **Branch 3 (`c _ 0 = k _ 1`, `c _ 0 = k _ 2`, or `k _ 1 = k _ 2`):** When `c _ 0 = k _ 1` (or `c _ 0 = k _ 2`), the composed 2-input function of $(x _ p, x _ q)$ at $c _ 0$ is checked exhaustively over all $U _ 2 \times U _ 2$ pairs; either $2$-mixed is contradicted or $g _ 0$ collapses into a single $U _ 2$ replacement (`ds = 1, dF >= 0`). When `k _ 1 = k _ 2`, `g _ 0` and `k _ 1` form the sole interface of $(x _ p, x _ q)$ to the circuit, contradicting `2-mixed` (`Branch 3b`).
5. **Branch 4 (`wcnt(k _ 1) >= 2` or `wcnt(k _ 2) >= 2`):** Fixing the killing bit of $x _ p$ (resp. $x _ q$) triggers a cascade through $g _ 0$ and $k _ 1$ (resp. $k _ 2$), giving `dPhi >= 17`.
6. **Branch 5 (`wcnt(x _ p) = wcnt(x _ q) = 2`, `wcnt(g _ 0) = 1`, `wcnt(k _ 1) <= 1`, `wcnt(k _ 2) <= 1`, distinct $c _ 0, k _ 1, k _ 2$):** Let $y$ be the other input wire of $c _ 0$:
   - **5b-ii (`y = k _ 1`):** Setting $x _ p$ kills $g _ 0, k _ 1, c _ 0$ (`ds = 3`), drops $x _ p$ and $x _ q$ from $F _ {\ge 2}$ (`dF >= 2 -> dPhi >= 17`).
   - **5a-i (`wcnt(c _ 0) <= 1`):** Setting $x _ p$ kills $g _ 0, c _ 0, k _ 1$ (`ds = 3`) and drops $x _ p, x _ q$ from $F _ {\ge 2}$ (`dF >= 2 -> dPhi >= 17`).
   - **5b-i (`y` is a gate wire or an input wire already in $F _ {\ge 2}$):** Rewiring $c _ 0$'s output to $y$ cannot create a new fanout-2 input (`dF >= 2 -> dPhi >= 17`).
   - **5a-ii (`wcnt(c _ 0) >= 2`, `y = x _ r` with `wcnt(x _ r) = 1`):** Setting the killing bit of $x _ r$ at $c _ 0$ fixes $c _ 0$ to a constant and kills $c _ 0$ plus both of its readers (`>= 3` gates) AND makes $g _ 0$ dead (`+1` gate -> `ds = 4`, `dF >= -2` worst-case, so `dPhi >= 5*4 - 2 = 18 >= 17`)!
7. **Final subtraction:** Combining $17n \le 5s + F _ {\ge 2} + 17d$ with $F _ {\ge 2} \le n$ cancels $n$ to yield $16n \le 5s + 17d$ (`3276 q10`, beating Wave 1's `3072 q10` by `+204 q10`).
8. **Constructive Anti-Vacuity & Tight Witness:** Explicitly proves $\exists f,\; \mathrm{IsH2Mixed}(4, 4, f) \wedge (\forall x,\; f(x) = f _ 4(x))$ (`item[1]`) across all $144$ distinct $(i, j, a _ 1, b _ 1, a _ 2, b _ 2)$ tuples for the concrete $4$-variable function $f _ 4 = \mathtt{0xEB60}$, and certifies the LIVE Zone-A `PVSNPCKT` 9-gate $U _ 2$ witness `[(13,2,3),(13,3,4),(11,4,2),(11,5,6),(8,5,9),(11,8,10),(2,11,7),(14,3,8),(4,13,12)]` (`out_wire = 14`, `tt = 0xEB60`) using `O(s * 2^n)` DAG-memoized evaluation (`item[2]`).

| Item Index | Item Name | Role | Slope (`q10`) | Nodes | `ClaimCID` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `0` | `u2_h2mixed_all_n_lb_3p2n` | Closed all-$n$ $U _ 2$ LB (`PVSNPGEL` LIVE) | `3276` (`16/5`) | `160` | `191601779e39fb9d6f7b3675a4cf7853b24cf14536733292020823717d088dac` |
| `1` | `antivac_h2mixed_f4_d4_n4` | Constructive anti-vacuity (`f_4 = 0xEB60`, $d=4, n=4$) | n/a | `23` | `d664e519ea7483d0a6803ad83a27afb69d41881f9c6a92a7fc39e1d72ae45c7d` |
| `2` | `u2_h2mixed_f4_witness_ub` | LIVE-bound 9-gate $U _ 2$ `f_4` witness (`PVSNPCKT`) | n/a | `214` | `059eee0afe6ecc480081be91d8d6b138ac417ece4637b22adaacad017b12a9fb` |

---

## 2. Live RX 7900 XTX Mining, Refuted Conjectures & Counterexample Circuits

### 2.1 Live GPU Mining Campaign Summary

- **Miner Source & Kernel:** [ge_miner.py](ge_miner.py), [bb3_hunt_a_miner.hip](bb3_hunt_a_miner.hip) -> `E:\math-big-bang-v2\hunts\hsaco\bb3_hunt_a_miner.hsaco` (`0` AMDGCN FP/scratch/ISA violations)
- **Raw Output:** `E:\math-big-bang-v2\hunts\hunt_a\ge_miner_results.json`
- **Hardware & Throughput:** AMD Radeon RX 7900 XTX (`gfx1100`, HIP `60551382`), **`14,700,064` total live GPU circuit/potential evaluations** in **`217,948,100 ns`** (`67,447,543 evals/s`), peak VRAM **`16,777,216 B`** (`16 MB <= 6 GB` slot cap).
- **Determinism & Replay:** **`100%` bit-exact GPU == CPU replay** across all 6 bit-sliced mining campaigns (`2,048` lanes replayed per campaign), all 4 potential-vector grids (`512` vectors replayed per grid), and the RR97 naturalness filter; **`100%` `B` vs. `B/4` chunk-invariance**.

| GPU Campaign ID | Target / Basis | Size `(n, s)` | GPU Evals | Wall (`ns`) | Throughput (`evals/s`) | Min H-Dist | CPU Replay |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `GPU-CAMP-1-B2-MOD3-n4-s6` | $B _ 2$ $\mathrm{MOD} _ {3,0}^4$ tightness test | `(4, 6)` | `2,097,152` | `33,072,700` | `63,410,365` | `2` | Bit-exact |
| `GPU-CAMP-2-B2-MOD3-n4-s7` | $B _ 2$ $\mathrm{MOD} _ {3,0}^4$ minimal size | `(4, 7)` | `2,097,152` | `33,848,200` | `61,957,563` | `1` | Bit-exact |
| `GPU-CAMP-3-B2-MOD3-n5-s10` | $B _ 2$ $\mathrm{MOD} _ {3,0}^5$ `5/2 n` frontier | `(5, 10)` | `2,097,152` | `35,897,400` | `58,420,721` | `5` | Bit-exact |
| `GPU-CAMP-4-B2-AFFDISP-n5-s12` | $B _ 2$ affine-disperser toward `3n` | `(5, 12)` | `2,097,152` | `35,978,800` | `58,288,547` | `5` | Bit-exact |
| `GPU-CAMP-5-U2-MOD3-n4-s8` | $U _ 2$ $\mathrm{MOD} _ {3,0}^4$ tightness test | `(4, 8)` | `2,097,152` | `36,131,600` | `58,042,046` | `3` | Bit-exact |
| `GPU-CAMP-6-U2-MOD3-n5-s12` | $U _ 2$ $\mathrm{MOD} _ {3,0}^5$ past `3n` | `(5, 12)` | `2,097,152` | `35,889,500` | `58,433,580` | `9` | Bit-exact |
| `POT-GRID x 4` (`65,536` vecs each) | Exact integer `(w_g, w_in, w_fan2, w_xor)` | bank `7..8` ckts | `1,966,080` | `7,129,900` | `275,751,413` | n/a | Bit-exact |
| `RR97 + Falsifier Suite` | `bb3_pvsnp_falsifier.hsaco` | `n = 3..6` | `151,072` | `2,985,900` | `50,595,130` | `0` (`5` neg hits) | Bit-exact |

### 2.2 Nine Adversarial Refutations Found by `CaDiCaL 2.1.2` + Exact Counterexample Circuits

Every candidate bound or naive gate-elimination rule below was **refuted by an exact `CaDiCaL 2.1.2` counterexample circuit** whose truth table and gate-elimination yield were independently verified in pure integer arithmetic (drawn from our `31`-query `CaDiCaL 2.1.2` bank: `27` exact minimal SAT witnesses, `2` UNSAT lower bounds `>= 8`, and `2` bounded-cap queries):

| Refutation ID | Refuted Conjecture / Naive GE Rule | Basis | `(n, claimed -> actual)` | Exact Counterexample Circuit (`out_wire`, `tt`, gates) |
| :--- | :--- | :--- | :--- | :--- |
| `REFUTE-01` | $L _ {B _ 2}(\mathrm{MOD} _ {3,0}^4) \ge 8$ (testing $3n - 4$ at $n=4$) | $B _ 2$ | `(4, 8 -> 7)` | `out=12, tt=0x6881`: `[(6,2,3),(8,4,5),(4,2,6),(6,6,7),(6,4,8),(6,5,10),(1,9,11)]` |
| `REFUTE-03` | $L _ {B _ 2}(\mathrm{MOD} _ {3,1}^3) \ge 5$ (testing $\frac{5}{2}n - \frac{5}{2}$ at $n=3$) | $B _ 2$ | `(3, 5 -> 4)` | `out=8, tt=0x16`: `[(6,2,4),(8,2,4),(4,3,6),(6,5,7)]` |
| `REFUTE-04` | $L _ {B _ 2}(Q _ 2^{\mathrm{cycle}, 4}) \ge 6$ (testing $2n - 2$ on cyclic quadratic) | $B _ 2$ | `(4, 6 -> 3)` | `out=8, tt=0x1248`: `[(6,2,4),(6,3,5),(8,6,7)]` (`(x0^x2)&(x1^x3)` factorizes!) |
| `REFUTE-05` | $L _ {B _ 2}(Q _ 2^{\mathrm{cycle}, 5}) \ge 9$ (testing $\frac{5}{2}n - \frac{7}{2}$) | $B _ 2$ | `(5, 9 -> 8)` | `out=14, tt=0xEDE2B848`: `[(2,2,3),(14,3,4),(2,2,6),(6,4,6),(2,5,10),(6,7,11),(6,8,12),(6,9,13)]` |
| `REFUTE-06` | $L _ {U _ 2}(\mathrm{MOD} _ {3,0}^3) \ge 6$ (testing $4n - 6$ at $n=3$) | $U _ 2$ | `(3, 6 -> 5)` | `out=9, tt=0x81`: `[(8,2,3),(4,2,4),(14,3,4),(2,5,7),(1,6,8)]` |
| `REFUTE-08` | $L _ {B _ 2}(\mathrm{MOD} _ {4,0}^4) \ge 7$ (testing $\frac{5}{2}n - 3$ for $\mathrm{MOD} _ 4$) | $B _ 2$ | `(4, 7 -> 5)` | `out=10, tt=0x8001`: `[(6,2,4),(6,2,5),(6,3,5),(14,7,8),(1,6,9)]` |
| `REFUTE-09` | Every optimal $B _ 2$ $\mathrm{MOD} _ {3,0}^4$ circuit has a 1-var const move killing $\ge 4$ gates | $B _ 2$ | `(4, 4 -> 3)` | Same 7-gate `MOD3_0^4` witness (`best_1var_elim = 3`, needs affine move `best_1var_aff_elim = 4`!) |
| `REFUTE-10` | Every optimal $B _ 2$ $\mathrm{MOD} _ {3,0}^3$ circuit has a 1-var const move killing $\ge 3$ gates | $B _ 2$ | `(3, 3 -> 2)` | `out=7, tt=0x81`: `[(6,2,3),(6,2,4),(1,5,6)]` (`best_1var_elim = 2`) |
| `REFUTE-11` | Every optimal $U _ 2$ $\mathrm{PARITY} _ 3$ circuit has a 1-var const move killing $\ge 4$ gates | $U _ 2$ | `(3, 4 -> 3)` | `out=10, tt=0x96`: `[(8,2,3),(14,2,3),(2,5,6),(2,4,7),(4,4,7),(14,8,9)]` (`best_1var_elim = 3`) |

**Key Structural Refutation Driving Our $U _ 2$ `16/5 n` Proof Design:**
On $U _ 2$, `REFUTE-11` and the 6-gate bottleneck gadget $g _ 0(x _ p, x _ q) \to c _ 0(g _ 0, y)$ with distinct single-fanout readers $k _ 1(x _ p, \cdot)$, $k _ 2(x _ q, \cdot)$ show that **raw gate count $s$ alone cannot beat $3n$** via 1-variable constant restrictions: setting $x _ p$ kills only $3$ gates ($g _ 0, c _ 0, k _ 1$) whenever $\mathrm{wcnt}(x _ p) = \mathrm{wcnt}(x _ q) = 2$ and $\mathrm{wcnt}(g _ 0) = \mathrm{wcnt}(k _ 1) = \mathrm{wcnt}(k _ 2) = 1$. Discovering that **both $x _ p$ and $x _ q$ simultaneously drop out of $F _ {\ge 2}$** when $g _ 0$ dies is what unlocked the amortized potential $\Phi = 5s + F _ {\ge 2}$ (`Delta Phi >= 17` across all 5 branches, giving `16/5 n = 3276 q10` after subtracting $F _ {\ge 2} \le n$).

---

## 3. Open Frontier Gaps & Exact Next Obstructions

1. **From $3n$ (`3072 q10`) Toward $3.01n$ and $3.1n+$ on $B _ 2$ (Find--Golovnev--Hirsch--Kulikov 2016; Li--Yang 2022):**
   - **Exact Obstruction:** Under Demenkov--Kulikov's linear-form potential $\Phi = s + m$, Branches 2 and 3 saturate $\Delta(s + m) = 4$ whenever an AND-type top gate feeds a single downstream gate and its inputs have fanout 2 (with XOR/XNOR chains feeding them). Beating $3n$ unconditionally requires **quadratic substitutions** ($x _ p = f _ {\le 2}(\text{other vars})$) coupled with a **normalized gate-type potential** that charges extra weight to fanout-2 quadratic gates and tracks quadratic-disperser invariants (instead of pure affine dispersers $\mathrm{IsAffDisp}$).
   - **Formalization Cost:** In Module-A pure silicon, substituting a quadratic expression into a $B _ 2$ circuit requires a generalized quadratic-label circuit semantics (analogous to our affine-label `AffCircuitElim` stack in [b2_affdisp_3n.py](b2_affdisp_3n.py), which took `482` imports).
2. **From $\frac{16}{5}n$ (`3276 q10`) Toward $4.5n$ and $5n$ on $U _ 2$ (Lachish--Raz 2001; Iwama--Morizumi 2002):**
   - **Exact Obstruction:** Under our 1-variable `2-mixed` potential $\Phi = 5s + F _ {\ge 2}$, Branch 5a-i/5b-i (`ds = 3, dF >= 2 -> dPhi = 17`) and Branch 5a-ii (`ds = 4, dF >= -2 -> dPhi = 18`) leave no slack past $17 - 1 = 16$ per $5$ gates. Breaking past `3.5n` toward `4.5n`--`5n` requires:
     * Upgrading the target predicate from $2$-mixed ($\mathrm{IsH2Mixed}$) to **$k$-mixed** ($k = 3$ or $k = n - o(n)$, e.g. strong strongly-$k$-mixed functions), where a gate-0 pair cannot be eliminated without killing $\ge 4$--$5$ gates across two levels, AND
     * Tracking a **fine-grained gate-fanout potential** (distinguishing internal fanout-1 gates vs. fanout-$\ge 2$ gates and variable fanout $\ge 3$) rather than a single binary $F _ {\ge 2}$ counter.
   - **GPU Mining Signal:** Our `U2_MIN_BANK_3P5N` and `U2_MIN_BANK_4N` potential-grid scans confirmed that $35,840/65,536$ (`7/2 n`) and $23,552/65,536$ (`4n`) integer weight vectors `(w_g, w_in, w_fan2, w_xor)` pass on the finite 7-circuit $U _ 2$ minimal bank — confirming finite-bank feasibility, while the all-$n$ inductive obstruction remains the Branch 5 worst-case gadget without $3$-mixed lookahead.

---

## 4. Razborov--Rudich 3-Barrier Audit (`BGS75`, `RR97`, `AW09`)

### 4.1 Live RX 7900 XTX `RR97` Naturalness Filter (`65,536` Random + `65,536` PRG Samples, $n = 6$)

| Property ID | Description | Random Hits (`/65536`) | Random Rate (`q10`) | PRG Hits (`/65536`) | Large? | `RR97` Natural? | Max Allowed Rung |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `P0_ANF_DEG_GE3` | 6-var ANF degree $\ge 3$ | `65,536` | `1024` | `65,536` | Yes | **Yes** | `3` |
| `P1_ANF_DEG_GE5` | 6-var ANF degree $\ge 5$ | `65,015` | `1015` | `65,049` | Yes | **Yes** | `3` |
| `P2_TOT_INF_GE128` | 6-var total influence $\ge 128/64$ | `65,536` | `1024` | `65,536` | Yes | **Yes** | `3` |
| `P3_NON_AFFINE` | 6-var non-affine (ANF deg $\ge 2$) | `65,536` | `1024` | `65,536` | Yes | **Yes** | `3` |
| `P4_NEAR_BALANCED` | 6-var Hamming weight in `[24, 40]` | `63,428` | `991` | `63,449` | Yes | **Yes** | `3` |
| `P5_EXACT_MOD3` | Exact $\mathrm{MOD} _ {3,r}^6$ truth table | `0` | `0` | `0` | No (sparse) | No | `4` (non-large only) |

### 4.2 3-Barrier Classification of Hunt A's Proved Properties

| Proved Property / Route | Basis | Relativizes (`BGS75`)? | Algebrizes (`AW09`)? | `RR97` Natural? | Allowed Max Rung | Super-Poly `P != NP` Eligible? |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `HUNT-A-B2-AFFDISP-3N` ($\mathrm{IsAffDisp}(d, n, f)$) | $B _ 2$ | No | No | **Yes** (constructive & large: $1 - o(1)$ of random $f$ for $d = \omega(\log n)$) | **Rung 3** | **No** |
| `HUNT-A-U2-H2MIXED-3P2N` ($\mathrm{IsH2Mixed}(d, n, f)$) | $U _ 2$ | No | No | **Yes** (constructive & large: $1 - o(1)$ of random $f$ for $d = \omega(\log n)$) | **Rung 3** | **No** |

### 4.3 Paper Inputs Registry (Context Only — Zero Prose Assumptions Inside Checked Proofs)

All literature references below serve purely as historical context and roadmap framing; **zero unproven paper statements enter either certified `.slab` proof (`axiom_mask = 0x0000`)**:

- `DK-2011`: E. Demenkov & A. S. Kulikov (2011), *An elementary proof of a `3n - o(n)` lower bound on the circuit complexity of affine dispersers*, MFCS 2011.
- `FGHK-2016`: M. G. Find, A. Golovnev, E. A. Hirsch & A. S. Kulikov (2016), *A better-than-`3n` lower bound for the circuit complexity of an explicit function*, FOCS 2016.
- `LY-2022`: J. Li & T. Yang (2022), *`3.1n - o(n)` circuit lower bounds for explicit functions*, STOC 2022.
- `SCHNORR-1974`: C.-P. Schnorr (1974), *Zwei lineare untere Schranken fur die Komplexitat Boolescher Funktionen*, Computing 13.
- `BLUM-1984`: N. Blum (1984), *A Boolean function requiring `3n` network size*, Theor. Comput. Sci. 28.
- `LR-2001`: O. Lachish & R. Raz (2001), *Explicit lower bound of `4.5n - o(n)` for Boolean circuits*, STOC 2001.
- `IM-2002`: K. Iwama & H. Morizumi (2002), *An explicit lower bound of `5n - o(n)` for Boolean circuits*, MFCS 2002.
- `BGS-1975`: T. Baker, J. Gill & R. Solovay (1975), *Relativizations of the `P =? NP` question*, SIAM J. Comput. 4.
- `RR-1997`: A. A. Razborov & S. Rudich (1997), *Natural proofs*, J. Comput. Syst. Sci. 55.
- `AW-2009`: S. Aaronson & A. Wigderson (2009), *Algebrization: A new barrier in complexity theory*, ACM TOCT 1.
