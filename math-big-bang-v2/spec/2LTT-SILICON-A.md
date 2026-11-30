# `2LTT-SILICON-A` — Module A Kernel Type Theory, NbE, `SilVM-0` & Budget Specification

**Status:** FROZEN (Phase 1A, Clean-Sheet Master Plan v3.3)
**Scope:** Complete rule-indexed (`R-*`) static typing, universe level normal form, Church-annotated DAG opcodes, type-directed closure NbE, `conv`, discrete bases, Large-Index Hybrid `IW`, Paulin–Mohring `IdF` vs. strict `EqS`/`K _ s`, direct-semantic `SilVM-0` ISA & primitive `IdF`/`EqS` laws, and exact canonical resource budgets for **Module A (`required_capabilities = 0`, `axiom_mask = 0x0000`)**.
**Companion Wire Spec:** [SLIR-v3.md](SLIR-v3.md)

> [!IMPORTANT]
> **Realistic TCB SLOC Budget (100-column formatted via `.clang-format` / `rustfmt.toml`):**
> - **Pure Math Core:** `<= 1,800` non-blank, non-comment, non-test SLOC.
> - **Standalone Binary Total (incl. BLAKE3-256, single-pass `FILE_FLAG_NO_BUFFERING` I/O, dynamic L3 CCX check, CLI):** `<= 3,000` SLOC.
> - **Zero floats.** **Zero external crates in `siv3-kernel`.** **Zero non-system `#include`s in `check/siv3_check.c`.**

---

## 1. Capability, Axiom & Context Invariants

- **`R-CAP-MODA`:** Module A accepts ONLY `slab_caps == 0`, `item.caps == 0`, `imp.caps == 0`, `item.axiom_mask == 0`, and `imp.axiom_mask == 0`. Any nonzero capability bit (including `CAP_CUBICAL_I = 0x0001`) or nonzero/unassigned `axiom_mask` bit MUST be rejected (`ERR HDR 204`, `ERR TLV 310`, `ERR IMPORT 402`).
  - Note: Strict equality `EqS`, `J _ s`, `K _ s`, and all 30 `SilVM-0`/`WordSlice`/`Word64` primitive laws in §8.5 belong strictly to `axiom_mask = 0x0000` (NEVER gated behind `AX_UIP`).
- **`R-EVALCTX-ICTX`:** Every checker's evaluation context `EvalCtx` carries an explicit field `ictx_len: u32`, initialized to `0` in Module A (and set to `|Psi|` in Phase-3B Module B). Every `SilVM-0` ground fast-path check MUST explicitly guard on `EvalCtx.ictx_len == 0` (white-box tested in Step 1C).

---

## 2. Staged Universes & Canonical Level Normal Form

Every universe carries a **1-bit stage tag** `s ∈ {F = 0, S = 1}` (`F` = fibrant/homotopical, `S` = strict/exo) and a **universe level expression** `u` in Canonical Level NF.

### 2.1 Canonical Level Normal Form (`R-LVL-NF`)

A universe level `L` over universe parameter arity `a <= 64` is represented uniquely by:
```text
LevelNF = (c_eff: u32, terms: [(param_i: u16, off_i: u32) for i = 0..k-1])
```
representing $\max(\{c _ {\mathrm{eff}}\} \cup \{p _ {\mathrm{param} _ i} + \mathrm{off} _ i \mid 0 \le i < k\})$ over $\mathbb{N}^a$, subject to ALL four canonicality invariants:
1. **Pre-op Range Lock (`LEVEL_MAX = 65534`):** `c_eff < 65535` and every `off_i < 65535`. Any wire level with `c_eff >= 65535` or `off_i >= 65535` (including `65535` and `0xFFFFFFFF`) is rejected BEFORE any arithmetic (`ERR DAG 510`).
2. **Arity Lock:** `k <= a <= 64` and every `param_i < a`.
3. **Strictly Ascending Unique Parameters:** For all `i >= 1`, `param_i > param_{i-1}`.
4. **Canonical `c_eff` Absorption:** If `k > 0`, let `max_off = max _ {0 <= i < k} off_i`. Then `c_eff` is absorbed to `0` **iff** `c_eff <= max_off`. Equivalently, in valid NF, if `k > 0` then `(c_eff == 0) || (c_eff > max_off)`. **A term `(param_i, off_i)` is NEVER dropped regardless of `c_eff`** (since `param_i` ranges unboundedly over $\mathbb{N}$).

### 2.2 Exact Level Operations (`R-LVL-SUCC`, `R-LVL-MAX`, `R-LVL-SUBST`, `R-LVL-EQ`)

- **`R-LVL-SUCC` (`level_succ(L)`):**
  - If `k == 0`: if `c_eff >= 65534` reject (`ERR INFER 601`); return `(c_eff + 1, [])`.
  - If `k > 0`: for each `(p, o)` check `o < 65534` (else `ERR INFER 601`) and form `(p, o + 1)`. If `c_eff > 0`, check `c_eff < 65534` (else `ERR INFER 601`) and set `c' = c_eff + 1`; if `c_eff == 0`, set `c' = 0` (since `0 + 1 = 1 <= max(o + 1)` remains absorbed).
  - Consequence: `Sort(F, 65533) : Sort(F, 65534)` succeeds; `Sort(F, 65534)` triggers `level_succ(65534)` -> **REJECT (`ERR INFER 601`)**.
- **`R-LVL-MAX` (`level_max(L1, L2)`):**
  - Merge sorted `L1.terms` and `L2.terms` by `param`; for duplicate `param`, coalesce to `(param, max(o1, o2))`.
  - Compute `c = max(L1.c_eff, L2.c_eff)`. If merged `terms` is non-empty and `c <= max _ i o_i`, set `c_eff = 0`, else `c_eff = c`.
- **`R-LVL-SUBST` (`level_subst(L, env_levels)`):**
  - Initialize `acc = (L.c_eff, [])`.
  - For each `(p_i, o_i)` in `L.terms`: let `sub = env_levels[p_i]`. Compute `shifted = level_add_const(sub, o_i)` using pre-op subtraction guards (`val <= 65534 - o_i`, rejecting with `ERR INFER 601` if violated — ZERO `u32` wraparound!):
    - If `sub.terms` is empty: `shifted = (sub.c_eff + o_i, [])`.
    - If `sub.terms` is non-empty: add `o_i` to every `(q, r)` (`r <= 65534 - o_i`); if `sub.c_eff > 0` add `o_i` (`sub.c_eff <= 65534 - o_i`), else keep `0`.
  - Set `acc = level_max(acc, shifted)`. Return `acc`.
- **`R-LVL-EQ` (`level_eq(L1, L2)`):**
  - Exact structural equality: `L1.c_eff == L2.c_eff && L1.terms == L2.terms`.

---

## 3. Complete Church-Annotated DAG Node Opcode Table (`0x01`–`0x70`)

Every DAG node begins with `op: u8`, followed by inline payload (if any) and `TermRef` children (2-bit LSB tagged `uleb32`). **ONLY `OP_PI`, `OP_LAM`, and `OP_SIGMA` bind a De Bruijn variable** (always binding 1 variable in their 2nd child). Every other node binds 0 variables.

| Hex | Dec | Opcode Name | Wire Payload (before children) | Children (`TermRef`, exact order) | Binds? |
|---|---:|---|---|---|---|
| `0x01` | `1` | `OP_VAR` | `db_idx: uleb32` (`< 65536`) | *(none; also `11`-inline `256+db_idx`)* | No |
| `0x02` | `2` | `OP_CONST` | `imp_idx: uleb32`, `a: uleb32`, `L[0..a-1]` | *(none; `a=0` also `01`-inline `imp_idx`)* | No |
| `0x03` | `3` | `OP_SORT` | `stage: u8` (`0=F, 1=S`), `u: Level` | *(none)* | No |
| `0x04` | `4` | `OP_PI` | *(none)* | `(dom, cod)` | 1 in `cod` |
| `0x05` | `5` | `OP_LAM` | *(none)* | `(dom, body)` | 1 in `body` |
| `0x06` | `6` | `OP_APP` | *(none)* | `(fn, arg)` | No |
| `0x07` | `7` | `OP_SIGMA` | *(none)* | `(fst_ty, snd_ty)` | 1 in `snd_ty` |
| `0x08` | `8` | `OP_PAIR` | *(none)* | `(sigma_ty, fst_val, snd_val)` | No |
| `0x09` | `9` | `OP_FST` | *(none)* | `(p)` | No |
| `0x0A` | `10` | `OP_SND` | *(none)* | `(p)` | No |
| `0x0B` | `11` | `OP_LIFT` | `u: Level`, `v: Level` | `(A)` | No |
| `0x0C` | `12` | `OP_LIFT_INTRO` | `u: Level`, `v: Level` | `(A, x)` | No |
| `0x0D` | `13` | `OP_LIFT_LOWER` | *(none)* | `(e)` | No |
| `0x11` | `17` | `OP_EMPTY` | *(none; `11`-inline `1`)* | *(none)* | No |
| `0x12` | `18` | `OP_EMPTY_REC` | *(none)* | `(P, e)` | No |
| `0x13` | `19` | `OP_UNIT` | *(none; `11`-inline `2`)* | *(none)* | No |
| `0x14` | `20` | `OP_TT` | *(none; `11`-inline `3`)* | *(none)* | No |
| `0x15` | `21` | `OP_BOOL` | *(none; `11`-inline `4`)* | *(none)* | No |
| `0x16` | `22` | `OP_FALSE` | *(none; `11`-inline `5`)* | *(none)* | No |
| `0x17` | `23` | `OP_TRUE` | *(none; `11`-inline `6`)* | *(none)* | No |
| `0x18` | `24` | `OP_BOOL_REC` | *(none)* | `(P, bf, bt, b)` | No |
| `0x19` | `25` | `OP_NAT` | *(none; `11`-inline `7`)* | *(none)* | No |
| `0x1A` | `26` | `OP_ZERO` | *(none; `11`-inline `8`)* | *(none)* | No |
| `0x1B` | `27` | `OP_SUCC` | *(none)* | `(n)` | No |
| `0x1C` | `28` | `OP_NAT_REC` | *(none)* | `(P, z, s_step, n)` | No |
| `0x20` | `32` | `OP_IW` | `stage: u8` (`0=F, 1=S`) | `(I, A, k_fin, r_fin, has_inf, B, r_inf, idx)` | No |
| `0x21` | `33` | `OP_SUP` | *(none)* | `(iw_ty, a, c_fin, c_inf)` | No |
| `0x22` | `34` | `OP_IW_REC` | *(none)* | `(P, step, w)` | No |
| `0x28` | `40` | `OP_IDF` | *(none)* | `(A, a, b)` | No |
| `0x29` | `41` | `OP_REFL_F` | *(none)* | `(A, a)` | No |
| `0x2A` | `42` | `OP_J_F` | *(none)* | `(A, a, P, d, y, p)` | No |
| `0x2B` | `43` | `OP_EQS` | *(none)* | `(A, a, b)` | No |
| `0x2C` | `44` | `OP_REFL_S` | *(none)* | `(A, a)` | No |
| `0x2D` | `45` | `OP_J_S` | *(none)* | `(A, a, P, d, y, p)` | No |
| `0x2E` | `46` | `OP_K_S` | *(none)* | `(A, a, P, d, e)` | No |
| `0x30` | `48` | `OP_WORD64` | *(none; `11`-inline `9`)* | *(none)* | No |
| `0x31` | `49` | `OP_W64_LIT` | `val: u64` (8 B LE) | *(none)* | No |
| `0x32` | `50` | `OP_WORD_SLICE` | *(none; `11`-inline `10`)* | *(none)* | No |
| `0x33` | `51` | `OP_WORD_SLICE_LIT` | `word_off: uleb32`, `word_len: uleb32` | *(none)* | No |
| `0x34` | `52` | `OP_VM_STATE` | *(none; `11`-inline `11`)* | *(none)* | No |
| `0x35` | `53` | `OP_MK_VM_STATE` | *(none)* | `(pc, status, r0..r15, mem)` (`19` children) | No |
| `0x36` | `54` | `OP_VM_PC` | *(none)* | `(s)` | No |
| `0x37` | `55` | `OP_VM_STATUS` | *(none)* | `(s)` | No |
| `0x38` | `56` | `OP_VM_REG` | `reg_idx: u8` (`0..15`) | `(s)` | No |
| `0x39` | `57` | `OP_VM_MEM` | *(none)* | `(s)` | No |
| `0x3A` | `58` | `OP_W64_ADD_LO` | *(none)* | `(a, b, cin)` | No |
| `0x3B` | `59` | `OP_W64_ADD_COUT` | *(none)* | `(a, b, cin)` | No |
| `0x3C` | `60` | `OP_W64_SUB_LO` | *(none)* | `(a, b, bin)` | No |
| `0x3D` | `61` | `OP_W64_SUB_BOUT` | *(none)* | `(a, b, bin)` | No |
| `0x3E` | `62` | `OP_W64_MUL_LO` | *(none)* | `(a, b)` | No |
| `0x3F` | `63` | `OP_W64_MUL_HI` | *(none)* | `(a, b)` | No |
| `0x40` | `64` | `OP_W64_CLMUL_LO` | *(none)* | `(a, b)` | No |
| `0x41` | `65` | `OP_W64_CLMUL_HI` | *(none)* | `(a, b)` | No |
| `0x42` | `66` | `OP_W64_CLZ` | *(none)* | `(a)` | No |
| `0x43` | `67` | `OP_W64_SHL` | *(none)* | `(a, s)` | No |
| `0x44` | `68` | `OP_W64_SHR` | *(none)* | `(a, s)` | No |
| `0x45` | `69` | `OP_W64_AND` | *(none)* | `(a, b)` | No |
| `0x46` | `70` | `OP_W64_OR` | *(none)* | `(a, b)` | No |
| `0x47` | `71` | `OP_W64_XOR` | *(none)* | `(a, b)` | No |
| `0x48` | `72` | `OP_W64_CMOV` | *(none)* | `(cond, if_nz, if_z)` | No |
| `0x49` | `73` | `OP_W64_EQ` | *(none)* | `(a, b)` | No |
| `0x4A` | `74` | `OP_W64_LT` | *(none)* | `(a, b)` | No |
| `0x4B` | `75` | `OP_W64_BIT` | *(none)* | `(a, k)` | No |
| `0x4C` | `76` | `OP_W64_BIN_REC` | *(none)* | `(P, base, step, g)` | No |
| `0x4D` | `77` | `OP_SLICE_LEN` | *(none)* | `(s)` | No |
| `0x4E` | `78` | `OP_SLICE_GET` | *(none)* | `(s, i)` | No |
| `0x4F` | `79` | `OP_SLICE_SET` | *(none)* | `(s, i, v)` | No |
| `0x50` | `80` | `OP_SLICE_ZERO` | *(none)* | `(n)` | No |
| `0x51` | `81` | `OP_SILVM_STEP` | *(none)* | `(prog, inp, st)` | No |
| `0x52` | `82` | `OP_SILVM_EXEC` | *(none)* | `(prog, inp, st, gas)` | No |
| `0x53` | `83` | `OP_AX_W64_BIN_REC_STEP_F` | *(none)* | `(P, base, step, g, nz)` | No |
| `0x54` | `84` | `OP_AX_W64_BIN_REC_STEP_S` | *(none)* | `(P, base, step, g, nz)` | No |
| `0x55` | `85` | `OP_AX_SILVM_EXEC_STEP` | *(none)* | `(prog, inp, st, g, nz)` | No |
| `0x56` | `86` | `OP_AX_VM_STATE_ETA` | *(none)* | `(s)` | No |
| `0x57` | `87` | `OP_AX_W64_EXT` | *(none)* | `(a, b, h)` | No |
| `0x58` | `88` | `OP_AX_SLICE_LEN_SET` | *(none)* | `(s, i, v)` | No |
| `0x59` | `89` | `OP_AX_SLICE_GET_SET_EQ` | *(none)* | `(s, i, v, h_lt)` | No |
| `0x5A` | `90` | `OP_AX_SLICE_GET_SET_NE` | *(none)* | `(s, i, j, v, h_ne)` | No |
| `0x5B` | `91` | `OP_AX_SLICE_GET_OOB` | *(none)* | `(s, i, h_oob)` | No |
| `0x5C` | `92` | `OP_AX_SLICE_SET_OOB` | *(none)* | `(s, i, v, h_oob)` | No |
| `0x5D` | `93` | `OP_AX_SLICE_LEN_ZERO` | *(none)* | `(n)` | No |
| `0x5E` | `94` | `OP_AX_SLICE_GET_ZERO` | *(none)* | `(n, i)` | No |
| `0x5F` | `95` | `OP_AX_W64_AND_BIT` | *(none)* | `(a, b, k)` | No |
| `0x60` | `96` | `OP_AX_W64_OR_BIT` | *(none)* | `(a, b, k)` | No |
| `0x61` | `97` | `OP_AX_W64_XOR_BIT` | *(none)* | `(a, b, k)` | No |
| `0x62` | `98` | `OP_AX_W64_SHL_BIT` | *(none)* | `(a, s, k)` | No |
| `0x63` | `99` | `OP_AX_W64_SHR_BIT` | *(none)* | `(a, s, k)` | No |
| `0x64` | `100` | `OP_AX_W64_CMOV_SPEC` | *(none)* | `(cond, if_nz, if_z)` | No |
| `0x65` | `101` | `OP_AX_W64_EQ_REFL` | *(none)* | `(a)` | No |
| `0x66` | `102` | `OP_AX_W64_EQ_SOUND` | *(none)* | `(a, b, h_eq)` | No |
| `0x67` | `103` | `OP_AX_W64_LT_SPEC` | *(none)* | `(a, b)` | No |
| `0x68` | `104` | `OP_AX_W64_CLZ_SPEC` | *(none)* | `(a)` | No |
| `0x69` | `105` | `OP_AX_W64_ADD_LO_SPEC` | *(none)* | `(a, b, cin)` | No |
| `0x6A` | `106` | `OP_AX_W64_ADD_COUT_SPEC` | *(none)* | `(a, b, cin)` | No |
| `0x6B` | `107` | `OP_AX_W64_SUB_LO_SPEC` | *(none)* | `(a, b, bin)` | No |
| `0x6C` | `108` | `OP_AX_W64_SUB_BOUT_SPEC` | *(none)* | `(a, b, bin)` | No |
| `0x6D` | `109` | `OP_AX_W64_MUL_LO_SPEC` | *(none)* | `(a, b)` | No |
| `0x6E` | `110` | `OP_AX_W64_MUL_HI_SPEC` | *(none)* | `(a, b)` | No |
| `0x6F` | `111` | `OP_AX_W64_CLMUL_LO_SPEC` | *(none)* | `(a, b)` | No |
| `0x70` | `112` | `OP_AX_W64_CLMUL_HI_SPEC` | *(none)* | `(a, b)` | No |

Any opcode byte not listed above (including `0x00`, `0x0E..0x10`, `0x1D..0x1F`, `0x23..0x27`, `0x2F`, `0x71..0xFF`) MUST be rejected (`ERR DAG 505`). Opcodes `0x80..0xFF` are reserved for Phase-3B Module B (`CAP_CUBICAL_I`).

---

## 4. Core Typing Rules (`R-*`) & Head-Only Coercion `≼`

Let `Γ` be a local typing context of length `ctx_len` storing semantic `Val` types at De Bruijn levels `0 .. ctx_len - 1` (wire De Bruijn index `k < ctx_len` maps to level `ctx_len - 1 - k`).

### 4.1 Top-Level Head-Only Coercion `check_le(T1, T2)` (`R-LE`)

`T1 ≼ T2` is checked ONLY at top-level type-checking boundaries (never inside `conv` and never structurally under `Pi`/`Sigma`/`Lift`/`IW`/`IdF`/`EqS`!):
1. Compute `w1 = whnf(T1)` and `w2 = whnf(T2)`.
2. If `w1 == VSort(F, u)` and `w2 == VSort(S, v)`:
   - Succeed iff `level_eq(u, v)` (else `ERR CONV 701`).
3. If `w1 == VSort(S, u)` and `w2 == VSort(F, v)`:
   - **REJECT (`ERR INFER 607`)** (`Sort(S, u)` NEVER coerces to `Sort(F, u)`!).
4. Otherwise, check `conv(VSort(S, 0), w1, w2)`: succeed iff `true` (else `ERR CONV 701`).

**Subject Reduction Property:** Because `Sort(F, u) ≼ Sort(S, u)` is head-only, if `Γ ⊢ t : T` and `t --> t'`, then `Γ ⊢ t' : T'` with `T' ≼ T` (e.g., `(λ X : Sort(S, 0). Lift.{0, 1} X) Nat` infers `Sort(S, 1)` and β-reduces to `Lift.{0, 1} Nat : Sort(F, 1) ≼ Sort(S, 1)`).

### 4.2 Closed-Node DAG Memoization (`R-CLOSED-MEMO`)

For each DAG frame, `max_free_var[i]` is computed bottom-up during Stage 5 (`DAG`):
- `OP_VAR(k)` / inline `Var(k)`: `k + 1`.
- `OP_PI(dom, cod)`, `OP_LAM(dom, body)`, `OP_SIGMA(fst, snd)`: `max(mfv(c0), max(0, mfv(c1) - 1))`.
- All other nodes: `max` over all children (`0` if leaf).

A local DAG node `i` is closed iff `max_free_var[i] == 0`. During `infer(ctx, node_i)`, after charging `+1` to `nbe_steps`, if `max_free_var[node_i] == 0` and `closed_ty[node_i]` is already cached, return `closed_ty[node_i]` immediately without re-traversing its subgraph; otherwise infer under `ctx` (using empty `ctx` when `max_free_var[node_i] == 0`) and store `closed_ty[node_i]`. Open nodes (`max_free_var[node_i] > 0`) are never cached across binder contexts.

### 4.3 Core Typing Rules (`R-VAR` .. `R-ITEM-DEF`)

`infer` receives `(ty_env, val_env, env_levels, frame, node_idx)` (top-level item/import invocation starts with `ty_env = []`, `val_env = []`, `env_levels = [Param(0), ..., Param(univ_arity - 1)]`). Whenever entering a binder (`OP_PI`, `OP_LAM`, `OP_SIGMA`) with domain value `d_val`, push `d_val` onto `ty_env` (`+1` `arena_slots`) and push fresh neutral `x = VNeutral(d_val, NVar(ctx_len))` onto `val_env` (`+1` `arena_slots`), where `ctx_len = len(ty_env)` prior to push.

- **`R-VAR`:** `infer(ty_env, val_env, env_levels, Var(k))`: require `k < ctx_len` (`ERR INFER 610`), return `ty_env[ctx_len - 1 - k]`. (`eval(val_env, env_levels, Var(k))` returns `val_env[ctx_len - 1 - k]`.)
- **`R-CONST`:** `infer(Γ, Const(imp_idx, [L _ 0 .. L _ {a-1}]))`: substitute `inst_levels = [level_subst(L _ j, env_levels)]` (validating `R-LVL-SUBST` overflow `ERR INFER 601`) and return `eval(empty_env, inst_levels, imp[imp_idx].frame, imp[imp_idx].type_root)`. (`DEF`s are strictly non-recursive by `imp_ref < cur_import_idx`.)
- **`R-SORT`:** `infer(Γ, Sort(s, u))`: compute `u' = level_succ(level_subst(u, env_levels))` (`ERR INFER 601`); return `VSort(s, u')`.
- **`R-PI`:** `infer(Γ, Pi(dom, cod))`:
  - `whnf(infer(Γ, dom)) == VSort(s1, u1)` (`ERR INFER 602`).
  - `d_val = eval(val_env, env_levels, dom)`.
  - `whnf(infer(ty_env ▷ d_val, val_env ▷ x, env_levels, cod)) == VSort(s2, u2)` (`ERR INFER 602`).
  - Return `VSort(s1 | s2, level_max(u1, u2))`.
- **`R-LAM`:** `infer(ty_env, val_env, env_levels, frame, Lam(dom, body))`:
  - `whnf(infer(ty_env, val_env, env_levels, frame, dom)) == VSort(s1, u1)` (`ERR INFER 602`).
  - `d_val = eval(val_env, env_levels, frame, dom)`.
  - Typecheck `body` once under the fresh neutral binder `x = VNeutral(d_val, NVar(ctx_len))`: `_b_ty = infer(ty_env ▷ d_val, val_env ▷ x, env_levels, frame, body)` (verifying `body` is well-typed and propagating any error).
  - Return `VPi(d_val, ClosLamCod(frame, body, ty_env, val_env, env_levels, d_val))` (`+1` `arena_slots` for `VPi`; closure metadata lives inline inside `VPi`).
  - **Exact `apply_clo(ClosLamCod, arg_val)` Rule:** Charges `+1` `nbe_steps` and `+1` `stack_depth` (standard `apply_clo` entry), extends `ty_env` with `d_val` (`+1` `arena_slots`) and `val_env` with `arg_val` (`+1` `arena_slots`), and returns **`infer(ty_env ▷ d_val, val_env ▷ arg_val, env_levels, frame, body)`**. *(No `subst_val` or quote-back is used; clean-room C99, Rust, and `ref_oracle.py` share this exact single algorithm and exact budget profile.)*
- **`R-APP`:** `infer(Γ, App(fn, arg))`:
  - `whnf(infer(Γ, fn)) == VPi(A, B_clo)` (`ERR INFER 603`).
  - `check_le(infer(Γ, arg), A)` (`ERR INFER 607` / `ERR CONV 701`).
  - Return `apply_clo(B_clo, eval(Γ, arg))`.
- **`R-SIGMA`:** `infer(Γ, Sigma(fst_ty, snd_ty))`:
  - `whnf(infer(Γ, fst_ty)) == VSort(s1, u1)` (`ERR INFER 602`).
  - `a_val = eval(Γ, fst_ty)`.
  - `whnf(infer(Γ ▷ a_val, snd_ty)) == VSort(s2, u2)` (`ERR INFER 602`).
  - Return `VSort(s1 | s2, level_max(u1, u2))`.
- **`R-PAIR`:** `infer(Γ, Pair(sigma_ty, fst_val, snd_val))`:
  - `whnf(infer(Γ, sigma_ty)) == VSort(s, u)` (`ERR INFER 602`).
  - `sv = whnf(eval(Γ, sigma_ty))`; require `sv == VSigma(A, B_clo)` (`ERR INFER 604`).
  - `check_le(infer(Γ, fst_val), A)`.
  - `check_le(infer(Γ, snd_val), apply_clo(B_clo, eval(Γ, fst_val)))`.
  - Return `sv`.
- **`R-FST`:** `infer(Γ, Fst(p))`:
  - `whnf(infer(Γ, p)) == VSigma(A, B_clo)` (`ERR INFER 604`); return `A`.
- **`R-SND`:** `infer(Γ, Snd(p))`:
  - `whnf(infer(Γ, p)) == VSigma(A, B_clo)` (`ERR INFER 604`); return `apply_clo(B_clo, do_fst(eval(Γ, p)))`.
- **`R-LIFT`:** `infer(Γ, Lift.{u, v}(A))`:
  - `whnf(infer(Γ, A)) == VSort(s, u')` (`ERR INFER 602`).
  - Require `level_eq(u', level_subst(u, env_levels))` (STRICT `u' ≡ u`, else `ERR INFER 608`).
  - Return `VSort(s, level_max(u', level_subst(v, env_levels)))` (strictly preserves stage `s`!).
- **`R-LIFT-INTRO`:** `infer(Γ, lift.{u, v}(A, x))`:
  - `whnf(infer(Γ, A)) == VSort(s, u')` (`ERR INFER 602`).
  - Require `level_eq(u', level_subst(u, env_levels))` (`ERR INFER 608`).
  - `a_val = eval(Γ, A)`; `check_le(infer(Γ, x), a_val)`.
  - Return `VLift(u', level_subst(v, env_levels), a_val)`.
- **`R-LIFT-LOWER`:** `infer(Γ, lower(e))`:
  - `whnf(infer(Γ, e)) == VLift(u, v, A)` (`ERR INFER 605`); return `A`.
  - $\beta$-rule (`R-LIFT-BETA`): `lower(lift.{u, v}(A, x)) --> x`.
- **`R-ITEM-THM` / `R-ITEM-DEF`:** For each item `k`:
  - `whnf(infer(∅, type_root)) == VSort(s, u)` (`ERR INFER 602`).
  - `ty_val = eval(∅, type_root)`.
  - `check_le(infer(∅, body_root), ty_val)`.

---

## 5. Discrete Fibrant Bases (`Sort(F, 0)`)

All base types live in `Sort(F, 0)`. All base eliminators (`Empty.rec`, `Bool.rec`, `Nat.rec`) eliminate into BOTH `Sort(F, w)` and `Sort(S, w)`. `Unit.rec` is intentionally omitted (`Unit`-$\eta$ in `conv` subsumes it). `Nat` is strictly unary (`zero`/`succ`, no `NAT_LIT`).

- **`R-EMPTY`:** `Empty : Sort(F, 0)`.
- **`R-EMPTY-REC`:** `Empty.rec(P, e)`:
  - `whnf(infer(P)) == VPi(dom, cod_clo)` (`ERR INFER 603`), `conv(VSort(S, 0), dom, VEmpty)` (`ERR CONV 701`).
  - `whnf(apply_clo(cod_clo, VNeutral(VEmpty, NVar(ctx_len)))) == VSort(s, w)` (`ERR INFER 609`).
  - `check_le(infer(e), VEmpty)`.
  - Return `apply_val(eval(P), eval(e))`. (No $\beta$-rule; always neutral.)
- **`R-UNIT` / `R-TT`:** `Unit : Sort(F, 0)`; `tt : Unit`.
- **`R-BOOL` / `R-BOOL-LIT`:** `Bool : Sort(F, 0)`; `false : Bool`; `true : Bool`.
- **`R-BOOL-REC`:** `Bool.rec(P, bf, bt, b)` (exact argument order `(P, false_case, true_case, scrutinee)`):
  - `P : Bool -> Sort(s, w)` (`s ∈ {F, S}`, `ERR INFER 603`/`609`, `ERR CONV 701`).
  - `p_val = eval(P)`.
  - `check_le(infer(bf), apply_val(p_val, VFalse))`.
  - `check_le(infer(bt), apply_val(p_val, VTrue))`.
  - `check_le(infer(b), VBool)`.
  - Return `apply_val(p_val, eval(b))`.
  - $\beta$-rules (`R-BOOL-BETA`): `Bool.rec(P, bf, bt, false) --> bf`; `Bool.rec(P, bf, bt, true) --> bt`.
- **`R-NAT` / `R-ZERO` / `R-SUCC`:** `Nat : Sort(F, 0)`; `zero : Nat`; if `n ≼ Nat` then `succ(n) : Nat`.
- **`R-NAT-REC`:** `Nat.rec(P, z, s_step, n)`:
  - `P : Nat -> Sort(s, w)` (`s ∈ {F, S}`).
  - `p_val = eval(P)`.
  - `check_le(infer(z), apply_val(p_val, VZero))`.
  - `check_le(infer(s_step), Π (k : Nat), P k -> P (succ k))`.
  - `check_le(infer(n), VNat)`.
  - Return `apply_val(p_val, eval(n))`.
  - $\beta$-rules (`R-NAT-BETA`): `Nat.rec(P, z, s_step, zero) --> z`; `Nat.rec(P, z, s_step, succ k) --> apply_val(apply_val(s_step, k), Nat.rec(P, z, s_step, k))`.

---

## 6. Large-Index Hybrid `IW`

### 6.1 Formation (`R-IW-FORM`)

`OP_IW(s; I, A, k_fin, r_fin, has_inf, B, r_inf, idx)` (`s ∈ {F=0, S=1}`):
1. `whnf(infer(I)) == VSort(s_I, u_I)` (`ERR INFER 602`). If `s == F`, REQUIRE `s_I == F` (`ERR INFER 607`). Let `I_v = eval(I)`.
2. `A : I -> Sort(s_A, u_A)` (check `whnf(infer(A)) == VPi(dom, clo)` with `dom ≡ I_v` and `whnf(clo(v_i)) == VSort(s_A, u_A)`). If `s == F`, REQUIRE `s_A == F` (`ERR INFER 607`).
3. `check_le(infer(k_fin), Π (i : I), A i -> Nat)`.
4. `check_le(infer(r_fin), Π (i : I), A i -> Nat -> I)`.
5. `check_le(infer(has_inf), Π (i : I), A i -> Bool)`.
6. `B : Π (i : I), A i -> Sort(s_B, u_B)`. If `s == F`, REQUIRE `s_B == F` (`ERR INFER 607`).
7. `check_le(infer(r_inf), Π (i : I), Π (a : A i), B i a -> I)`.
8. `check_le(infer(idx), I_v)`.
9. **Large-Index Result:** `Sort(s, level_max(u_A, u_B))` — explicitly **omits `u_I`** (allowing `I` to live in an arbitrarily large universe!).

### 6.2 Canonical Universe-Polymorphic, Stage-Safe `UnitAt`, `ChildrenFin`, `ChildrenInf`, `IHFin`, `IHInf` Encodings

Because `2LTT-SILICON-A` has explicit `Lift` (no universe cumulativity) and head-only `Sort(F, u) ≼ Sort(S, u)` (no `Pi` covariance), every base-case unit type and inhabitant in Hybrid `IW` uses the uniform, substitution-invariant canonical macros `UnitAt(s, u)` and `ttAt(s, u)` (zero new opcodes; valid for ALL levels `u` including `u = 0`, `u > 0`, and polymorphic level parameters):

```text
UnitAt(F, u) := Lift.{0, u} Unit                     : Sort(F, u)
ttAt(F, u)   := lift.{0, u} Unit tt                  : UnitAt(F, u)

UnitAt(S, u) := Lift.{0, u} (EqS Unit tt tt)         : Sort(S, u)
ttAt(S, u)   := lift.{0, u} (EqS Unit tt tt) (reflS Unit tt) : UnitAt(S, u)
```

*(Note: `UnitAt(F, u)` inherits full definitional $\eta$ via `Lift`-$\eta$ + `Unit`-$\eta$, and `UnitAt(S, u)` has exact type `Sort(S, u)` without requiring `Pi` covariance.)*

Let `W = (s, I, A, k_fin, r_fin, has_inf, B, r_inf)` with `u_W = level_max(u_A, u_B)`, `W(i) : Sort(s, u_W)`, and motive `P : Π (i : I), W(i) -> Sort(s, w)` (`s_P == s`), and let `w_inf = level_max(u_B, w)`.

- **`R-IW-CHFIN` (`ChildrenFin` — exact descending-index right-nested `Σ`/`UnitAt`):**
  For `r : Nat -> I` and `n : Nat`, define `ChildrenFin_at(W, r, n) : Sort(s, u_W)` by standard `Nat.rec`:
  ```text
  ChildrenFin_at(W, r, zero)   = UnitAt(s, u_W)
  ChildrenFin_at(W, r, succ m) = Sigma (W (r m)) (λ _. ChildrenFin_at(W, r, m))
  ```
  Specifically: `ChildrenFin(W, i, a) := ChildrenFin_at(W, r_fin i a, k_fin i a)`.
  - At `k = 0`: `UnitAt(s, u_W)` (inhabited by `ttAt(s, u_W)`).
  - At `k = 1`: `Σ (_ : W (r 0)), UnitAt(s, u_W)`.
  - At `k = 2`: `Σ (_ : W (r 1)), Σ (_ : W (r 0)), UnitAt(s, u_W)` (outermost element is index `k - 1`, descending to index `0`, terminated by `ttAt(s, u_W)`!).
  - On open neutral `k`: reduces to the standard `NNatRec` neutral `Nat.rec (λ _. Sort(s, u_W)) (UnitAt(s, u_W)) (λ m acc. Σ (_ : W (r m)), acc) k` (checking `level_succ(u_W)` overflow `ERR INFER 601` when forming the open motive `Sort(s, u_W)`).
- **`R-IW-CHINF` (`ChildrenInf`):**
  ```text
  ChildrenInf_motive(W, i, a, b0) :=
    Bool.rec (λ _. Sort(s, u_W)) (UnitAt(s, u_W)) (Π (b : B i a), W (r_inf i a b)) b0
  ChildrenInf(W, i, a) := ChildrenInf_motive(W, i, a, has_inf i a)
  ```
  - At `has_inf = false`: `UnitAt(s, u_W)`. At `has_inf = true`: `Π (b : B i a), W (r_inf i a b)` (exact type `Sort(s_B | s, level_max(u_B, u_W)) == Sort(s, u_W)`). On open `has_inf`: standard `NBoolRec` neutral.
- **`R-IW-SUP` (`OP_SUP(iw_ty, a, c_fin, c_inf)`):**
  - `whnf(infer(iw_ty)) == VSort(s_t, u_t)` (`ERR INFER 602`), `whnf(eval(iw_ty)) == VIW(W, i)` (`ERR INFER 606`).
  - `check_le(infer(a), apply_val(A, i))`; let `a_v = eval(a)`.
  - `check_le(infer(c_fin), ChildrenFin(W, i, a_v))`.
  - `check_le(infer(c_inf), ChildrenInf(W, i, a_v))`.
  - Return `VIW(W, i)`.
- **`R-IW-IHFIN` (`IHFin`):**
  For `P : Π (i : I), W(i) -> Sort(s, w)`, `r : Nat -> I`, `n : Nat`, `c : ChildrenFin_at(W, r, n)`:
  ```text
  IHFin_at(W, P, r, zero)   c = UnitAt(s, w)
  IHFin_at(W, P, r, succ m) c = Sigma (P (r m) (fst c)) (λ _. IHFin_at(W, P, r, m) (snd c))
  ```
  defined via `Nat.rec (λ m. ChildrenFin_at(W, r, m) -> Sort(s, w)) (λ (_ : UnitAt(s, u_W)). UnitAt(s, w)) (λ m ih c. Σ (_ : P (r m) (fst c)), ih (snd c)) n c`. Both branches inhabit `Sort(s, w)` identically for all `s ∈ {F, S}` and all levels `w`.
- **`R-IW-IHINF` (`IHInf`):**
  Let `w_inf = level_max(u_B, w)`.
  ```text
  IHInf(W, P, i, a, c_inf) : Sort(s, w_inf) :=
    Bool.rec (λ b0. ChildrenInf_motive(W, i, a, b0) -> Sort(s, w_inf))
      (λ (_ : UnitAt(s, u_W)). UnitAt(s, w_inf))
      (λ f. Π (b : B i a), P (r_inf i a b) (f b))
      (has_inf i a) c_inf
  ```
  Both branches inhabit `Sort(s, w_inf)` identically for all `s ∈ {F, S}`, `u_B`, and `w` (including `u_B > w` and `w > 0`).
- **`R-IW-REC` (`OP_IW_REC(P, step, w_term)`):**
  - `whnf(infer(w_term)) == VIW(W, idx)` (`ERR INFER 606`).
  - `P : Π (i : I), W(i) -> Sort(s_P, w)` — **STRICT STAGE LOCK (`ERR INFER 607`):** require `s_P == W.stage` (`IW^f.rec` eliminates strictly into `Sort(F, w)`; `IW^s.rec` eliminates strictly into `Sort(S, w)`!).
  - `step` MUST check (`check_le`) against:
    ```text
    Π (i : I), Π (a : A i),
      Π (c_fin : ChildrenFin(W, i, a)),
      Π (c_inf : ChildrenInf(W, i, a)),
      IHFin_at(W, P, r_fin i a, k_fin i a, c_fin) ->
      IHInf(W, P, i, a, c_inf) ->
      P i (sup(W(i), a, c_fin, c_inf))
    ```
  - Return `apply_val(apply_val(eval(P), idx), eval(w_term))`.
- **`R-IW-BETA`, `R-IW-MAP-IH`, `R-IW-MAP-INF` (Open-`k` & Open-`has_inf` $\beta$-Reduction):**
  When `w_term` reduces to `VSup(W, i, a, c_fin, c_inf)`:
  ```text
  IW.rec(P, step, sup(W(i), a, c_fin, c_inf))
    --> step i a c_fin c_inf
          (do_iw_map_ih(W, P, w, step, r_fin i a, k_fin i a, c_fin))
          (do_iw_map_ih_inf(W, P, w_inf, step, i, a, has_inf i a, c_inf))
  ```
  where:
  - **`do_iw_map_ih(W, P, w, step, r, n, c_fin)` (`R-IW-MAP-IH`):**
    - `whnf(n) == VZero`: return **`ttAt(s, w)`** (`VLiftIntro(0, w, VUnit, VTT)` if `s == F`; `VLiftIntro(0, w, VEqS(VUnit, VTT, VTT), VReflS(VUnit, VTT))` if `s == S`).
    - `whnf(n) == VSucc(m)`: return `VPair(do_iw_rec(W, P, step, do_fst(c_fin)), do_iw_map_ih(W, P, w, step, r, m, do_snd(c_fin)))`.
    - Otherwise (`n` neutral): return `VNeutral(IHFin_at(W, P, r, n, c_fin), NIWMapIH(W, P, w, step, r, n, c_fin))`. In `conv_neutral`, `NIWMapIH` discriminates ALL components `(W, P, step, r, n, c_fin)` type-directedly!
  - **`do_iw_map_ih_inf(W, P, w_inf, step, i, a, h_inf, c_inf)` (`R-IW-MAP-INF`):**
    - `whnf(h_inf) == VFalse`: return **`ttAt(s, w_inf)`** (`VLiftIntro(0, w_inf, VUnit, VTT)` if `s == F`; `VLiftIntro(0, w_inf, VEqS(VUnit, VTT, VTT), VReflS(VUnit, VTT))` if `s == S`).
    - `whnf(h_inf) == VTrue`: return built-in closure `VBuiltInInfIH(W, P, step, B_ia, r_inf_ia, c_inf)` representing `λ (b : B i a). do_iw_rec(W, P, step, apply_val(c_inf, b))`.
    - Otherwise (`h_inf` neutral): return `VNeutral(IHInf(W, P, i, a, c_inf), NIWMapInf(W, P, w_inf, step, i, a, h_inf, c_inf))`. In `conv_neutral`, `NIWMapInf` discriminates ALL components `(W, P, step, i, a, h_inf, c_inf)` type-directedly!
  - **No `IW`-$\eta$** in `conv`!

---

## 7. Stratified Equality: Paulin–Mohring `IdF` vs. Strict `EqS` + `K _ s`

### 7.1 Fibrant Identity `IdF` (`Sort(F, u)`, Swan-Box Compatible with Module B)

- **`R-IDF-FORM`:** `IdF(A, a, b)`: require `whnf(infer(A)) == VSort(F, u)` (STRICT `F` -> `ERR INFER 607` on `Sort(S, u)`!), `check_le(infer(a), eval(A))`, `check_le(infer(b), eval(A))`. Result: `VSort(F, u)`.
- **`R-IDF-REFL`:** `reflF(A, a)`: require `whnf(infer(A)) == VSort(F, u)` (`ERR INFER 607`), `check_le(infer(a), eval(A))`. Result: `VIdF(eval(A), eval(a), eval(a))`.
- **`R-IDF-J` (`J _ f(A, a, P, d, y, p)` — 1-Endpoint Paulin–Mohring):**
  1. `whnf(infer(A)) == VSort(F, u)` (`ERR INFER 607`). Let `A_v = eval(A)`.
  2. `check_le(infer(a), A_v)`. Let `a_v = eval(a)`.
  3. `P : Π (y : A), IdF A a y -> Sort(F, w)` — **STRICT `F` MOTIVE (`ERR INFER 607` on `Sort(S, w)`!)**.
  4. `check_le(infer(d), apply_val(apply_val(eval(P), a_v), VReflF(A_v, a_v)))`.
  5. `check_le(infer(y), A_v)`. Let `y_v = eval(y)`.
  6. `check_le(infer(p), VIdF(A_v, a_v, y_v))`.
  7. Result: `apply_val(apply_val(eval(P), y_v), eval(p))`.
- **`R-IDF-BETA`:** `J _ f(A, a, P, d, y, VReflF(_, _)) --> d`. **NO `IdF`-$\eta$, NO `K _ f`!**

### 7.2 Strict Equality `EqS` + `J _ s` + `K _ s` (`Sort(S, u)`, `axiom_mask = 0x0000`)

- **`R-EQS-FORM`:** `EqS(A, a, b)`: `whnf(infer(A)) == VSort(s, u)` (`s ∈ {F, S}`, `ERR INFER 602`), `check_le(infer(a), eval(A))`, `check_le(infer(b), eval(A))`. Result: `VSort(S, u)`.
- **`R-EQS-REFL`:** `reflS(A, a)`: `whnf(infer(A)) == VSort(s, u)`, `check_le(infer(a), eval(A))`. Result: `VEqS(eval(A), eval(a), eval(a))`.
- **`R-EQS-J` (`J _ s(A, a, P, d, y, p)`):**
  - Same as `J _ f`, except `A : Sort(s, u)` (`s ∈ {F, S}`), `p : EqS A a y`, and **`P : Π (y : A), EqS A a y -> Sort(S, w)` (STRICT `S` MOTIVE -> `ERR INFER 607` on `Sort(F, w)`!)**.
- **`R-EQS-BETA`:** `J _ s(A, a, P, d, y, VReflS(_, _)) --> d`.
- **`R-EQS-K` (`K _ s(A, a, P, d, e)` — `axiom_mask = 0x0000`):**
  1. `whnf(infer(A)) == VSort(s, u)` (`s ∈ {F, S}`), `check_le(infer(a), A_v)`.
  2. **`P : EqS A a a -> Sort(S, w)` (STRICT `S` MOTIVE -> `ERR INFER 607` on `Sort(F, w)`!)**.
  3. `check_le(infer(d), apply_val(eval(P), VReflS(A_v, a_v)))`.
  4. `check_le(infer(e), VEqS(A_v, a_v, a_v))`.
  5. Result: `apply_val(eval(P), eval(e))`.
- **`R-EQS-K-BETA`:** `K _ s(A, a, P, d, VReflS(_, _)) --> d`.

---

## 8. Direct-Semantic `SilVM-0` (`Word64`, `WordSlice`, `VMState`, Binary Gas, ISA & Laws)

### 8.1 Base `SilVM-0` Types, Literals & `VMState` Projections

- **`R-W64-TYPE` / `R-W64-LIT`:** `Word64 : Sort(F, 0)`; `OP_W64_LIT(v: u64) : Word64`.
- **`R-SLICE-TYPE` / `R-SLICE-LIT`:** `WordSlice : Sort(F, 0)`; `OP_WORD_SLICE_LIT(off, len) : WordSlice` (`len <= 2^21`, in-bounds of `TLV_CRIT_WORD_SLICES`).
- **`R-VMSTATE-TYPE` / `R-VMSTATE-MK` / `R-VMSTATE-PROJ` / `R-VMSTATE-BETA`:**
  - `VMState : Sort(F, 0)`.
  - `mk_vm_state(pc, status, r0..r15, mem)`: checks `pc, status, r0..r15 ≼ Word64` and `mem ≼ WordSlice`, returns `VMState`.
  - `vm_pc(s) : Word64`, `vm_status(s) : Word64`, `vm_reg[k](s) : Word64` (`0 <= k <= 15`), `vm_mem(s) : WordSlice`.
  - $\beta$-rules: `vm_pc(mk_vm_state(...)) --> pc`, `vm_status(...) --> status`, `vm_reg[k](...) --> r_k`, `vm_mem(...) --> mem`. (No `VMState`-$\eta$ in `conv`; propositional $\eta$ is `OP_AX_VM_STATE_ETA`.)

### 8.2 Exact 64-Bit Unsigned ALU Operations, `w64_bin_rec` & `WordSlice` Operations

Every ALU and `WordSlice` op checks operand types (`Word64` / `WordSlice`) via `check_le`, folds eagerly when ALL operands reduce to literals (`VW64Lit` / `VWordSliceLit`), and otherwise forms a typed neutral.

- **`R-ALU-ADD`:** `c = cin & 1`. `w64_add_lo(a, b, cin) = (a + b + c) mod 2^64`; `w64_add_cout(a, b, cin) = 1 if (a + b + c >= 2^64) else 0` (exact integer sum; in unsigned `u64`: `s1 = a + b; c1 = (s1 < a); s2 = s1 + c; c2 = (s2 < s1); cout = c1 | c2`).
- **`R-ALU-SUB`:** `c = bin & 1`. `w64_sub_lo(a, b, bin) = (a - b - c) mod 2^64`; `w64_sub_bout(a, b, bin) = 1 if ((a < b) || (c == 1 && a == b)) else 0` (EXACT integer `a < b + c` — NEVER wraps `b + c`! At `(0, 2^64-1, 1)`, `sub_lo = 0, sub_bout = 1`).
- **`R-ALU-MUL`:** Exact 128-bit unsigned product `p = a * b`: `w64_mul_lo = p mod 2^64`, `w64_mul_hi = p >> 64`.
- **`R-ALU-CLMUL`:** Exact 128-bit carry-less product over $\mathbb{F} _ 2[x]$: `bit(clmul_lo, k) = XOR _ {i=0..k} (bit(a, i) & bit(b, k - i))`; `bit(clmul_hi, k) = XOR _ {i=k+1..63} (bit(a, i) & bit(b, k + 64 - i))`.
- **`R-ALU-CLZ`:** `w64_clz(0) = 64`; for `a > 0`, `w64_clz(a) = 63 - floor(log2(a)) ∈ [0, 63]`.
- **`R-ALU-SHL` / `R-ALU-SHR`:** Guarded shifts (zero UB!): if `s >= 64` return `0`; else `(a << s) mod 2^64` / `a >> s`.
- **`R-ALU-BITOPS`:** `w64_and(a, b) = a & b`, `w64_or(a, b) = a | b`, `w64_xor(a, b) = a ^ b`.
- **`R-ALU-CMOV`:** `w64_cmov(cond, if_nz, if_z) = if_nz if (cond != 0) else if_z`.
- **`R-ALU-EQ` / `R-ALU-LT` / `R-ALU-BIT`:** Return `Bool`:
  - `w64_eq(a, b) = true` iff `a == b`.
  - `w64_lt(a, b) = true` iff `a < b` (unsigned).
  - `w64_bit(a, k) = true` iff `k < 64 && ((a >> k) & 1) == 1` (`k >= 64 => false`).
- **`R-W64-BINREC-TYPE` / `R-W64-BINREC-BETA`:** `w64_bin_rec(P, base, step, g)`:
  - `P : Word64 -> Sort(s, w)` (`s ∈ {F, S}` — eliminates into BOTH `F` and `S`!).
  - `base ≼ P 0`.
  - `step ≼ Π (x : Word64), IdF Bool (w64_eq x 0) false -> P (w64_shr x 1) -> P x`.
  - `g ≼ Word64`. Result: `P g`.
  - $\beta$: `w64_bin_rec(P, base, step, 0) --> base`; for canonical `g_lit > 0`, `w64_bin_rec(P, base, step, g_lit) --> step g_lit (reflF Bool false) (w64_bin_rec(P, base, step, g_lit >> 1))`.
- **`R-SLICE-LEN` / `R-SLICE-GET` / `R-SLICE-SET` / `R-SLICE-ZERO`:**
  - `slice_len(s) : Word64` (literal fold: `W64Lit(s.len)`).
  - `slice_get(s, i) : Word64` (literal fold: `s[i]` if `i < s.len` else `0`).
  - `slice_set(s, i, v) : WordSlice` (literal fold: if `i < s.len`, allocate updated copy charging `s.len` to `live_slice_words`; if `i >= s.len`, return `s` unchanged charging `0`).
  - `slice_zero(n) : WordSlice` (literal fold: let `m = min(n, 2_097_152)`; allocate `m` zero words charging `m` to `live_slice_words`).

### 8.3 Exact 64-Bit `SilVM-0` ISA (`opcodes 0..20`) & All 4 `TRAP(2)` Triggers (`R-SILVM-ISA`, `R-SILVM-TRAP`)

Instruction word `w : u64` fields:
`[63:58]=op(6) | [57:54]=rd1(4) | [53:50]=rd2(4) | [49:46]=rs1(4) | [45:42]=rs2(4) | [41:38]=rs3(4) | [37:0]=imm(38)`.

Status codes: `0 = RUNNING`, `1 = HALT_OK`, `2 = TRAP`. All 16 registers `r0..r15` are writable. Every instruction reads ALL source registers (`rs1`, `rs2`, `rs3`) BEFORE writing any destination register; for 2-output opcodes (`0..3`), if `rd1 == rd2`, **`rd2` wins** (written second).

**Exact 4 `TRAP(2)` Triggers (`R-SILVM-TRAP`):** Whenever `status == 0` and ANY of the following occurs, transition to `status' = 2` while leaving **`pc`, `r0..r15`, and `mem` COMPLETELY UNCHANGED**:
1. **Trigger 1 (`PC_OOB`):** `pc >= len(prog)`.
2. **Trigger 2 (`BAD_OP`):** `op >= 21`.
3. **Trigger 3 (`NONZERO_UNUSED`):** Any bit in an unused field for `op` (per the table below) is `1`.
4. **Trigger 4 (`MEM_OOB`):** `LOAD_IN` with `r[rs1] >= len(inp)`, OR `LOAD_MEM` / `STORE_MEM` with `r[rs1] >= len(mem)`.

| `op` | Mnemonic | Used Fields | Unused-Bits Hex Mask (`(w & mask) != 0 => TRAP(2)`) | Exact Semantics (when `status == 0` and no trap) |
|---:|---|---|---|---|
| `0` | `ADD_CARRY` | `rd1, rd2, rs1, rs2, rs3` | `0x0000_003F_FFFF_FFFF` | `rd1 = add_lo(rs1,rs2,rs3); rd2 = add_cout(rs1,rs2,rs3); pc += 1` |
| `1` | `SUB_BORROW` | `rd1, rd2, rs1, rs2, rs3` | `0x0000_003F_FFFF_FFFF` | `rd1 = sub_lo(rs1,rs2,rs3); rd2 = sub_bout(rs1,rs2,rs3); pc += 1` |
| `2` | `MUL_WIDE` | `rd1, rd2, rs1, rs2` | `0x0000_03FF_FFFF_FFFF` | `rd1 = mul_lo(rs1,rs2); rd2 = mul_hi(rs1,rs2); pc += 1` |
| `3` | `CLMUL_WIDE` | `rd1, rd2, rs1, rs2` | `0x0000_03FF_FFFF_FFFF` | `rd1 = clmul_lo(rs1,rs2); rd2 = clmul_hi(rs1,rs2); pc += 1` |
| `4` | `CLZ64` | `rd1, rs1` | `0x003C_3FFF_FFFF_FFFF` | `rd1 = clz64(rs1); pc += 1` (`clz64(0) = 64`) |
| `5` | `SHL` | `rd1, rs1, rs2` | `0x003C_03FF_FFFF_FFFF` | `rd1 = shl(rs1, rs2); pc += 1` (`rs2 >= 64 => 0`) |
| `6` | `SHR` | `rd1, rs1, rs2` | `0x003C_03FF_FFFF_FFFF` | `rd1 = shr(rs1, rs2); pc += 1` (`rs2 >= 64 => 0`) |
| `7` | `AND` | `rd1, rs1, rs2` | `0x003C_03FF_FFFF_FFFF` | `rd1 = rs1 & rs2; pc += 1` |
| `8` | `OR` | `rd1, rs1, rs2` | `0x003C_03FF_FFFF_FFFF` | `rd1 = rs1 \| rs2; pc += 1` |
| `9` | `XOR` | `rd1, rs1, rs2` | `0x003C_03FF_FFFF_FFFF` | `rd1 = rs1 ^ rs2; pc += 1` |
| `10` | `CMOV` | `rd1, rs1, rs2, rs3` | `0x003C_003F_FFFF_FFFF` | `rd1 = (rs1 != 0) ? rs2 : rs3; pc += 1` |
| `11` | `EQ` | `rd1, rs1, rs2` | `0x003C_03FF_FFFF_FFFF` | `rd1 = (rs1 == rs2) ? 1 : 0; pc += 1` |
| `12` | `LT` | `rd1, rs1, rs2` | `0x003C_03FF_FFFF_FFFF` | `rd1 = (rs1 < rs2) ? 1 : 0; pc += 1` (unsigned) |
| `13` | `LOAD_IN` | `rd1, rs1` | `0x003C_3FFF_FFFF_FFFF` | if `rs1 < len(inp)`: `rd1 = inp[rs1]; pc += 1` else `TRAP(2)` |
| `14` | `LOAD_MEM` | `rd1, rs1` | `0x003C_3FFF_FFFF_FFFF` | if `rs1 < len(mem)`: `rd1 = mem[rs1]; pc += 1` else `TRAP(2)` |
| `15` | `STORE_MEM` | `rs1, rs2` | `0x03FC_03FF_FFFF_FFFF` | if `rs1 < len(mem)`: `mem[rs1] = rs2; pc += 1` else `TRAP(2)` |
| `16` | `LEN_IN` | `rd1` | `0x003F_FFFF_FFFF_FFFF` | `rd1 = len(inp); pc += 1` |
| `17` | `LEN_MEM` | `rd1` | `0x003F_FFFF_FFFF_FFFF` | `rd1 = len(mem); pc += 1` |
| `18` | `MOVI` | `rd1, imm` | `0x003F_FFC0_0000_0000` | `rd1 = imm` (38-bit zero-ext); `pc += 1` |
| `19` | `BR_IF` | `rs1, imm` | `0x03FC_3FC0_0000_0000` | `pc = (rs1 != 0) ? imm : (pc + 1)` (absolute) |
| `20` | `HALT` | *(none)* | `0x03FF_FFFF_FFFF_FFFF` | `status = 1` (`HALT_OK`); `pc` unchanged |

*(Mask verification: `bits[57:54]` = `0x03C0_0000_0000_0000`, `bits[53:50]` = `0x003C_0000_0000_0000`, `bits[49:46]` = `0x0003_C000_0000_0000`, `bits[45:42]` = `0x0000_3C00_0000_0000`, `bits[41:38]` = `0x0000_03C0_0000_0000`, `bits[37:0]` = `0x0000_003F_FFFF_FFFF`.)*

### 8.4 `silvm_step`, `silvm_exec`, Symbolic Branch-Free Lowering & `vm_summary`

Let `bool_to_w64(b) := Bool.rec (λ _. Word64) 0 1 b`.

- **`R-SILVM-STEP-IDLE`:** If `whnf(vm_status(st)) == VW64Lit(c)` with `c != 0`: return `st` unchanged (even if `prog`, `inp`, `pc`, regs, `mem` are open; `0` VM steps charged).
- **`R-SILVM-STEP-FAST`:** Fires iff **`EvalCtx.ictx_len == 0`** AND `prog, inp` are `VWordSliceLit` AND `st` reduces to ground `VMkVMState(VW64Lit(pc), VW64Lit(0), VW64Lit(r0..r15), VWordSliceLit(mem))`. Executes 1 ISA instruction, increments `slab_vm_steps += 1` (rejecting with `ERR BUDGET 805` if `> 2^30`), and if `STORE_MEM` succeeds increments `live_slice_words += mem.len`.
- **`R-SILVM-STEP-SYM` (Branch-Free Symbolic Lowering):** Fires when `R-SILVM-STEP-IDLE` and `R-SILVM-STEP-FAST` do not apply, AND `whnf(prog) == VWordSliceLit(p_words)`, `whnf(vm_pc(st)) == VW64Lit(pc_val)`, and `whnf(vm_status(st)) == VW64Lit(0)`:
  - Extract `r[k] = do_vm_reg(k, st)` and `mem = do_vm_mem(st)`.
  - If `pc_val >= p_words.len` OR `op >= 21` OR `(w & unused_mask[op]) != 0`: return `VMkVMState(pc_val, 2, r[0..15], mem)`.
  - Otherwise construct `VMkVMState(pc', status', r'[0..15], mem')` branch-freely:
    - ALU ops `0..12`, `LEN_IN`, `LEN_MEM`, `MOVI`: compute destination value(s) via the corresponding symbolic `do_alu_*`/`do_slice_len` ops (`EQ`/`LT` wrapped in `bool_to_w64`), `rd2` overwrites `rd1` if `rd1 == rd2`, `pc' = pc_val + 1`, `status' = 0`, `mem' = mem`.
    - `13` (`LOAD_IN`): `ok = bool_to_w64(do_w64_lt(v1, do_slice_len(inp)))`; `pc' = do_w64_cmov(ok, pc_val + 1, pc_val)`; `status' = do_w64_cmov(ok, 0, 2)`; `r'[rd1] = do_w64_cmov(ok, do_slice_get(inp, v1), r[rd1])`; `mem' = mem`.
    - `14` (`LOAD_MEM`): identical using `mem` instead of `inp`.
    - `15` (`STORE_MEM`): `ok = bool_to_w64(do_w64_lt(v1, do_slice_len(mem)))`; `pc' = do_w64_cmov(ok, pc_val + 1, pc_val)`; `status' = do_w64_cmov(ok, 0, 2)`; `r' = r`; `mem' = do_slice_set(mem, v1, v2)` (total OOB no-op leaves `mem` unchanged on trap!).
    - `19` (`BR_IF`): `pc' = do_w64_cmov(v1, imm, pc_val + 1)`; `status' = 0`; `r' = r`; `mem' = mem`.
    - `20` (`HALT`): `pc' = pc_val`; `status' = 1`; `r' = r`; `mem' = mem`.
  - In all other open cases (open `prog`, open `pc`, or open `status`), return neutral `NSilvmStep(prog, inp, st)`.
- **`R-SILVM-EXEC-ZERO`:** If `whnf(gas) == VW64Lit(0)`: return `st` (`0` steps).
- **`R-SILVM-EXEC-IDLE`:** If `whnf(vm_status(st)) == VW64Lit(c)` with `c != 0`: return `st` (`0` steps).
- **`R-SILVM-EXEC-FAST`:** Fires iff **`EvalCtx.ictx_len == 0`** AND `prog, inp, st, gas` are ALL ground literals (`gas > 0`, `status == 0`). Runs native loop up to `gas` steps, stopping immediately when `status != 0`, charging ONLY actual `RUNNING` steps executed to `slab_vm_steps <= 2^30`, and charging `mem.len` ONCE to `live_slice_words` iff at least one `STORE_MEM` succeeds.
- **`R-SILVM-EXEC-HALF`:** When `gas` is `VW64Lit(g > 0)` and fast-path does not fire (open `prog`/`inp`/`st` or `ictx_len > 0`):
  ```text
  s1 = do_silvm_exec(prog, inp, st, g >> 1)
  s2 = do_silvm_exec(prog, inp, s1, g >> 1)
  return do_silvm_step(prog, inp, s2) if (g & 1) == 1 else s2
  ```
  When `gas` is neutral, return `NSilvmExec(prog, inp, st, gas)`.
- **`R-VM-SUMMARY` (Deterministic NbE-Invariant AST-Order `vm_summary`):**
  1. **When it runs:** Executed for item `k` **strictly after** `infer` and `check_le` on item `k` succeed (ill-typed items fail in Stage 6 before `vm_summary`).
  2. **Scope & Environment:** Scans **only the current item `k`'s own DAG** (`i = 0 .. item.node_count - 1`, NOT unfolded `ImportSig` `DEF` bodies), evaluating closed (`max_free_var[i] == 0`) `OP_SILVM_STEP` and `OP_SILVM_EXEC` nodes under `val_env = []` and `env_levels = [Param(0), ..., Param(item.univ_arity - 1)]`.
  3. **Selection:** Selects every closed `OP_SILVM_STEP` or `OP_SILVM_EXEC` node `i` whose child operands ALL evaluate to ground literals (`VWordSliceLit`, ground `VMkVMState`, `VW64Lit`), **including closed ground nodes with `gas == 0` or `status != 0`** (all producing a ground `VMkVMState(pc, status, r0..r15, mem)`).
  4. **Closed Ground VM Cache (Single Execution / Single Charge):** Each item maintains a per-node cache `closed_vm_res[node_idx]` populated on the first ground evaluation of closed node `i` (during `infer`/`conv`, or during this post-pass if not yet evaluated) and reused on all subsequent evaluations, guaranteeing that NEITHER `slab_vm_steps` NOR `live_slice_words` is ever double-charged across `infer`, `conv`, and `R-VM-SUMMARY`!
  5. **Digest Framing:**
     - If ZERO such nodes exist in item `k`: `vm_summary = 0`.
     - Otherwise, feed each selected node `i` in strictly ascending `i` order into a single streaming `BLAKE3_derive("SLIR3:STEP")` hasher:
       ```text
       node_idx:u32 || op:u8 || res_pc:u64 || res_status:u64 || res_r0:u64 || ... || res_r15:u64
         || res_mem_len:u64 || BLAKE3_derive("SLIR3:NODE", res_mem_words_le)[32]
       ```
       where `BLAKE3_derive("SLIR3:NODE", res_mem_words_le)` is exact `derive_key` mode on the `res_mem_len * 8` LE bytes (NOT `BLAKE3_keyed(K_NODE, ...)`; cross-noted in `spec/SLIR-v3.md` §6.1), and set `vm_summary: u64` to the first 8 bytes (LE) of the finalized digest.

### 8.5 Complete Table of 30 Primitive `IdF` / `EqS` Laws (`axiom_mask = 0x0000`)

Every law below is mechanically verified pre-Step-1B by `tools/verify_axioms_bv.py`. All return `IdF` except `OP_AX_W64_BIN_REC_STEP_S` (`EqS`, `Sort(S)`). Write `W_MAX = 0xFFFFFFFFFFFFFFFF` (`2^64 - 1`) and `SLICE_CAP = 2097152` (`2^21`).

**Frozen `eval` & Neutral Semantics for ALL 30 `OP_AX_*` (`0x53..0x70`):**
- `eval(val_env, env_levels, OP_AX_*(a_0, ..., a_{m-1}))` evaluates each operand `v_j = eval(val_env, env_levels, a_j)` left-to-right, constructs the instantiated return type `ty` (`VIdF` or `VEqS`), and **ALWAYS returns the neutral `VNeutral(ty, NAx(op, [v_0, ..., v_{m-1}]))`**.
- **NEVER fold `OP_AX_*` to `VReflF` or `VReflS`**, even when all operands are ground literals (`J _ f`, `J _ s`, and `K _ s` reduce strictly on `VReflF`/`VReflS` and remain neutral on `NAx`).
- Budget cost: `eval(OP_AX_*)` charges `+1` `nbe_steps` (standard `eval` entry) and `+2` `arena_slots` (`+1` for `VNeutral` wrapper, `+1` for `NAx` node, plus any boxed slots created while constructing `ty`). `conv_neutral` on `NAx` is specified in §9.

#### A. Binary Gas, `silvm_exec`, `VMState` & Extensionality (5 Laws)
1. **`R-AX-BINREC-F` (`0x53` `OP_AX_W64_BIN_REC_STEP_F(P, base, step, g, nz)`):**
   Requires **`P : Word64 -> Sort(F, w)` (STRICT `F`, else `ERR INFER 607`)**, `base ≼ P 0`, `step ≼ Π x, IdF Bool (w64_eq x 0) false -> P (w64_shr x 1) -> P x`, `g ≼ Word64`, `nz ≼ IdF Bool (w64_eq g 0) false`.
   Type: `IdF (P g) (w64_bin_rec P base step g) (step g nz (w64_bin_rec P base step (w64_shr g 1)))`.
2. **`R-AX-BINREC-S` (`0x54` `OP_AX_W64_BIN_REC_STEP_S(P, base, step, g, nz)`):**
   Requires **`P : Word64 -> Sort(S, w)` (STRICT `S`, else `ERR INFER 607`)**, same remaining premises.
   Type: `EqS (P g) (w64_bin_rec P base step g) (step g nz (w64_bin_rec P base step (w64_shr g 1)))`.
3. **`R-AX-SILVM-EXEC` (`0x55` `OP_AX_SILVM_EXEC_STEP(prog, inp, st, g, nz)`):**
   Requires `prog ≼ WordSlice`, `inp ≼ WordSlice`, `st ≼ VMState`, `g ≼ Word64`, and **`nz ≼ IdF Bool (w64_eq g 0) false`**.
   Let `s2 = silvm_exec prog inp (silvm_exec prog inp st (w64_shr g 1)) (w64_shr g 1)`.
   Type: `IdF VMState (silvm_exec prog inp st g) (Bool.rec (λ _. VMState) s2 (silvm_step prog inp s2) (w64_bit g 0))`.
4. **`R-AX-VM-ETA` (`0x56` `OP_AX_VM_STATE_ETA(s)`):**
   Requires `s ≼ VMState`.
   Type: `IdF VMState (mk_vm_state (vm_pc s) (vm_status s) (vm_reg 0 s) ... (vm_reg 15 s) (vm_mem s)) s`.
5. **`R-AX-W64-EXT` (`0x57` `OP_AX_W64_EXT(a, b, h)`):**
   Requires `a ≼ Word64`, `b ≼ Word64`, `h ≼ Π (k : Word64), IdF Bool (w64_lt k 64) true -> IdF Bool (w64_bit a k) (w64_bit b k)`.
   Type: `IdF Word64 a b`.

#### B. All 7 `WordSlice` `IdF` Laws (Explicit Bug-B1 Fixes Locked!)
*(Uniform operand checks across `0x58..0x5E`: `s ≼ WordSlice`, `i, j, v, n ≼ Word64`, plus explicit `IdF Bool ...` witness checks below.)*
6. **`R-AX-SLICE-LEN-SET` (`0x58`):** `(s ≼ WordSlice, i ≼ Word64, v ≼ Word64)` -> `IdF Word64 (slice_len (slice_set s i v)) (slice_len s)`.
7. **`R-AX-SLICE-GET-SET-EQ` (`0x59`):** `(s ≼ WordSlice, i ≼ Word64, v ≼ Word64, h_lt ≼ IdF Bool (w64_lt i (slice_len s)) true)` -> `IdF Word64 (slice_get (slice_set s i v) i) v`.
8. **`R-AX-SLICE-GET-SET-NE` (`0x5A`):** `(s ≼ WordSlice, i ≼ Word64, j ≼ Word64, v ≼ Word64, h_ne ≼ IdF Bool (w64_eq i j) false)` -> `IdF Word64 (slice_get (slice_set s i v) j) (slice_get s j)`.
9. **`R-AX-SLICE-GET-OOB` (`0x5B`):** `(s ≼ WordSlice, i ≼ Word64, h_oob ≼ IdF Bool (w64_lt i (slice_len s)) false)` -> `IdF Word64 (slice_get s i) 0`.
10. **`R-AX-SLICE-SET-OOB` (`0x5C`):** `(s ≼ WordSlice, i ≼ Word64, v ≼ Word64, h_oob ≼ IdF Bool (w64_lt i (slice_len s)) false)` -> `IdF WordSlice (slice_set s i v) s`.
11. **`R-AX-SLICE-LEN-ZERO` (`0x5D`):** `(n ≼ Word64)` -> **`IdF Word64 (slice_len (slice_zero n)) (Bool.rec (λ _. Word64) 2097152 n (w64_lt n 2097152))`** (explicitly `min(n, 2^21)`!).
12. **`R-AX-SLICE-GET-ZERO` (`0x5E`):** `(n ≼ Word64, i ≼ Word64)` -> `IdF Word64 (slice_get (slice_zero n) i) 0`.

#### C. All 18 `Word64` ALU `IdF` Bit/Recurrence Laws (Covering All 13 ALU Families)
*(Uniform operand checks across `0x5F..0x70`: every non-witness operand `a, b, k, s, cond, if_nz, if_z, cin, bin` checks `≼ Word64`; for `0x66`, `h_eq ≼ IdF Bool (w64_eq a b) true`.)*
13. **`R-AX-ALU-AND` (`0x5F`):** `(a, b, k)` -> `IdF Bool (w64_bit (w64_and a b) k) (Bool.rec (λ _. Bool) false (w64_bit b k) (w64_bit a k))`.
14. **`R-AX-ALU-OR` (`0x60`):** `(a, b, k)` -> `IdF Bool (w64_bit (w64_or a b) k) (Bool.rec (λ _. Bool) (w64_bit b k) true (w64_bit a k))`.
15. **`R-AX-ALU-XOR` (`0x61`):** `(a, b, k)` -> `IdF Bool (w64_bit (w64_xor a b) k) (Bool.rec (λ _. Bool) (w64_bit b k) (Bool.rec (λ _. Bool) true false (w64_bit b k)) (w64_bit a k))`.
16. **`R-AX-ALU-SHL` (`0x62`):** `(a, s, k)` -> `IdF Bool (w64_bit (w64_shl a s) k) (Bool.rec (λ _. Bool) false (Bool.rec (λ _. Bool) (w64_bit a (w64_sub_lo k s 0)) false (w64_lt k s)) (w64_lt k 64))`.
17. **`R-AX-ALU-SHR` (`0x63`):** `(a, s, k)` -> `IdF Bool (w64_bit (w64_shr a s) k) (Bool.rec (λ _. Bool) false (Bool.rec (λ _. Bool) false (w64_bit a (w64_add_lo k s 0)) (w64_lt s 64)) (w64_lt k 64))`.
18. **`R-AX-ALU-CMOV` (`0x64`):** `(cond, if_nz, if_z)` -> `IdF Word64 (w64_cmov cond if_nz if_z) (Bool.rec (λ _. Word64) if_nz if_z (w64_eq cond 0))`.
19. **`R-AX-ALU-EQ-REFL` (`0x65`):** `(a)` -> `IdF Bool (w64_eq a a) true`.
20. **`R-AX-ALU-EQ-SOUND` (`0x66`):** `(a, b, h_eq)` with `h_eq ≼ IdF Bool (w64_eq a b) true` -> `IdF Word64 a b`.
21. **`R-AX-ALU-LT` (`0x67`):** `(a, b)` ->
    `IdF Bool (w64_lt a b) (Bool.rec (λ _. Bool) (Bool.rec (λ _. Bool) false (Bool.rec (λ _. Bool) (w64_bit b 0) false (w64_bit a 0)) (w64_eq (w64_shr a 1) (w64_shr b 1))) true (w64_lt (w64_shr a 1) (w64_shr b 1)))`.
22. **`R-AX-ALU-CLZ` (`0x68`):** `(a)` ->
    `IdF Word64 (w64_clz a) (Bool.rec (λ _. Word64) (w64_sub_lo (w64_clz (w64_shr a 1)) 1 0) 64 (w64_eq a 0))`.
23. **`R-AX-ALU-ADD-LO` (`0x69`):** `(a, b, cin)` — let `a0 = w64_and a 1`, `b0 = w64_and b 1`, `c0 = w64_and cin 1`, `s0 = w64_xor (w64_xor a0 b0) c0`, `c1 = w64_or (w64_and a0 b0) (w64_and c0 (w64_xor a0 b0))`, `S = w64_add_lo (w64_shr a 1) (w64_shr b 1) c1`:
    Type: `IdF Word64 (w64_add_lo a b cin) (w64_or (w64_shl S 1) s0)`.
24. **`R-AX-ALU-ADD-COUT` (`0x6A`):** `(a, b, cin)` — same `S`:
    Type: `IdF Word64 (w64_add_cout a b cin) (w64_shr S 63)`.
25. **`R-AX-ALU-SUB-LO` (`0x6B`):** `(a, b, bin)` — let `nb = w64_xor b W_MAX`, `nc = w64_xor (w64_and bin 1) 1`:
    Type: `IdF Word64 (w64_sub_lo a b bin) (w64_add_lo a nb nc)`.
26. **`R-AX-ALU-SUB-BOUT` (`0x6C`):** `(a, b, bin)` — same `nb, nc`:
    Type: `IdF Word64 (w64_sub_bout a b bin) (w64_xor (w64_add_cout a nb nc) 1)`.
27. **`R-AX-ALU-MUL-LO` (`0x6D`):** `(a, b)` — let `p_lo = w64_mul_lo (w64_shr a 1) b`, `term = w64_cmov (w64_and a 1) b 0`:
    Type: `IdF Word64 (w64_mul_lo a b) (Bool.rec (λ _. Word64) (w64_add_lo (w64_shl p_lo 1) term 0) 0 (w64_eq a 0))`.
28. **`R-AX-ALU-MUL-HI` (`0x6E`):** `(a, b)` — same `p_lo, term`, `p_hi = w64_mul_hi (w64_shr a 1) b`, `c_lo = w64_add_cout (w64_shl p_lo 1) term 0`:
    Type: `IdF Word64 (w64_mul_hi a b) (Bool.rec (λ _. Word64) (w64_add_lo (w64_or (w64_shl p_hi 1) (w64_shr p_lo 63)) c_lo 0) 0 (w64_eq a 0))`.
29. **`R-AX-ALU-CLMUL-LO` (`0x6F`):** `(a, b)` — let `p_lo = w64_clmul_lo (w64_shr a 1) b`, `term = w64_cmov (w64_and a 1) b 0`:
    Type: `IdF Word64 (w64_clmul_lo a b) (Bool.rec (λ _. Word64) (w64_xor (w64_shl p_lo 1) term) 0 (w64_eq a 0))`.
30. **`R-AX-ALU-CLMUL-HI` (`0x70`):** `(a, b)` — same `p_lo`, `p_hi = w64_clmul_hi (w64_shr a 1) b`:
    Type: `IdF Word64 (w64_clmul_hi a b) (Bool.rec (λ _. Word64) (w64_or (w64_shl p_hi 1) (w64_shr p_lo 63)) 0 (w64_eq a 0))`.

---

## 9. Type-Directed Closure NbE, Lazy `DEF` Unfolding & Complete `conv` / `conv_neutral` Tables

- **`R-NBE-ENV`:** Every NbE closure carries `(ast_frame_id, body_node_idx, env_vals, env_levels)` (plus `ty_env, d_val` for `ClosLamCod` per `R-LAM`) so universe-polymorphic `DEF` bodies preserve instantiated levels inside closures.
- **`R-NBE-WHNF` (`VDefLazy` Spine Accumulation & Demand-Driven Unfolding):**
  - Evaluating a `DEF` import (`OP_CONST` or `01`-inline) yields `VDefLazy(imp_idx, inst_lvls, empty_spine)` (`+1` `arena_slots`). Evaluating a `THM` import yields opaque `VNeutral(inst_ty, NConst(imp_idx, inst_lvls))` (NEVER unfolded).
  - **`apply_val(VDefLazy(imp, lvls, spine), arg)`:** Does NOT unfold! Appends `arg` to `spine` -> `VDefLazy(imp, lvls, spine ▷ arg)` (`+1` `arena_slots` for spine node, `+1` `nbe_steps` for `apply_val`).
  - **All other eliminators** (`do_fst`, `do_snd`, `do_lower`, `do_empty_rec`, `do_bool_rec`, `do_nat_rec`, `do_iw_rec`, `do_iw_map_ih`, `do_iw_map_ih_inf`, `do_j_f`, `do_j_s`, `do_k_s`, `do_w64_bin_rec`, `do_alu_*`, `do_slice_*`, `do_vm_proj`, `do_silvm_step`, `do_silvm_exec`) and `infer` head inspections call `whnf(v)` on their scrutinee/type.
  - **`unfold_def(VDefLazy(imp, lvls, spine))`:** Charges `+1` `nbe_steps`, evaluates `cur = eval(empty_env, lvls, imp.frame, imp.body_root)`, then replays every `arg` in `spine` in FIFO application order via `cur = apply_val(cur, arg)`.
  - **`whnf(v)`:** While `v` is `VDefLazy`, replace `v = unfold_def(v)`. (`whnf` increments `stack_depth` by `+1`/`-1` and does NOT independently charge `nbe_steps` beyond `unfold_def`.)
- **Type-Directed `conv(ctx_len, ty, v1, v2)`:**
  First compute `w_ty = whnf(ty)` (charging `+1` `nbe_steps` on entry to `conv`). When `w_ty == VSort(_, _)`, the outer `(s, u)` of `w_ty` is ignored for non-`VSort` type constructors (while `VSort` vs `VSort` checks `s1 == s2 && level_eq(u1, u2)`).
  1. **`R-CONV-UNIT`:** If `w_ty == VUnit`: immediately return **`true`** (full `Unit`-$\eta$, including neutral-vs-neutral `x ≡ y` and `f x ≡ f y`!).
  2. **`R-CONV-PI` ($\Pi$-$\eta$):** If `w_ty == VPi(A, B_clo)`: allocate fresh neutral `x = VNeutral(A, NVar(ctx_len))`, return `conv(ctx_len + 1, apply_clo(B_clo, x), apply_val(v1, x), apply_val(v2, x))`.
  3. **`R-CONV-SIGMA` ($\Sigma$-$\eta$):** If `w_ty == VSigma(A, B_clo)`: let `f1 = do_fst(v1)`, `f2 = do_fst(v2)`; return `conv(ctx_len, A, f1, f2) && conv(ctx_len, apply_clo(B_clo, f1), do_snd(v1), do_snd(v2))`.
  4. **`R-CONV-LIFT` (`Lift`-$\eta$ & `Lift` type rule):**
     - **Values at `w_ty == VLift(u, v, A)`:** return `conv(ctx_len, A, do_lower(v1), do_lower(v2))`.
     - **Types (`w_ty == VSort(_, _)`):** `VLift(u1, v1, A1) ≡ VLift(u2, v2, A2)` iff `level_eq(u1, u2) && level_eq(level_max(u1, v1), level_max(u2, v2)) && conv(ctx_len, VSort(S, u1), A1, A2)`.
  5. **`R-CONV-DEF-LAZY` (Deterministic Lazy `DEF` Unfolding & Speculative Spine Typing):** Before unfolding `VDefLazy`, inspect raw `(v1, v2)`:
     - If BOTH are `VDefLazy(imp1, lvls1, spine1)` and `VDefLazy(imp2, lvls2, spine2)`:
       - If `imp1 == imp2` AND `len(spine1) == len(spine2)` AND `all level_eq(lvls1[j], lvls2[j])`:
         step `cur_ty = eval(empty_env, lvls1, imp1.frame, imp1.type_root)`; for `j = 0 .. len(spine1) - 1`, `whnf(cur_ty)` is `VPi(dom, cod_clo)`: call `conv(ctx_len, dom, spine1[j], spine2[j])` (**if `ERR BUDGET 801..805` occurs, PROPAGATE IMMEDIATELY without falling back to unfolding!**), and advance `cur_ty = apply_clo(cod_clo, spine1[j])`. If all spine args return `true`, return **`true`** immediately without unfolding!
       - Fallback (inapplicable or speculative `false`): if `imp1 > imp2`, unfold ONLY `v1` and recurse; else if `imp2 > imp1`, unfold ONLY `v2` and recurse; else (`imp1 == imp2`), unfold BOTH `v1` and `v2` and recurse.
     - If ONLY ONE of `(v1, v2)` is `VDefLazy`: unfold that one and recurse.
  6. **`R-CONV-SORT`:** At `w_ty == VSort(_, _)`, `VSort(s1, u1) ≡ VSort(s2, u2)` iff **`s1 == s2 && level_eq(u1, u2)`** (`Sort(F, u) ≢ Sort(S, u)` inside `conv`!).
  7. **`R-CONV-IW` / `R-CONV-EQ` (Complete Structural Value Comparison Table — NEVER $\eta$ on `IW`/`IdF`/`EqS`/`VMState`/`Bool`/`Nat`/`Word64`/`WordSlice`!):**
     After `R-CONV-DEF-LAZY` ensures neither `v1` nor `v2` is `VDefLazy`:
     - **0-ary Types/Literals (`VEmpty`, `VUnit`, `VBool`, `VFalse`, `VTrue`, `VNat`, `VZero`, `VWord64`, `VWordSlice`, `VVMState`):** `true` iff identical constructor tag.
     - **`VPi(A1, B1)` vs `VPi(A2, B2)`** (and identically **`VSigma(A1, B1)` vs `VSigma(A2, B2)`**): `conv(ctx_len, VSort(S, 0), A1, A2)` AND with fresh `x = VNeutral(A1, NVar(ctx_len))`, `conv(ctx_len + 1, VSort(S, 0), apply_clo(B1, x), apply_clo(B2, x))`.
     - **`VSucc(n1)` vs `VSucc(n2)`:** `conv(ctx_len, VNat, n1, n2)`.
     - **`VIW(s1, I1, A1, kf1, rf1, hi1, B1, ri1, idx1)` vs `VIW(s2, ...)`:** require `s1 == s2`, then in exact order compare `I` (at `VSort(S, 0)`), `A` (at `I1 -> Sort(S, 0)`), `k_fin` (at `Π i:I1, A1 i -> Nat`), `r_fin` (at `Π i:I1, A1 i -> Nat -> I1`), `has_inf` (at `Π i:I1, A1 i -> Bool`), `B` (at `Π i:I1, A1 i -> Sort(S, 0)`), `r_inf` (at `Π i:I1, Π a:A1 i, B1 i a -> I1`), and `idx` (at `I1`).
     - **`VSup(a1, cf1, ci1)` vs `VSup(a2, cf2, ci2)` at `w_ty == VIW(W, i)`:** compare `a1 ≡ a2` at `A i`, `cf1 ≡ cf2` at `ChildrenFin(W, i, a1)`, `ci1 ≡ ci2` at `ChildrenInf(W, i, a1)`.
     - **`VIdF(A1, a1, b1)` vs `VIdF(A2, a2, b2)`:** compare `A1 ≡ A2` at `VSort(F, 0)`, `a1 ≡ a2` at `A1`, `b1 ≡ b2` at `A1`. (Identical for **`VEqS`** with `VSort(S, 0)`.)
     - **`VReflF` vs `VReflF` at `w_ty == VIdF(_, _, _)`:** immediately **`true`** (same for **`VReflS` vs `VReflS` at `w_ty == VEqS(_, _, _)`**; `VReflF` vs `VNeutral` is **`false`**, `VReflS` vs `VNeutral` is **`false`**).
     - **`VW64Lit(x1)` vs `VW64Lit(x2)`:** `x1 == x2`.
     - **`VWordSliceLit(w1)` vs `VWordSliceLit(w2)`:** `len(w1) == len(w2)` and `w1[j] == w2[j]` for all `0 <= j < len(w1)`.
     - **`VMkVMState(pc1, st1, r1[0..15], m1)` vs `VMkVMState(pc2, st2, r2[0..15], m2)`:** compare `pc`, `status`, `r[0]..r[15]` at `VWord64`, then `mem` at `VWordSlice`.
     - **`VNeutral(_, n1)` vs `VNeutral(_, n2)`:** delegate to `conv_neutral(ctx_len, n1, n2).is_some()`.
     - **Any mismatched heads:** return **`false`**.
  8. **`R-CONV-NEUTRAL` (Complete Type-Returning Neutral Conversion Table):** `conv_neutral(ctx_len, n1, n2) -> Option<Val>` charges `+1` `nbe_steps` and returns `Some(matched_ty)` iff `n1` and `n2` have the exact same neutral constructor and all subcomponents convert at their exact dependent types:
     - **`NVar(lvl1)` vs `NVar(lvl2)`:** `lvl1 == lvl2` -> `Some(ty_of_var(lvl1))`.
     - **`NConst(imp1, lvls1)` vs `NConst(imp2, lvls2)`:** `imp1 == imp2` and `all level_eq(lvls1, lvls2)` -> `Some(eval(empty_env, lvls1, imp1.type_root))`.
     - **`NApp(f1, a1)` vs `NApp(f2, a2)`:** `conv_neutral(f1, f2) == Some(VPi(A, B_clo))` and `conv(A, a1, a2)` -> `Some(apply_clo(B_clo, a1))`.
     - **`NFst(p1)` / `NSnd(p1)`:** `conv_neutral(p1, p2) == Some(VSigma(A, B_clo))` -> `Some(A)` / `Some(apply_clo(B_clo, do_fst(VNeutral(VSigma(A, B_clo), p1))))`.
     - **`NLower(e1)`:** `conv_neutral(e1, e2) == Some(VLift(u, v, A))` -> `Some(A)`.
     - **`NEmptyRec(P1, e1)`:** `conv_neutral(e1, e2) == Some(VEmpty)`, `conv(Empty -> Sort(S,0), P1, P2)` -> `Some(apply_val(P1, VNeutral(VEmpty, e1)))`.
     - **`NBoolRec(P1, bf1, bt1, b1)`:** `conv_neutral(b1, b2) == Some(VBool)`, `conv(Bool -> Sort(S,0), P1, P2)`, `conv(P1 false, bf1, bf2)`, `conv(P1 true, bt1, bt2)` -> `Some(apply_val(P1, VNeutral(VBool, b1)))`.
     - **`NNatRec(P1, z1, s1, n1)`:** `conv_neutral(n1, n2) == Some(VNat)`, `conv(Nat -> Sort(S,0), P1, P2)`, `conv(P1 zero, z1, z2)`, `conv(Π k:Nat, P1 k -> P1 (succ k), s1, s2)` -> `Some(apply_val(P1, VNeutral(VNat, n1)))`.
     - **`NIWRec(W1, P1, step1, w1)`:** `conv_neutral(w1, w2) == Some(VIW(W, idx))`, compare `P1 ≡ P2` (at `Π i:I, W i -> Sort(s, 0)`), compare `step1 ≡ step2` (at `step_ty(W, P1)`) -> `Some(apply_val(apply_val(P1, idx), VNeutral(VIW(W, idx), w1)))`.
     - **`NIWMapIH(W1, P1, w_lvl1, step1, r1, n1, c1)`:** `conv_neutral(n1, n2) == Some(VNat)`, compare `VIW(W1, ...)` params, `P1 ≡ P2`, `step1 ≡ step2`, `r1 ≡ r2` (at `Nat -> I1`), `c1 ≡ c2` (at `ChildrenFin_at(W1, r1, n1)`) -> `Some(IHFin_at(W1, P1, r1, n1, c1))`.
     - **`NIWMapInf(W1, P1, winf1, step1, i1, a1, h1, c1)`:** `conv_neutral(h1, h2) == Some(VBool)`, compare `W1` params, `P1 ≡ P2`, `step1 ≡ step2`, `i1 ≡ i2` (at `I1`), `a1 ≡ a2` (at `A1 i1`), `c1 ≡ c2` (at `ChildrenInf(W1, i1, a1)`) -> `Some(IHInf(W1, P1, i1, a1, c1))`.
     - **`NJF(A1, a1, P1, d1, y1, p1)` / `NJS(...)`:** `conv_neutral(p1, p2) == Some(VIdF/VEqS(A, a, y))`, compare `P1 ≡ P2`, `d1 ≡ d2` (at `P1 a refl`) -> `Some(apply_val(apply_val(P1, y), VNeutral(..., p1)))`.
     - **`NKS(A1, a1, P1, d1, e1)`:** `conv_neutral(e1, e2) == Some(VEqS(A, a, a))`, compare `P1 ≡ P2`, `d1 ≡ d2` (at `P1 reflS`) -> `Some(apply_val(P1, VNeutral(VEqS(A, a, a), e1)))`.
     - **`NW64BinRec(P1, base1, step1, g1)`:** `conv_neutral(g1, g2) == Some(VWord64)`, compare `P1 ≡ P2`, `base1 ≡ base2`, `step1 ≡ step2` -> `Some(apply_val(P1, VNeutral(VWord64, g1)))`.
     - **`NAlu(op1, args1)` / `NSlice(op1, args1)` / `NVmProj(op1, reg1, s1)` / `NSilvmStep(p1, i1, s1)` / `NSilvmExec(p1, i1, s1, g1)`:** require identical opcode (and `reg1 == reg2`), convert every operand at its fixed `Word64`/`WordSlice`/`VMState` type -> return the fixed result type (`Word64`, `Bool`, `WordSlice`, or `VMState`).
     - **`NAx(op1, args1)`:** require identical opcode `op1 == op2 ∈ 0x53..0x70`, convert every operand `args1[j] ≡ args2[j]` at its exact dependent premise type from §8.5 -> return the instantiated `VIdF(...)` / `VEqS(...)` computed from `args1`.

---

## 10. Exact Canonical Resource Budget Table (Bit-Exact C99 / Rust Parity)

All budgets are abstract counts (NEVER `sizeof(Val)` bytes, NEVER wall-clock time!). Per-item counters (`nbe_steps`, `arena_slots`, `live_slice_words`) reset to `0` at the start of each `ImportSig` check and each `ItemEntry` check. `slab_vm_steps` is cumulative across the entire `.slab`. Budget exhaustion during `ImportSig` validation propagates directly as `ERR BUDGET 801..805` (Exit `2`, `item_idx = imp_idx`).

| Rule ID | Budget | Hard Cap | Exact Increment Rule (`ERR BUDGET 801..805`, Exit `2`) |
|---|---|---:|---|
| `R-BUDGET-NBE` | `nbe_steps` | `16_777_216` (`2^24`) | `+1` on entry to: `infer`, `eval`, `apply_val`, `apply_clo`, `unfold_def`, `conv`, `conv_neutral`, `do_fst`, `do_snd`, `do_lower`, `do_empty_rec`, `do_bool_rec`, `do_nat_rec`, `do_iw_rec`, `do_iw_map_ih`, `do_iw_map_ih_inf`, `do_j_f`, `do_j_s`, `do_k_s`, `do_w64_bin_rec`, `do_alu_*`, `do_slice_*`, `do_vm_proj`, `do_silvm_step`, `do_silvm_exec`. (`whnf` does NOT independently increment `nbe_steps`; each unfolding inside `whnf` charges via `unfold_def`.) Reject `801` if `> 2^24`. |
| `R-BUDGET-ARENA` | `arena_slots` | `4_194_304` (`2^22`) | **Inline (`0` slots):** `VEmpty`, `VUnit`, `VTT`, `VBool`, `VFalse`, `VTrue`, `VNat`, `VZero`, `VWord64`, `VWordSlice`, `VVMState`, `VW64Lit(u64)`, static `VWordSliceLit`. **Boxed (`+1` slot each):** `VSort`, `VPi`, `VLam`, `VSigma`, `VPair`, `VLift`, `VLiftIntro`, `VSucc`, `VIW`, `VSup`, `VIdF`, `VReflF`, `VEqS`, `VReflS`, `VMkVMState`, `VDefLazy`, each `VDefLazy` spine append (`+1`), `VBuiltIn*`, `VNeutral` wrapper (`+1`), each neutral spine node (`+1`, incl. `NAx`), and each `ty_env`/`val_env` cons-cell (`+1` each). Reject `802` if `> 2^22`. |
| `R-BUDGET-STACK` | `stack_depth` | `4096` | Single combined counter incremented `+1` on entry / `-1` on exit of `infer`, `eval`, `whnf`, `conv`, `conv_neutral`, `apply_val`, `apply_clo`, and all `do_*` eliminators. Reject `803` if `> 4096`. |
| `R-BUDGET-SLICE` | `live_slice_words` | `8_388_608` (`2^23`) | Monotonic per-item allocated word count (independent of GC/Drop!). Static Zone-A `VWordSliceLit` = `0`. `slice_zero(n)` literal fold: `+= min(n, 2^21)`. In-bounds `slice_set` literal fold: `+= s.len` (OOB = `0`). `silvm_step` ground in-bounds `STORE_MEM`: `+= mem.len`. `silvm_exec` ground loop with `>= 1` in-bounds `STORE_MEM`: `+= mem.len` ONCE. Closed ground VM cache (`R-VM-SUMMARY`) prevents double-charging across `infer`/`conv`/`vm_summary`. Reject `804` if `> 2^23`. |
| `R-BUDGET-VM` | `slab_vm_steps` | `1_073_741_824` (`2^30`) | Cumulative across `.slab`. Incremented ONLY by actual `RUNNING` instructions executed in ground fast-path `silvm_step`/`silvm_exec` (closed ground nodes cached per `R-VM-SUMMARY` so executed once). Reject `805` if `> 2^30`. |

---

## 11. Phase-3B Module B (`CAP_CUBICAL_I`) Compatibility & Consistency Anchor

1. **Zero Rewrite Guarantee:** Every Module A opcode (`0x01..0x70`), `canon_hash`, `ClaimCID`, `DefCID`, and fibrant `Sort(F, u)` item remains permanently valid with bit-identical CIDs under Phase-3B Module B (`CAP_CUBICAL_I`, opcodes `0x80..0xFF`).
2. **Cubical Guard:** Under `CAP_CUBICAL_I`, interval contexts set `EvalCtx.ictx_len = |Psi| > 0`, automatically disabling `SilVM-0` fast-path (`R-SILVM-STEP-FAST` / `R-SILVM-EXEC-FAST`) and falling back to branch-free symbolic `silvm_step` + halving `silvm_exec`, while equipping `IdF` with Swan-boxed `transp`/`hcomp` (`IdF ≃ Path`) compatible with Paulin–Mohring `J _ f` and fibrant `IW^f`.
3. **Stratified Soundness Target (Phase 3B):** Concrete `Module A _ {<K}` ($K < 65534$) is proved consistent via a Setoid/PER semantic model inside `Sort(S, K + 1)` that explicitly derives every single one of the 30 primitive `IdF`/`EqS` laws in §8.5 as theorems of the model.
