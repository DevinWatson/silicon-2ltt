# `2LTT-SILICON-B` — Module B (`CAP_CUBICAL_I`) Cubical Type Theory, HITs, Coinductive `IM` & Wire Specification

**Status:** FROZEN (Phase 3B, Clean-Sheet Master Plan v3.4 — Option B1 Modular Sibling Extension)
**Scope:** Complete wire-level, typing (`R-B-*`), normalization, conversion, and budget specification for **Module B (`CAP_CUBICAL_I = 0x0001`)**: De Morgan Interval `I`, Dimension Context `Ψ` (`ictx_len = |Ψ|`), Face Lattice `Φ` & Partial Systems, CHM Cubical `Path`/`transp`/`hcomp`/`Glue` (Univalence), Swan-Boxed `IdF ≃ Path`, `Pushout` ($S^1$ and higher spheres), `SetQuot`, `PropTrunc`, Guarded Coinductive `IM` & `IM.bisim`, strict `SilVM-0` `ictx_len == 0` lock, strict 2LTT stratification (`Sort(F)` vs. `Sort(S)`/`EqS`/`K _ s`), `LEM + CAP_CUBICAL_I` mutual exclusion, and concrete `Module A _ {<K}` consistency anchor.
**Base Specifications (100% Immutable):** [SLIR-v3.md](SLIR-v3.md), [2LTT-SILICON-A.md](2LTT-SILICON-A.md)
**Exploit Matrix:** [CUBICAL_EXPLOIT_MATRIX.json](CUBICAL_EXPLOIT_MATRIX.json)

> [!IMPORTANT]
> Clean-room Checkers **A-Cubical** (`check_b/siv3_cubical_check.c`) and **B-Cubical** (`crates/siv3-cubical/`) MUST be implemented strictly from this specification, `spec/SLIR-v3.md`, and `spec/2LTT-SILICON-A.md` without cross-reading each other or `units/cubical/`. Module A (`check/siv3_check.c`, `crates/siv3-kernel/`, `units/golden/`) remains 100% immutable. Every multi-byte integer is **little-endian (LE)**. Zero floats anywhere.

---

## 1. Capability Bit, `LEM` Mutual Exclusion & Module-A Invariance

### 1.1 Capability & Axiom Bit Assignments (`R-B-CAP`, `R-B-LEM-EXCL`)

1. **`CAP_CUBICAL_I = 0x0000_0000_0000_0001` (`bit 0` of `u64` capability mask):**
   - Module B checkers accept `slab_caps ∈ {0x0000, 0x0001}`. Any other bit (`(slab_caps & ~1ULL) != 0`) MUST be rejected with **`ERR HDR 204`** (`0, 0`).
   - Every `ItemEntry` and `ImportSigEntry` MUST satisfy `(caps & ~slab_caps) == 0` (else `ERR TLV 310` for items, `ERR IMPORT 402` for imports).
2. **`AX_LEM = 0x0000_0000_0000_0001` (`bit 0` of `u64` `axiom_mask`):**
   - Classical Law of Excluded Middle (`AX_LEM`) is **strictly mutually exclusive** with constructive cubical univalence (`CAP_CUBICAL_I`):
     - In Stage 3 (`TLV`), for every `ItemEntry[k]`: if `(item.axiom_mask & 1ULL) != 0 && ((slab_caps | item.caps) & 1ULL) != 0`, **MUST REJECT with `ERR TLV 312` (`ERR_TLV_LEM_CUBICAL_CONFLICT`, `item_idx = k, node_idx = 0`)**. This check takes precedence over generic `ERR TLV 310` on `axiom_mask != 0`.
     - In Stage 4 (`IMPORT`), for every `ImportSigEntry[i]`: after `401` (`kind_flags`/`univ_arity`), if `(imp.axiom_mask & 1ULL) != 0 && ((slab_caps | imp.caps) & 1ULL) != 0`, **MUST REJECT with `ERR IMPORT 409` (`ERR_IMP_LEM_CUBICAL_CONFLICT`, `item_idx = i, node_idx = 0`)**. This check takes precedence over generic `ERR IMPORT 402`.
   - All remaining `axiom_mask` bits (and `AX_LEM` when `slab_caps == 0`) remain unsupported and reject with `ERR TLV 310` / `ERR IMPORT 402`.
   - Consequently, every accepted Module-A or Module-B slab runs strictly at `axiom_mask == 0x0000`.
3. **100% Bit-Exact Module-A Invariance (`R-B-CAPS0-LOCK`):**
   - Every valid Module-A slab (`slab_caps == 0`) MUST verify identically under Module-B checkers with bit-exact identical `ClaimCID`, `DefCID`, `vm_summary`, `slab_vm_steps`, and `R _ N` transcript.
   - Any Module-B opcode (`0x80..0xAD`) appearing inside a `ItemEntry` with `(item.caps & CAP_CUBICAL_I) == 0` MUST be rejected during Stage 5 (`DAG`) with **`ERR DAG 516` (`ERR_DAG_CAP_REQUIRED`, `item_idx, node_idx`)**. Inside an `ImportSigEntry` slice with `(imp.caps & CAP_CUBICAL_I) == 0`, it wraps as **`ERR IMPORT 404` (`imp_idx, node_idx`)** per `SLIR-v3.md` §10.3.
   - Any unassigned opcode byte (`0x00`, `0x0E..0x10`, `0x1D..0x1F`, `0x23..0x27`, `0x2F`, `0x71..0x7F`, `0x97`, `0x9D..0x9F`, `0xAE..0xFF`) MUST be rejected with **`ERR DAG 505`** (`ERR IMPORT 404` in imports).
   - The `11`-tag inline primitive table (`SLIR-v3.md` §5.3, `val ∈ 1..11` and `256..65791`) is **100% UNCHANGED** (no new inline primitives are added in Module B).

---

## 2. Complete Module-B Wire Opcode Table (`0x80..0xAD`) & `canon_hash`

Module B adds exactly **42 opcodes** in the reserved range `0x80..0xAD`. Module-A opcodes `0x01..0x70` are completely unchanged. **Term variable binding** (`OP_PI`, `OP_LAM`, `OP_SIGMA`) and **interval dimension binding** (`Ψ`) are **strictly separate De Bruijn namespaces** (`OP_VAR` indexes `Γ`; `OP_IVAR` indexes `Ψ`).

| Hex | Dec | Opcode Name | Wire Payload (before children) | Children (`TermRef`, exact order) | Binds `Ψ` (`I` var)? | Face-Restricted Slot? |
|---|---:|---|---|---|---|---|
| `0x80` | `128` | `OP_I0` | *(none)* | *(none)* | No | No |
| `0x81` | `129` | `OP_I1` | *(none)* | *(none)* | No | No |
| `0x82` | `130` | `OP_IVAR` | `dim_idx: uleb32` (`< 32`) | *(none)* | No | No |
| `0x83` | `131` | `OP_IMIN` | *(none)* | `(r, s)` | No | No |
| `0x84` | `132` | `OP_IMAX` | *(none)* | `(r, s)` | No | No |
| `0x85` | `133` | `OP_IREV` | *(none)* | `(r)` | No | No |
| `0x86` | `134` | `OP_F0` | *(none)* | *(none)* | No | No |
| `0x87` | `135` | `OP_F1` | *(none)* | *(none)* | No | No |
| `0x88` | `136` | `OP_FEQ0` | *(none)* | `(r)` | No | No |
| `0x89` | `137` | `OP_FEQ1` | *(none)* | `(r)` | No | No |
| `0x8A` | `138` | `OP_FAND` | *(none)* | `(phi, psi)` | No | No |
| `0x8B` | `139` | `OP_FOR` | *(none)* | `(phi, psi)` | No | No |
| `0x8C` | `140` | `OP_SYS` | `branch_cnt: u8` (`<= 16`) | `(A, phi_0, t_0, ..., phi_{m-1}, t_{m-1})` (`1 + 2*m`) | No | `t_k` under `phi_k` |
| `0x8D` | `141` | `OP_PATH` | *(none)* | `(A_line, a0, a1)` | `c0` (`A_line`) | No |
| `0x8E` | `142` | `OP_PLAM` | *(none)* | `(A_line, body)` | `c0`, `c1` | No |
| `0x8F` | `143` | `OP_PAPP` | *(none)* | `(p, r)` | No | No |
| `0x90` | `144` | `OP_TRANSP` | *(none)* | `(A_line, phi, u0)` | `c0` (`A_line`) | `A_line` const on `phi` |
| `0x91` | `145` | `OP_HCOMP` | *(none)* | `(A, phi, u_tube, u0)` | `c2` (`u_tube`) | `u_tube` under `phi` |
| `0x92` | `146` | `OP_GLUE` | *(none)* | `(A, phi, T, e)` | No | `T, e` under `phi` |
| `0x93` | `147` | `OP_GLUE_INTRO` | *(none)* | `(A, phi, T, e, t, a)` | No | `T, e, t` under `phi` |
| `0x94` | `148` | `OP_UNGLUE` | *(none)* | `(g)` | No | No |
| `0x95` | `149` | `OP_IDF_BOX` | *(none)* | `(A, a, b, phi, p)` | No | `p` const on `phi` |
| `0x96` | `150` | `OP_IDF_UNBOX` | *(none)* | `(q)` | No | No |
| `0x98` | `152` | `OP_PUSHOUT` | *(none)* | `(A, B, C, f, g)` | No | No |
| `0x99` | `153` | `OP_PO_INL` | *(none)* | `(P_ty, a)` | No | No |
| `0x9A` | `154` | `OP_PO_INR` | *(none)* | `(P_ty, b)` | No | No |
| `0x9B` | `155` | `OP_PO_PUSH` | *(none)* | `(P_ty, c, r)` | No | No |
| `0x9C` | `156` | `OP_PO_REC` | *(none)* | `(P, fl, fr, fp, x)` | No | No |
| `0xA0` | `160` | `OP_SETQUOT` | *(none)* | `(A, R)` | No | No |
| `0xA1` | `161` | `OP_QMK` | *(none)* | `(Q_ty, a)` | No | No |
| `0xA2` | `162` | `OP_QEQ` | *(none)* | `(Q_ty, a, b, rel, r)` | No | No |
| `0xA3` | `163` | `OP_QTRUNC` | *(none)* | `(Q_ty, x, y, p, q, r, s)` | No | No |
| `0xA4` | `164` | `OP_SETQUOT_REC` | *(none)* | `(P, is_set_P, f, feq, x)` | No | No |
| `0xA5` | `165` | `OP_PROPTRUNC` | *(none)* | `(A)` | No | No |
| `0xA6` | `166` | `OP_TMK` | *(none)* | `(T_ty, a)` | No | No |
| `0xA7` | `167` | `OP_TSQUASH` | *(none)* | `(T_ty, x, y, r)` | No | No |
| `0xA8` | `168` | `OP_PROPTRUNC_REC` | *(none)* | `(P, is_prop_P, f, x)` | No | No |
| `0xA9` | `169` | `OP_IM` | *(none)* | `(I, A, B, r, idx)` | No | No |
| `0xAA` | `170` | `OP_IM_HEAD` | *(none)* | `(x)` | No | No |
| `0xAB` | `171` | `OP_IM_TAIL` | *(none)* | `(x)` | No | No |
| `0xAC` | `172` | `OP_IM_COREC` | *(none)* | `(M_ty, S, h_step, t_step, seed)` | No | No |
| `0xAD` | `173` | `OP_IM_BISIM` | *(none)* | `(M_ty, Rel, bh, bt, x, y, rel_xy)` | No | No |

### 2.1 Stage-5 DAG Validation Extensions (`R-B-DAG-MFIV`, `R-B-DAG-ICTX0`)

1. **`OP_IVAR` Payload Lock:** `dim_idx: uleb32` MUST satisfy `dim_idx < 32` (`MAX_ICTX_LEN = 32`), else reject with **`ERR DAG 517` (`ERR_DAG_UNBOUND_IVAR`)**.
2. **`OP_SYS` Payload Lock:** `branch_cnt: u8` MUST satisfy `branch_cnt <= 16` (`MAX_SYS_BRANCHES = 16`), else reject with **`ERR DAG 505`**. Child count is `1 + 2 * branch_cnt` (`1..33`).
3. **Bottom-Up `max_free_ivar[i]`:** Computed alongside `max_free_var[i]` during Stage 5:
   - `OP_IVAR(d)`: `max_free_ivar = d + 1`.
   - Interval-binding child slots (`OP_PATH` `c0`, `OP_PLAM` `c0, c1`, `OP_TRANSP` `c0`, `OP_HCOMP` `c2`): contribute `max(0, child_mfiv - 1)`.
   - All other children: contribute `child_mfiv`.
   - Roots (`type_root`, and `body_root` if present) MUST satisfy `max_free_var[root] == 0` (`ERR DAG 513`) AND `max_free_ivar[root] == 0` (**`ERR DAG 517`**).
4. **Zero-Dimension Reachability `reach_ictx0[i]`:** Alongside reverse reachability `reach[i]`, compute `reach_ictx0[i]` starting from `type_root` (and `body_root`), propagating downward ONLY through non-interval-binding child slots. For Module-A frames (0 interval binders), `reach_ictx0[i] == 1` for every node. In Module B, a node with `reach_ictx0[i] == 0` appears strictly inside `ictx_len > 0` and is NEVER selected by `R-VM-SUMMARY` (`§8`).

### 2.2 Exact Syntactic `canon_hash` Encoding (`R-B-CANON-HASH`)

Using `K_NODE = BLAKE3_derive("SLIR3:NODE", "")` (`SLIR-v3.md` §6.2):
```text
canon_hash(n) = BLAKE3_keyed(K_NODE, op:u8 || payload_bytes || child_hash[0][32] || ... || child_hash[m-1][32])
```
- **`OP_IVAR(dim_idx)` (`0x82`):** `payload_bytes = dim_idx:u32` (4 B LE), `m = 0`.
- **`OP_SYS(branch_cnt; A, phi_0, t_0, ...)` (`0x8C`):** `payload_bytes = branch_cnt:u8` (1 B), followed by `1 + 2 * branch_cnt` child hashes in exact order.
- **All other 40 Module-B opcodes (`0x80..0x81, 0x83..0x8B, 0x8D..0x96, 0x98..0x9C, 0xA0..0xAD`):** `payload_bytes` is empty (`0` bytes), followed by exact ordered child hashes.

---

## 3. De Morgan Interval `I`, Face Lattice `Φ` & Dimension Action `act_val`

### 3.1 Canonical Free De Morgan Algebra for `IVal` (`R-B-IVAL-NF`)

Active dimension variables have De Bruijn levels `0, 1, ..., ictx_len - 1` (`ictx_len <= 32`). Wire `OP_IVAR(d)` resolves to `ienv[ictx_len - 1 - d]`. Every `IVal` has a **unique canonical Disjunctive Normal Form (DNF)**: a sorted antichain of up to `MAX_DNF_CLAUSES = 64` conjunction cubes:
```text
ICube = (pos_mask: u32, neg_mask: u32)   // represents (/\_{k in pos} x_k) /\ (/\_{k in neg} ~x_k)
IVal  = sorted_antichain([ICube_0, ..., ICube_{n-1}])
```
Note: In the free De Morgan algebra on `I`, `x_k /\ ~x_k` is **NOT** `0` and `x_k \/ ~x_k` is **NOT** `1`; both bit `k` in `pos_mask` and bit `k` in `neg_mask` may be set simultaneously.
- **Subsumption:** `c1` subsumes `c2` (`c1 >= c2`) iff `(c1.pos & c2.pos) == c1.pos && (c1.neg & c2.neg) == c1.neg`.
- **Normalization:** Remove any cube subsumed by another distinct cube; sort lexicographically ascending by `(pos_mask, neg_mask)`. Exceeding `64` clauses rejects with **`ERR BUDGET 802`**.
- **Constants & Atoms:** `I0 = []` (empty join); `I1 = [(0, 0)]` (empty conjunction); `IAtom(k) = [(1u << k, 0)]`; `INegAtom(k) = [(0, 1u << k)]`.
- **Operations:**
  - `imax(a, b)` ($a \vee b$): union of cubes, normalize.
  - `imin(a, b)` ($a \wedge b$): pairwise `(c1.pos | c2.pos, c1.neg | c2.neg)`, normalize.
  - `irev(a)` ($\sim a$): if `a == I0` return `I1`; if `a == I1` return `I0`; else take the `imin` across all cubes `c ∈ a` of the `imax` of `{IAtom(k) | k ∈ c.neg} ∪ {INegAtom(k) | k ∈ c.pos}`.
  - **Equality (`ival_eq(a, b)`):** Exact structural equality of normalized cube lists.
  - **Substitution (`ival_act(a, isub)`):** For each cube `c ∈ a`, take `imin` over `isub[k]` (`k ∈ c.pos`) and `irev(isub[k])` (`k ∈ c.neg`), then `imax` across cubes.

### 3.2 Canonical Face Lattice `Φ` (`FaceVal`) (`R-B-FACE-NF`)

Face formulas inhabit the CCHM distributive lattice `Φ` generated by `(x_k = 0)` and `(x_k = 1)` subject to `(x_k = 0) /\ (x_k = 1) = Bot` (and **NO** excluded middle `(x_k = 0) \/ (x_k = 1) != Top`). Every `FaceVal` has a **unique canonical DNF**: a sorted antichain of up to `MAX_DNF_CLAUSES = 64` **consistent** partial assignments:
```text
FaceCube = (zero_mask: u32, one_mask: u32)  // invariant: (zero_mask & one_mask) == 0
FaceVal  = sorted_antichain([FaceCube_0, ..., FaceCube_{n-1}])
```
- **Subsumption:** `c1 >= c2` iff `(c1.z & c2.z) == c1.z && (c1.o & c2.o) == c1.o`. Sort ascending by `(zero_mask, one_mask)`.
- **Constants:** `FBot = []` (`len == 0`); `FTop = [(0, 0)]` (`len == 1 && z == 0 && o == 0`).
- **Operations:**
  - `face_eq1(r : IVal)`: for each cube `(p, n) ∈ r`, if `(p & n) == 0`, emit `FaceCube(zero = n, one = p)` (inconsistent cubes `p & n != 0` vanish to `Bot`); normalize.
  - `face_eq0(r : IVal)`: `face_eq1(irev(r))`.
  - `face_or(f1, f2)`: union of cubes, normalize.
  - `face_and(f1, f2)`: pairwise `(c1.z | c2.z, c1.o | c2.o)` keeping ONLY cubes with `((c1.z | c2.z) & (c1.o | c2.o)) == 0`; normalize.
  - `face_act(f, isub)`: for each cube `(z, o) ∈ f`, take `face_and` over `face_eq0(isub[k])` (`k ∈ z`) and `face_eq1(isub[k])` (`k ∈ o`), then `face_or` across cubes.
  - **`face_forall_dim(f, dim_lvl)`:** Universal quantification $\forall i. \phi$: keep ONLY cubes `c ∈ f` with `((c.z | c.o) & (1u << dim_lvl)) == 0`.
  - **Equality (`face_eq(f1, f2)`):** Exact structural equality of normalized cube lists.

### 3.3 Cube Substitution `cube_sub(cube)` & Semantic Action `act_val(v, isub)` (`R-B-ACT`)

A consistent `FaceCube(z, o)` defines the dimension substitution `isub` on active dimensions `0 .. ictx_len - 1`:
- `isub[k] = I0` if `(z >> k) & 1 == 1`,
- `isub[k] = I1` if `(o >> k) & 1 == 1`,
- `isub[k] = IAtom(k)` otherwise.

`act_val(v, isub)` applies dimension substitution `isub` to any semantic `Val`:
1. **Inline scalars & Module-A literals (`VEmpty`, `VUnit`, `VTT`, `VBool`, `VFalse`, `VTrue`, `VNat`, `VZero`, `VWord64`, `VWordSlice`, `VVMState`, `VW64Lit`, `VWordSliceLit`, `VSort`):** returned unchanged.
2. **Structural constructors (`VSucc`, `VPair`, `VLift`, `VLiftIntro`, `VIdF`, `VReflF`, `VEqS`, `VReflS`, `VMkVMState`, `VIW`, `VSup`, `VPushout`, `VPoInl`, `VPoInr`, `VSetQuot`, `VQMk`, `VPropTrunc`, `VTMk`, `VIM`, `VIMCorec`):** recursively apply `act_val` to all sub-`Val`s.
3. **Boundary-sensitive cubical constructors (MUST re-fire boundary reductions!):**
   - `VPoPush(P_ty, c, r)` -> `do_po_push(act(P_ty), act(c), ival_act(r, isub))`.
   - `VQEq(Q_ty, a, b, rel, r)` -> `do_qeq(act(Q_ty), act(a), act(b), act(rel), ival_act(r, isub))`.
   - `VQTrunc(Q_ty, x, y, p, q, r, s)` -> `do_qtrunc(act(Q_ty), act(x), act(y), act(p), act(q), ival_act(r, isub), ival_act(s, isub))`.
   - `VTSquash(T_ty, x, y, r)` -> `do_tsquash(act(T_ty), act(x), act(y), ival_act(r, isub))`.
   - `VIdBox(A, a, b, phi, p)` -> `do_id_box(act(A), act(a), act(b), face_act(phi, isub), act(p))`.
   - `VGlue(A, phi, T_clo, e_clo)` -> `do_glue_ty(act(A), face_act(phi, isub), act_clo(T_clo, isub), act_clo(e_clo, isub))`.
   - `VGlueIntro(A, phi, T_clo, e_clo, t_clo, a)` -> `do_glue_intro(act(A), face_act(phi, isub), act_clo(T_clo, isub), act_clo(e_clo, isub), act_clo(t_clo, isub), act(a))`.
   - `VSys(A, m, branches, envs)` -> apply `face_act` to each branch face `phi_k` and restrict captured `val_env`/`ienv`: if ANY `phi_k'` becomes `FTop`, evaluate the first such `t_k` in the restricted env immediately; otherwise drop `FBot` branches and return updated `VSys`.
   - `VHComp(ty, phi, u_iclo, u0)` -> `do_hcomp(act(ty), face_act(phi, isub), act_iclo(u_iclo, isub), act(u0))`.
   - `VTranspIM(im_iclo, phi, x0)` -> `do_transp(act_iclo(im_iclo, isub), face_act(phi, isub), act(x0))`.
   - `VIMBisim(im, idx, Rel, bh, bt, x, y, rel, k)` -> `do_im_bisim_at(..., ival_act(k, isub))`.
4. **Closures (`VPi`, `VLam`, `VSigma`, `VPath`, `VPLam`, `VBuiltIn*`):** apply `act_val` to captured `Val`s / `val_env` / `ty_env`, and `ival_act` to captured `ienv` (leaving bound dimension slots fresh).
5. **`VDefLazy`:** apply `act_val` to every argument in the spine.
6. **`VNeutral(ty, neut)`:** recursively apply `act_val` to all sub-terms/intervals/faces and **re-invoke the corresponding eliminator** (`apply_val`, `do_fst`, `do_snd`, `do_lower`, `do_papp`, `do_transp`, `do_hcomp`, `do_unglue`, `do_id_unbox`, `do_bool_rec`, `do_nat_rec`, `do_iw_rec`, `do_j_f`, `do_po_rec`, `do_setquot_rec`, `do_proptrunc_rec`, `do_im_head`, `do_im_tail`, `do_alu`, `do_slice`, `do_vm_proj`, `do_silvm`, etc.) so any newly exposed boundary or constructor immediately reduces!

---

## 4. Strict 2LTT Stratification, Interval/Face Escape & Face-Split Typing

### 4.1 Pseudo-Sorts `V_ITYPE` & `V_FTYPE` (`R-B-STRAT-ESCAPE`, `R-B-STRAT-F`)

- `OP_I0`, `OP_I1`, `OP_IVAR`, `OP_IMIN`, `OP_IMAX`, `OP_IREV` infer internal pseudo-type **`V_ITYPE`** (NOT a `VSort(s, u)`!).
- `OP_F0`, `OP_F1`, `OP_FEQ0`, `OP_FEQ1`, `OP_FAND`, `OP_FOR` infer internal pseudo-type **`V_FTYPE`** (NOT a `VSort(s, u)`!).
- **`R-B-STRAT-ESCAPE`:** Whenever ANY non-interval, non-face typing slot (`check_le`, `inf_sort`, `inf_tag`, `chk_motive`, or top-level `type_root`/`body_root`) encounters `V_ITYPE` or `V_FTYPE`, **MUST REJECT with `ERR INFER 611` (`ERR_INFER_INTERVAL_ESCAPE`)**.
- Whenever an interval slot (`inf_interval`) encounters a type other than `V_ITYPE`, reject with **`ERR INFER 612` (`ERR_INFER_EXPECTED_INTERVAL`)**.
- Whenever a face slot (`inf_face`) encounters a type other than `V_FTYPE`, reject with **`ERR INFER 613` (`ERR_INFER_EXPECTED_FACE`)**.
- **`R-B-STRAT-F`:** Every Module-B type former (`OP_PATH`, `OP_PLAM`, `OP_TRANSP`, `OP_HCOMP`, `OP_SYS`, `OP_GLUE`, `OP_GLUE_INTRO`, `OP_IDF_BOX`, `OP_PUSHOUT`, `OP_PO_REC`, `OP_SETQUOT`, `OP_SETQUOT_REC`, `OP_PROPTRUNC`, `OP_PROPTRUNC_REC`, `OP_IM`, `OP_IM_COREC`, `OP_IM_BISIM`) requires STRICT fibrant `Sort(F, u)` for all type/motive/carrier/relation arguments; any `Sort(S, u)` rejects with **`ERR INFER 607` (`ERR_INFER_STAGE_MISMATCH`)**.

### 4.2 Cube-Split Face-Restricted Typing & Conversion (`R-B-FACE-SPLIT`, `R-B-SYS`)

`InferEnv` carries `(ty_env, val_env, ctx_len, ienv, ictx_len, fid, env_levels, under_bot: bool)` (with `EvalCtx.ictx_len` synchronized to `e->ictx_len` during every `infer`/`eval`/`conv` call!).
- **Checking a sub-judgment `J` under face `phi : FaceVal` (`with_face(e, phi, J)`):**
  1. If `e.under_bot || face_is_bot(phi)`: run `J` once with `e'` identical to `e` except `e'.under_bot = true`.
  2. Else if `face_is_top(phi)`: run `J` once with `e` unchanged.
  3. Else: for each cube `c ∈ phi` (in ascending canonical order), form `e_c` by applying `act_val(..., cube_sub(c))` to `e.ty_env`/`e.val_env` and `ival_act(..., cube_sub(c))` to `e.ienv`, and run `J` with `e_c`!
- **Checking conversion under face `phi` (`conv_under_face(cl, icl, phi, ty, v1, v2)`):**
  - If `under_bot || face_is_bot(phi)`: immediately return **`true`**.
  - Else for each cube `c ∈ phi`: compute `isub = cube_sub(c)` and require `conv(cl, icl, act_val(ty, isub), act_val(v1, isub), act_val(v2, isub)) == true`.
- **Typing & Evaluation of `OP_SYS(A, m; phi_0, t_0, ..., phi_{m-1}, t_{m-1})` (`R-B-SYS-TYPE`, `R-B-SYS-AGREE`, `R-B-SYS-LAZY`):**
  1. Check `A : Sort(F, u)` (`ERR INFER 602` / `607` / `611`). Let `A_v = eval(A)`.
  2. For `k = 0 .. m - 1`: check `phi_k : Face` (`ERR INFER 613`) and evaluate `pv[k] = eval_face(phi_k)`.
  3. Compute `cov = pv[0] ∨ ... ∨ pv[m - 1]` (`FBot` if `m == 0`).
  4. **Coverage check (`R-B-SYS-TYPE`):** If `!e.under_bot && !face_is_top(cov)`: **REJECT (`ERR INFER 614` `ERR_INFER_SYS_COVERAGE`)**!
  5. **Branch typing:** For `k = 0 .. m - 1`: under `with_face(e, pv[k])`, check `t_k ≼ A_v` (note: if `!e.under_bot && face_is_bot(pv[k])`, skip checking `t_k` with `under_bot = true`? NO — run with `under_bot = true` so ill-typed syntax in dead branches is still caught!).
  6. **Pairwise overlap agreement (`R-B-SYS-AGREE`):** If `!e.under_bot`: for every pair `0 <= j < k < m`, let `ov = face_and(pv[j], pv[k])`. If `!face_is_bot(ov)`: for each cube `c ∈ ov`, evaluate `t_j` and `t_k` under `cube_sub(c)` and require `conv(act_val(A_v, c), v_j, v_k) == true`, else **REJECT (`ERR CONV 702` `ERR_CONV_SYS_DISAGREE`)**!
  7. Return `A_v`.
  8. **Lazy `eval(OP_SYS)` (`R-B-SYS-LAZY`):** Evaluate `A_v` and `pv[0..m-1]`. If ANY `k` (smallest index) has `face_is_top(pv[k])`, evaluate and return `eval(t_k)` immediately! Otherwise store lazy `VSys(A_v, m, [(pv[k], raw_t_k)], val_env, ienv, env_levels, fid)` WITHOUT eagerly evaluating branch bodies.

---

## 5. CHM Cubical Core: `Path`, `transp`, `hcomp`, `Glue` (Univalence) & Swan `IdF ≃ Path`

### 5.1 Heterogeneous `Path` / `plam` / `papp` (`R-B-PATH-*`)

- **`R-B-PATH-FORM` (`OP_PATH(A_line, a0, a1)`):**
  1. Require `ictx_len < 32` (`ERR INFER 612`). Extend `ienv` with fresh atom `IAtom(ictx_len)` (`ictx_len' = ictx_len + 1`).
  2. Check `A_line : Sort(F, u)` under `ienv'` (**STRICT `F`**, else `ERR INFER 607`).
  3. Let `A_clo` be the interval closure for `A_line` over `(val_env, ienv, env_levels, fid)`.
  4. Check `a0 ≼ apply_iclo(A_clo, I0)` and `a1 ≼ apply_iclo(A_clo, I1)` (`ERR CONV 701`).
  5. Result: `VSort(F, u)`.
- **`R-B-PLAM` (`OP_PLAM(A_line, body)`):**
  1. Require `ictx_len < 32` (`ERR INFER 612`). Extend `ienv` with fresh `IAtom(ictx_len)`.
  2. Check `A_line : Sort(F, u)` (**STRICT `F`**). Let `A_v = eval(A_line)` under `ienv'`.
  3. Check `body ≼ A_v` under `ienv'` (`ERR CONV 701`).
  4. Let `b_clo` be the interval closure for `body`. Result: `VPath(A_clo, apply_iclo(b_clo, I0), apply_iclo(b_clo, I1))`.
- **`R-B-PAPP` (`OP_PAPP(p, r)`):**
  1. Infer `whnf(infer(p)) == VPath(A_clo, a0, a1)` (`ERR INFER 615` `ERR_INFER_EXPECTED_PATH_OR_GLUE`).
  2. Check `r : I` (`ERR INFER 612`); let `rv = eval_ival(r)`.
  3. Result: `apply_iclo(A_clo, rv)`.
  4. **Exact `do_papp(p, r)` $\beta$-rules:**
     - If `r == I0`: return `a0` (from `p`'s `VPath` type, even on neutral `p`!).
     - If `r == I1`: return `a1` (from `p`'s `VPath` type, even on neutral `p`!).
     - If `whnf(p) == VPLam(b_clo)`: return `apply_iclo(b_clo, r)`.
     - If `whnf(p) == VBuiltInIMBisim(...)`: return `do_im_bisim_at(..., r)`.
     - Otherwise (`VNeutral`): return `VNeutral(apply_iclo(A_clo, r), NPApp(p_neut, r))`.
- **`R-B-PATH-ETA` (in `conv`):**
  - At `w_ty == VPath(A_clo, a0, a1)`: require `ictx_len < 32`, let `i_at = IAtom(ictx_len)`, check `conv(cl, icl + 1, apply_iclo(A_clo, i_at), do_papp(v1, i_at), do_papp(v2, i_at))`.
  - At `w_ty == VSort(_, _)`, `VPath(A1, a10, a11) ≡ VPath(A2, a20, a21)` iff `conv(cl, icl + 1, Sort(F, 0), A1(i_at), A2(i_at)) && conv(cl, icl, A1(I0), a10, a20) && conv(cl, icl, A1(I1), a11, a21)`.

### 5.2 Transport `transp` & Homogeneous Composition `hcomp` (`R-B-TRANSP-*`, `R-B-HCOMP-*`)

Define the derived helper **heterogeneous composition `comp`** and **homogeneous filler `hfill`**:
```text
hfill(A, phi, u, u0, r) :=
  do_hcomp(A, phi \/ (r = 0), (j. [ phi |-> u(r /\ j) | r = 0 |-> u0 ]), u0)

comp(A_line, phi_const, phi_sys, u, u0) :=
  do_hcomp(A_line(1), phi_sys,
    (i. do_transp((j. A_line(i \/ j)), phi_const \/ (i = 1), u(i))),
    do_transp(A_line, phi_const, u0))
```

- **`R-B-TRANSP-TYPE` (`OP_TRANSP(A_line, phi, u0)`):**
  1. Require `ictx_len < 32`. Under `ienv' = ienv ▷ IAtom(ictx_len)`, check `A_line : Sort(F, u)` (**STRICT `F`**, else `ERR INFER 607`). Let `A_clo` be its interval closure.
  2. Under outer `ienv`, check `phi : Face` (`ERR INFER 613`); let `pv = eval_face(phi)`.
  3. **Constancy / Regularity Guard (`R-B-TRANSP-CONST`):** If `!e.under_bot`: for each cube `c ∈ pv`, let `isub = cube_sub(c)` and fresh `i_at = IAtom(ictx_len)`. Require `conv(cl, icl + 1, Sort(F, u), apply_iclo(act_iclo(A_clo, isub), i_at), apply_iclo(act_iclo(A_clo, isub), I0)) == true`, else **REJECT (`ERR CONV 703` `ERR_CONV_BOUNDARY_MISMATCH`)**!
  4. Check `u0 ≼ apply_iclo(A_clo, I0)` (`ERR CONV 701`).
  5. Result: `apply_iclo(A_clo, I1)`.

- **`R-B-HCOMP-TYPE` (`OP_HCOMP(A, phi, u_tube, u0)`):**
  1. Check `A : Sort(F, u)` (**STRICT `F`**, else `ERR INFER 607`). Let `A_v = eval(A)`.
  2. Check `phi : Face` (`ERR INFER 613`); let `pv = eval_face(phi)`.
  3. Require `ictx_len < 32`. Under `with_face(e, pv)` extended with fresh `IAtom(ictx_len)`, check `u_tube ≼ A_v` (`ERR CONV 701`).
  4. Under outer `e`, check `u0 ≼ A_v` (`ERR CONV 701`).
  5. **Cap Agreement Guard (`R-B-HCOMP-CAP`):** If `!e.under_bot`: for each cube `c ∈ pv`, let `isub = cube_sub(c)`; restrict `u_clo_c = act_iclo(u_clo, isub)`, `A_c = act_val(A_v, isub)`, and `u0_c = act_val(eval(u0), isub)` **before** instantiating the tube at `I0`, and require `conv(cl, icl, A_c, apply_iclo(u_clo_c, I0), u0_c) == true`, else **REJECT (`ERR CONV 703` `ERR_CONV_BOUNDARY_MISMATCH`)**! (Note: calling `apply_iclo(u_clo, I0)` prior to restricting under each cube `c` is forbidden because `u_tube` is only well-typed under `with_face(e, pv)`.)
  6. Result: `A_v`.

- **Exact `do_transp(A_clo, phi, u0)` Computation Table (`R-B-TRANSP-COMP`):**
  1. **Regularity:** If `face_is_top(phi)`: return **`u0`** immediately!
  2. Inspect head of `A_i = whnf(apply_iclo(A_clo, IAtom(ictx_len)))`:
     - **Constant Bases (`VSort(F, _)`, `VEmpty`, `VUnit`, `VBool`, `VNat`, `VWord64`, `VWordSlice`, `VVMState`):** return **`u0`**!
     - **`VPi(D, C)`:** return closure `λ (x1 : D(1)). do_transp((i. C(i, x(i))), phi, apply_val(u0, x(0)))` where `x(i) = do_transp((j. D(i \/ ~j)), phi \/ (i = 1), x1)`.
     - **`VSigma(D, C)`:** let `a_fill(i) = do_transp((j. D(i /\ j)), phi \/ (i = 0), do_fst(u0))`; return `VPair(a_fill(1), do_transp((i. C(i, a_fill(i))), phi, do_snd(u0)))`.
     - **`VLift(u, v, B)`:** return `VLiftIntro(u, v, B(1), do_transp((i. B(i)), phi, do_lower(u0)))`.
     - **`VPath(B_line, b0, b1)`:** return `VPLam` over `j`: `comp((i. B_line(i, j)), phi, phi \/ (j=0) \/ (j=1), (i. [phi |-> papp(u0, j) | j=0 |-> b0(i) | j=1 |-> b1(i)]), papp(u0, j))`.
     - **`VGlue(B, psi, T, e)`:** exact CCHM §6.2 Glue transport (see §5.3 below).
     - **`VIdF(B, a, b)`:** exact Swan-box transport (see §5.4 below).
     - **`VIW(W, idx)` (stage `F`):** on `VSup(a0, cf0, ci0)` transport `a0`, `cf0`, `ci0` along `W(i)` (exact `a_fill`); on `VHComp(IW, psi, u, b0)` commute `do_hcomp(IW(1), psi, j. transp(u j), transp(b0))`; on neutral return `NTransp`.
     - **`VPushout` / `VSetQuot` / `VPropTrunc`:** exact HIT transport rules (see §6.1–§6.3).
     - **`VIM`:** return lazy `VTranspIM(A_clo, phi, u0)` (unfolds only under `im_head`/`im_tail`, §6.4).
     - **Neutral type family `A_i`:** return `VNeutral(apply_iclo(A_clo, I1), NTransp(A_clo, phi, u0))`.

- **Exact `do_hcomp(A_v, phi, u_clo, u0)` Computation Table (`R-B-HCOMP-COMP`):**
  1. **Face Top:** If `face_is_top(phi)`: return **`apply_iclo(u_clo, I1)`** immediately!
  2. Inspect `wA = whnf(A_v)`:
     - **`VUnit`:** return **`VTT`**.
     - **Discrete Flat Bases (`VEmpty`, `VBool`, `VNat`, `VWord64`, `VWordSlice`, `VVMState`):**
       - If `face_is_bot(phi)`: return **`u0`** (guarantees full canonicity at `ictx_len == 0` and definitional Univalence transport on `Bool`/`Nat`!).
       - Otherwise: return canonical `VHComp(wA, phi, u_clo, u0)` (eliminators stay neutral on `VHComp` of discrete flat bases and re-fire via `act_val` when `phi` becomes `Top` or `Bot`, guaranteeing 100% confluence!).
     - **`VPi(D, C)`:** return closure `λ (x : D). do_hcomp(C(x), phi, (i. apply_val(u_clo(i), x)), apply_val(u0, x))`.
     - **`VSigma(D, C)`:** let `a_fill(i) = hfill(D, phi, (j. do_fst(u_clo(j))), do_fst(u0), i)`; return `VPair(a_fill(1), comp((i. C(a_fill(i))), FBot, phi, (i. do_snd(u_clo(i))), do_snd(u0)))`.
     - **`VLift(u, v, B)`:** return `VLiftIntro(u, v, B, do_hcomp(B, phi, (i. do_lower(u_clo(i))), do_lower(u0)))`.
     - **`VPath(B_line, b0, b1)`:** return `VPLam` over `j`: `do_hcomp(B_line(j), phi \/ (j=0) \/ (j=1), (i. [phi |-> papp(u_clo(i), j) | j=0 |-> b0 | j=1 |-> b1]), papp(u0, j))`.
     - **`VSort(F, u)`:** reduce to **`do_glue_ty(u0, phi, u_clo(1), line_to_equiv(j. u_clo(~j)))`**, where `line_to_equiv(B) := do_transp((k. Equiv(B(0), B(k))), FBot, idEquiv(B(0)))` (§5.3)!
     - **`VGlue(B, psi, T, e)`:** exact CCHM Glue `hcomp` (§5.3).
     - **`VIdF(B, a, b)`:** exact Swan-box `hcomp` (§5.4).
     - **`VIW` (stage `F`), `VPushout`, `VSetQuot`, `VPropTrunc`, `VIM`, or `VNeutral`:** return canonical `VHComp(wA, phi, u_clo, u0)`.

### 5.3 `Equiv`, `Glue`, `glue`, `unglue` & Univalence (`R-B-GLUE-*`)

Canonical fibrant equivalence type (same universe `Sort(F, u)` as `T, A : Sort(F, u)`):
```text
isContr(X)        := Sigma (c : X), Pi (x : X), Path (_. X) c x
Fiber(T, A, f, a) := Sigma (t : T), Path (_. A) (f t) a
isEquiv(T, A, f)  := Pi (a : A), isContr (Fiber(T, A, f, a))
Equiv(T, A)       := Sigma (f : T -> A), isEquiv(T, A, f)
```
Canonical `idEquiv(X) : Equiv(X, X)` (zero `transp`/`hcomp`, pure `plam`/`papp`/`imax`/`irev`):
```text
idEquiv(X) := ( (lam x:X. x),
                (lam a:X. ((a, plam (_. X) (_. a)),
                           lam fib:(Fiber X X id a).
                             plam (r. Fiber X X id a)
                               (r. (papp (snd fib) (~r),
                                    plam (k. X) (k. papp (snd fib) (~r \/ k)))))) )
```

- **`R-B-GLUE-FORM` (`OP_GLUE(A, phi, T, e)`):**
  1. Check `A : Sort(F, u_A)` (STRICT `F`, `ERR INFER 602`/`607`). Let `A_v = eval(A)`.
  2. Check `phi : Face` (`ERR INFER 613`); let `pv = eval_face(phi)`.
  3. Under `with_face(e, pv)`:
     - Check `T : Sort(F, u_T)` (STRICT `F`, `ERR INFER 602`/`607`).
     - Require `level_eq(u_A, u_T)` (else **`ERR INFER 620` `ERR_INFER_GLUE_LEVEL_MISMATCH`**).
     - Check `e ≼ Equiv(eval(T), A_v)` (`ERR CONV 701`).
  4. Result: `VSort(F, u_A)`.
  5. **Boundary reduction (`do_glue_ty`):** If `face_is_top(pv)`: return `eval(T)`! Else store lazy `VGlue(A_v, pv, clo(T), clo(e))`.
- **`R-B-GLUE-INTRO` (`OP_GLUE_INTRO(A, phi, T, e, t, a)`):**
  1. Check `Glue(A, phi, T, e)` as in `R-B-GLUE-FORM`.
  2. Under `with_face(e, pv)`: check `t ≼ eval(T)` (`ERR CONV 701`).
  3. Under outer `e`: check `a ≼ A_v` (`ERR CONV 701`).
  4. **Boundary agreement (`R-B-GLUE-BOUNDARY`):** Under `with_face(e, pv)`, check `conv(A_v, apply_val(do_fst(eval(e)), eval(t)), eval(a)) == true`, else **REJECT (`ERR CONV 703` `ERR_CONV_BOUNDARY_MISMATCH`)**!
  5. Result: `do_glue_ty(A_v, pv, clo(T), clo(e))`.
  6. **Boundary reduction (`do_glue_intro`):** If `face_is_top(pv)`: return `eval(t)`! Else return `VGlueIntro(A_v, pv, clo(T), clo(e), clo(t), eval(a))`.
- **`R-B-UNGLUE` (`OP_UNGLUE(g)`):**
  1. Infer `whnf(infer(g)) == VGlue(A_v, pv, T_clo, e_clo)` (`ERR INFER 615`). Result: `A_v`.
  2. **$\beta$-rules (`do_unglue`):**
     - On `VGlueIntro(_, _, _, _, _, a)`: return `a`.
     - If `face_is_top(pv)`: return `apply_val(do_fst(force(e_clo)), g)`.
     - Otherwise: return `VNeutral(A_v, NUnglue(g_neut, pv, e_clo))`.
- **`R-B-GLUE-ETA` (in `conv`):** At `w_ty == VGlue(A_v, pv, T_clo, e_clo)`: `g1 ≡ g2` iff `conv(A_v, do_unglue(g1), do_unglue(g2))` AND `conv_under_face(pv, force(T_clo), g1, g2)`.
- **`R-B-GLUE-TRANSP` (`do_transp` on `i. VGlue(A(i), phi(i), T(i), e(i))` with face `psi` and base `u0`):**
  1. If `face_is_top(psi)`: return `u0`.
  2. Let `phi_all = face_forall_dim(phi(i), i_lvl)`. If `face_is_top(phi_all)`: return `do_transp((i. T(i)), psi, u0)`.
  3. Let `a0 = do_unglue(u0) : A(0)`, `a1 = do_transp((i. A(i)), psi, a0) : A(1)`.
  4. Under `phi_all`: let `t1' = do_transp((i. T(i)), psi, u0)` and `pres(j) = do_transp((k. A(j \/ k)), psi \/ (j=1), fst(e(j)) (do_transp((k. T(j /\ k)), psi \/ (j=0), u0)))`.
  5. Let `a1' = do_hcomp(A(1), psi \/ phi_all, (j. [psi |-> a0 | phi_all |-> pres(j)]), a1) : A(1)`.
  6. Under `phi(1)`: let `cf = apply_val(do_snd(e(1)), a1')` (`center = fst(cf)`, `contr = snd(cf)`). Under `psi \/ phi_all`, let `bfib = [psi |-> (u0, plam _. a0) | phi_all |-> (t1', plam _. fst(e(1)) t1')]`. Compute `(t1, alpha) = do_hcomp(Fiber(T(1), A(1), fst(e(1)), a1'), psi \/ phi_all, (j. papp (contr bfib) j), center)`.
  7. Compute `a1'' = do_hcomp(A(1), phi(1) \/ psi, (j. [phi(1) |-> papp alpha (~j) | psi |-> a0]), a1')`.
  8. Return `do_glue_intro(A(1), phi(1), T(1), e(1), t1, a1'')`.
- **`R-B-GLUE-HCOMP` (`do_hcomp` on `VGlue(A, phi, T, e)` with face `psi`, tube `u`, cap `u0`):**
  1. If `face_is_top(psi)`: return `u(1)`.
  2. Under `phi`: `t1 = do_hcomp(T, psi, u, u0)` and `t_fill(j) = hfill(T, psi, u, u0, j)`.
  3. Compute `a1 = do_hcomp(A, phi \/ psi, (j. [phi |-> fst(e) (t_fill(j)) | psi |-> do_unglue(u(j))]), do_unglue(u0))`.
  4. Return `do_glue_intro(A, phi, T, e, t1, a1)`.

### 5.4 Swan-Boxed `IdF ≃ Path` (`R-B-SWAN-*`)

Preserves ALL Module-A `OP_IDF` (`0x28`), `OP_REFL_F` (`0x29`), and `OP_J_F` (`0x2A`) opcodes AND strict `J _ f(A, a, P, d, a, reflF A a) --> d`!
- **`R-B-SWAN-BOX` (`OP_IDF_BOX(A, a, b, phi, p)`):**
  1. Check `A : Sort(F, u)` (STRICT `F`, `ERR INFER 607`), `a ≼ A`, `b ≼ A`, `phi : Face` (`ERR INFER 613`), `p ≼ VPath((_. A), a, b)` (`ERR CONV 701`).
  2. **Constancy Check (`R-B-SWAN-CONST`):** Under `with_face(e, phi)` with fresh `i_at = IAtom(ictx_len)`, require `conv(A, do_papp(p, i_at), a) == true`, else **REJECT (`ERR CONV 703` `ERR_CONV_BOUNDARY_MISMATCH`)**!
  3. Result: `VIdF(A, a, b)`.
  4. **Normalization (`do_id_box`):** If `face_is_top(phi)`: return **`VReflF(A, a)`**! Else return `VIdBox(A, a, b, phi, p)`.
- **`R-B-SWAN-UNBOX` (`OP_IDF_UNBOX(q)`):**
  1. Infer `whnf(infer(q)) == VIdF(A, a, b)` (`ERR INFER 615`). Result: `VPath((_. A), a, b)`.
  2. **$\beta$-rules (`do_id_unbox`):**
     - `do_id_unbox(VReflF(A, a)) --> VPLam((_. a))` (`reflPath`).
     - `do_id_unbox(VIdBox(_, _, _, _, p)) --> p`.
     - Otherwise: `VNeutral(VPath((_. A), a, b), NIdUnbox(q_neut))`.
- **`R-B-SWAN-J-BETA` (Extension of Module-A `do_j_f` on `VIdBox`):**
  - On `VReflF(_, _)`: return `d` (100% unchanged Module-A strict `R-IDF-BETA`!).
  - On `VIdBox(A, a, y, phi, p)`: let `q_fill(i) = do_id_box(A, a, do_papp(p, i), phi \/ (i = 0), plam (k. do_papp(p, i /\ k)))`; return **`do_transp((i. app2(P, do_papp(p, i), q_fill(i))), phi, d)`**!
- **`R-B-SWAN-TRANSP` & `R-B-SWAN-HCOMP`:**
  - `do_transp((i. VIdF(A(i), a(i), b(i))), phi, q0)`: if `face_is_top(phi)` return `q0`; if `q0` is `VReflF` (`psi0 = FTop, p0 = reflPath`) or `VIdBox(_, _, _, psi0, p0)`, return `do_id_box(A(1), a(1), b(1), face_and(phi, psi0), do_transp((i. VPath((_. A(i)), a(i), b(i))), phi, p0))`; else `NTransp`.
  - `do_hcomp(VIdF(A, a, b), phi, u_clo, u0)`: if `face_is_top(phi)` return `u_clo(1)`; if for every cube `c ∈ phi`, `whnf(act(u_clo(1), c))` is `VReflF` (`psi_c = FTop`) or `VIdBox(_, _, _, psi_c, _)`, let `psi_res = \/_{c ∈ phi} (c /\ psi_c)` and return `do_id_box(A, a, b, psi_res, do_hcomp(VPath((_. A), a, b), phi, (i. do_id_unbox(u_clo(i))), do_id_unbox(u0)))`; else canonical `VHComp`.
- **`conv` on `VIdBox`:** `VIdBox(_, _, _, phi1, p1) ≡ VIdBox(_, _, _, phi2, p2)` at `VIdF(A, a, b)` iff `face_eq(phi1, phi2) && conv(VPath((_. A), a, b), p1, p2)`. (`VReflF` vs `VIdBox` is `false`!)

---

## 6. Higher Inductive Types (`Pushout`, `SetQuot`, `PropTrunc`) & Coinductive `IM`

### 6.1 Primitive `Pushout` (`0x98..0x9C`, `R-B-PO-*`)

- **`R-B-PO-FORM` (`OP_PUSHOUT(A, B, C, f, g)`):** `A : Sort(F, u_A)`, `B : Sort(F, u_B)`, `C : Sort(F, u_C)` (ALL STRICT `F`, `ERR INFER 607`), `f ≼ C -> A`, `g ≼ C -> B`. Result: `VSort(F, max(u_A, u_B, u_C))`.
- **`R-B-PO-INTRO`:**
  - `OP_PO_INL(P_ty, a)`: `P_ty : Sort(F, _)` with `whnf(eval(P_ty)) == VPushout(A, B, C, f, g)` (`ERR INFER 616`), `a ≼ A`. Result: `VPushout(...)`.
  - `OP_PO_INR(P_ty, b)`: `b ≼ B`. Result: `VPushout(...)`.
  - `OP_PO_PUSH(P_ty, c, r)`: `c ≼ C`, `r : I` (`ERR INFER 612`). **Boundary $\beta$ (`do_po_push`):** `r == I0 --> VPoInl(P_ty, apply_val(f, c))`; `r == I1 --> VPoInr(P_ty, apply_val(g, c))`; else `VPoPush(P_ty, c, r)`.
- **`R-B-PO-REC` (`OP_PO_REC(P, fl, fr, fp, x)`):**
  1. Infer `whnf(infer(x)) == VPushout(A, B, C, f, g)` (`ERR INFER 616`).
  2. Motive `P : Pushout(A, B, C, f, g) -> Sort(F, w)` (**STRICT `F`**, else `ERR INFER 607`).
  3. `fl ≼ Π (a : A), P (inl a)`, `fr ≼ Π (b : B), P (inr b)`.
  4. **`fp ≼ Π (c : C), Path (i. P (push c i)) (fl (f c)) (fr (g c))`** (`ERR CONV 701`).
  5. Result: `apply_val(P, eval(x))`.
  6. **$\beta$-rules (`do_po_rec`):**
     - `VPoInl(_, a) --> apply_val(fl, a)`.
     - `VPoInr(_, b) --> apply_val(fr, b)`.
     - `VPoPush(_, c, r) --> do_papp(apply_val(fp, c), r)`.
     - `VHComp(VPushout, phi, u, u0) --> comp((i. apply_val(P, hfill(Pushout, phi, u, u0, i))), FBot, phi, (i. do_po_rec(P, fl, fr, fp, u(i))), do_po_rec(P, fl, fr, fp, u0))`.
- **`R-B-PO-TRANSP`:** On `VPoInl(_, a0)`: `VPoInl(P1, transp A phi a0)`; on `VPoInr(_, b0)`: `VPoInr(P1, transp B phi b0)`; on `VPoPush(_, c0, r)`: let `c_f(i) = transp (j. C(i/\j)) (phi\/i=0) c0`, `a_f(i) = transp (j. A(i\/j)) (phi\/i=1) (f(i) (c_f i))`, `b_f(i) = transp (j. B(i\/j)) (phi\/i=1) (g(i) (c_f i))`, return `do_hcomp(P1, phi \/ (r=0) \/ (r=1), (j. [phi |-> push c0 r | r=0 |-> inl (a_f(~j)) | r=1 |-> inr (b_f(~j))]), do_po_push(P1, c_f(1), r))`; on `VHComp`: commute `do_hcomp` + `do_transp`.

### 6.2 Primitive `SetQuot` (`0xA0..0xA4`, `R-B-SQ-*`)

Define canonical fibrant predicates:
```text
isProp(X) := Pi (x : X), Pi (y : X), Path (_. X) x y
isSet(X)  := Pi (x : X), Pi (y : X), Pi (p : Path (_. X) x y), Pi (q : Path (_. X) x y),
               Path (_. Path (_. X) x y) p q
```
- **`R-B-SQ-FORM` (`OP_SETQUOT(A, R)`):** `A : Sort(F, u_A)`, `R : A -> A -> Sort(F, u_R)` (ALL STRICT `F`, `ERR INFER 607`). Result: `VSort(F, max(u_A, u_R))`.
- **`R-B-SQ-INTRO`:**
  - `OP_QMK(Q_ty, a)`: `whnf(eval(Q_ty)) == VSetQuot(A, R)` (`ERR INFER 617`), `a ≼ A`.
  - `OP_QEQ(Q_ty, a, b, rel, r)`: `a ≼ A`, `b ≼ A`, `rel ≼ R a b`, `r : I` (`ERR INFER 612`). **Boundary $\beta$:** `r == I0 --> qmk a`; `r == I1 --> qmk b`.
  - `OP_QTRUNC(Q_ty, x, y, p, q, r, s)`: `x, y ≼ Q_ty`, `p, q ≼ Path (_. Q_ty) x y`, `r, s : I`. **4-Boundary $\beta$:** `r == I0 --> do_papp(p, s)`; `r == I1 --> do_papp(q, s)`; `s == I0 --> x`; `s == I1 --> y`.
- **`R-B-SQ-REC` (`OP_SETQUOT_REC(P, is_set_P, f, feq, x)`):**
  1. Infer `whnf(infer(x)) == VSetQuot(A, R)` (`ERR INFER 617`).
  2. Motive `P : SetQuot(A, R) -> Sort(F, w)` (**STRICT `F`**, else `ERR INFER 607`).
  3. **`is_set_P ≼ Π (q : SetQuot A R), isSet (P q)`** (`ERR CONV 701`).
  4. `f ≼ Π (a : A), P (qmk a)`.
  5. **`feq ≼ Π (a : A), Π (b : A), Π (rel : R a b), Path (i. P (qeq a b rel i)) (f a) (f b)`** (`ERR CONV 701`).
  6. Result: `apply_val(P, eval(x))`.
  7. **$\beta$-rules (`do_setquot_rec`):**
     - `VQMk(_, a) --> apply_val(f, a)`.
     - `VQEq(_, a, b, rel, r) --> do_papp(app3(feq, a, b, rel), r)`.
     - `VQTrunc(_, x, y, p, q, r, s)`: let `sq(r', s') = do_qtrunc(Q, x, y, p, q, r', s')`, `C(r', s') = P(sq(r', s'))`, `pfwd(r', s', t, v) = transp (k. C(r', s' \/ (t /\ k))) (s'=1 \/ t=0) v`, `fwd(r', s', v) = pfwd(r', s', 1, v)`, `u0(s') = fwd(0, s', rec(p@s'))`, `u1(s') = fwd(1, s', rec(q@s'))`, `ubot(r') = fwd(r', 0, rec x)`, `u1_adj(s') = hcomp (P y) (s'=0 \/ s'=1) (t. [s'=0 |-> ubot(~t) | s'=1 |-> rec y]) (u1 s')`, `S0(r', s') = papp (papp (is_set_P y (u0 0) (rec y) u0 u1_adj) r') s'`, `S1(r', s') = hcomp (P y) (r'=0 \/ r'=1 \/ s'=0 \/ s'=1) (t. [r'=0 |-> u0 s' | r'=1 |-> hfill_u1_adj(s', ~t) | s'=0 |-> ubot(r' /\ t) | s'=1 |-> rec y]) (S0(r', s'))`; return **`comp((k. C(r, s \/ ~k)), FBot, (r=0 \/ r=1 \/ s=0 \/ s=1), (k. [r=0 |-> pfwd(0, s, ~k, rec(p@s)) | r=1 |-> pfwd(1, s, ~k, rec(q@s)) | s=0 |-> pfwd(r, 0, ~k, rec x) | s=1 |-> rec y]), S1(r, s))`**.
     - `VHComp(VSetQuot, phi, u, u0)`: `comp((i. P(hfill ... i)), FBot, phi, (i. rec(u i)), rec u0)`.
- **`R-B-SQ-TRANSP`:** On `VQMk`: `qmk (transp A phi a0)`; on `VQEq(a0, b0, rel0, r)`: `qeq (a_f 1) (b_f 1) (transp (i. R(i) (a_f i) (b_f i)) phi rel0) r`; on `VQTrunc(x, y, p, q, r, s)`: `qtrunc (transp Q phi x) (transp Q phi y) (plam s'. transp Q phi (p@s')) (plam s'. transp Q phi (q@s')) r s`; on `VHComp`: commute `do_hcomp` + `do_transp`.

### 6.3 Primitive `PropTrunc` (`0xA5..0xA8`, `R-B-PT-*`)

- **`R-B-PT-FORM` (`OP_PROPTRUNC(A)`):** `A : Sort(F, u)` (STRICT `F`, `ERR INFER 607`). Result: `VSort(F, u)`.
- **`R-B-PT-INTRO`:**
  - `OP_TMK(T_ty, a)`: `whnf(eval(T_ty)) == VPropTrunc(A)` (`ERR INFER 618`), `a ≼ A`.
  - `OP_TSQUASH(T_ty, x, y, r)`: `x, y ≼ T_ty`, `r : I`. **Boundary $\beta$:** `r == I0 --> x`; `r == I1 --> y`.
- **`R-B-PT-REC` (`OP_PROPTRUNC_REC(P, is_prop_P, f, x)`):**
  1. Infer `whnf(infer(x)) == VPropTrunc(A)` (`ERR INFER 618`).
  2. Motive `P : PropTrunc(A) -> Sort(F, w)` (**STRICT `F`**, else `ERR INFER 607`).
  3. **`is_prop_P ≼ Π (t : PropTrunc A), isProp (P t)`** (`ERR CONV 701`).
  4. `f ≼ Π (a : A), P (tmk a)`.
  5. Result: `apply_val(P, eval(x))`.
  6. **$\beta$-rules (`do_proptrunc_rec`):**
     - `VTMk(_, a) --> apply_val(f, a)`.
     - `VTSquash(_, x, y, r)`: let `sq(r') = do_tsquash(T, x, y, r')`, `u0 = transp (k. P(sq k)) FBot (rec x)`, `p_y = is_prop_P y u0 (rec y)`; return **`comp((k. P(sq(r \/ ~k))), FBot, (r=0 \/ r=1), (k. [r=0 |-> transp (j. P(sq(~k /\ j))) (k=1) (rec x) | r=1 |-> rec y]), do_papp(p_y, r))`**.
     - `VHComp(VPropTrunc, phi, u, u0)`: `comp((i. P(hfill ... i)), FBot, phi, (i. rec(u i)), rec u0)`.
- **`R-B-PT-TRANSP`:** On `VTMk`: `tmk (transp A phi a0)`; on `VTSquash(x, y, r)`: `tsquash (transp T phi x) (transp T phi y) r`; on `VHComp`: commute `do_hcomp` + `do_transp`.

### 6.4 Primitive Coinductive `IM` & Guarded `IM.bisim` (`0xA9..0xAD`, `R-B-IM-*`)

- **`R-B-IM-FORM` (`OP_IM(I, A, B, r, idx)`):**
  - `I : Sort(F, u_I)`, `A : I -> Sort(F, u_A)`, `B : Π (i : I), A i -> Sort(F, u_B)` (ALL STRICT `F`, `ERR INFER 607`).
  - `r ≼ Π (i : I), Π (a : A i), B i a -> I`, `idx ≼ I`.
  - **Large-Index Result:** `VSort(F, level_max(u_A, u_B))` (omits `u_I`).
- **`R-B-IM-DEST` (`OP_IM_HEAD(x)`, `OP_IM_TAIL(x)`):**
  - Infer `whnf(infer(x)) == VIM(I, A, B, r, idx)` (`ERR INFER 619`).
  - `OP_IM_HEAD(x)` has type `A idx`.
  - `OP_IM_TAIL(x)` has type `Π (b : B idx (im_head x)), IM(I, A, B, r, r idx (im_head x) b)`.
- **`R-B-IM-COREC` (`OP_IM_COREC(M_ty, S, h_step, t_step, seed)`):**
  - `M_ty : Sort(F, _)` with `whnf(eval(M_ty)) == VIM(I, A, B, r, idx)` (`ERR INFER 619`).
  - `S : I -> Sort(F, u_S)` (STRICT `F`, `ERR INFER 607`).
  - `h_step ≼ Π (i : I), S i -> A i`.
  - `t_step ≼ Π (i : I), Π (s : S i), Π (b : B i (h_step i s)), S (r i (h_step i s) b)`.
  - `seed ≼ S idx`. Result: `VIM(I, A, B, r, idx)`.
  - **Lazy Coinductive $\beta$-rules (NEVER unfolds except under `im_head`/`im_tail`!):**
    - `do_im_head(VIMCorec(im, idx, S, hs, ts, seed)) --> app2(hs, idx, seed)`.
    - `do_im_tail(VIMCorec(im, idx, S, hs, ts, seed)) --> λ (b : B idx (hs idx seed)). VIMCorec(im, r idx (hs idx seed) b, S, hs, ts, app3(ts, idx, seed, b))`.
  - **NO `IM`-$\eta$ in `conv`!**
- **`R-B-IM-BISIM` (`OP_IM_BISIM(M_ty, Rel, bh, bt, x, y, rel_xy)` — Guarded Bisimulation at `axiom_mask = 0x0000`):**
  1. `M_ty : Sort(F, _)` with `whnf(eval(M_ty)) == VIM(I, A, B, r, idx)` (`ERR INFER 619`).
  2. `Rel : Π (i : I), IM i -> IM i -> Sort(F, u_R)` (STRICT `F`, `ERR INFER 607`).
  3. **`bh ≼ Π (i : I), Π (x0 y0 : IM i), Rel i x0 y0 -> Path (_. A i) (im_head x0) (im_head y0)`** (`ERR CONV 701`).
  4. **Guarded Tail Step `bt` (`R-B-IM-GUARD`):**
     ```text
     bt <= Pi (i : I), Pi (x0 y0 : IM i), Pi (rel : Rel i x0 y0), Pi (b0 : B i (im_head x0)),
             let hp        = bh i x0 y0 rel : Path (_. A i) (im_head x0) (im_head y0)
             let b_line(k) = transp (j. B i (papp hp (k /\ j))) (k = 0) b0
             let idx_ln(k) = r i (papp hp k) (b_line k)
             in  Rel (idx_ln 1) (transp (k. IM (idx_ln k)) FBot (im_tail x0 b0))
                                (im_tail y0 (b_line 1))
     ```
     *(Any unguarded `bt` whose codomain does not step strictly through `im_tail x0` and `im_tail y0` fails `check_le` with `ERR CONV 701`!)*
  5. `x ≼ VIM(..., idx)`, `y ≼ VIM(..., idx)`, `rel_xy ≼ Rel idx x y`.
  6. **Result:** `VPath((_. VIM(..., idx)), eval(x), eval(y))`.
  7. **Productive Computation (`do_im_bisim_at`):**
     - `papp(im_bisim ..., I0) --> x`; `papp(im_bisim ..., I1) --> y`; else lazy `VIMBisim(im, idx, Rel, bh, bt, x, y, rel_xy, k)`.
     - `do_im_head(VIMBisim(..., k)) --> do_papp(app4(bh, idx, x, y, rel_xy), k)`.
     - `do_im_tail(VIMBisim(..., k))`: returns closure taking `bk : B idx (papp hp k)`, computing `b0 = transp (l. B idx (papp hp (k /\ ~l))) (k=0) bk`, `bf(j) = transp (l. B idx (papp hp (j /\ l))) (j=0) b0`, `path_bk(t) = transp (l. B idx (papp hp (k /\ (t \/ l)))) (k=0 \/ t=1) (transp (l. B idx (papp hp (k /\ (t \/ ~l)))) (k=0 \/ t=1) bk)`, `idx_ln(j) = r idx (papp hp j) (bf j)`, `q_mid = do_im_bisim_at(im, idx_ln 1, Rel, bh, bt, transp (j. IM (idx_ln j)) FBot (im_tail x b0), im_tail y (bf 1), app5(bt, idx, x, y, rel_xy, b0), k)`, transporting back along `idx_ln` with `k=0 |-> im_tail x bk, k=1 |-> im_tail y (bf 1)` and along `t. path_bk(t)` with `k=0 |-> im_tail x bk, k=1 |-> im_tail y (path_bk t)`! (When `I = Unit`, `B = Unit`, `r = tt`, all transports reduce trivially to `do_im_bisim_at(..., im_tail x tt, im_tail y tt, bt ..., k)`!)
- **`R-B-IM-HCOMP` & `R-B-IM-TRANSP`:**
  - `do_im_head(VHComp(VIM, phi, u, u0)) --> do_hcomp(A idx, phi, (j. do_im_head(u j)), do_im_head(u0))`.
  - `do_im_tail(VHComp(VIM, phi, u, u0))`: `h_fill(j) = hfill(A idx, phi, (l. im_head(u l)), im_head u0, j)`, `λ (b1 : B idx (h_fill 1)). comp((j. IM(r idx (h_fill j) (b_fill j))), FBot, phi, (j. im_tail(u j) (b_fill j)), im_tail u0 (b_fill 0))` where `b_fill(j) = transp (l. B idx (h_fill(j \/ ~l))) (j=1) b1`.
  - `do_im_head(VTranspIM(im_iclo, phi, x0)) --> do_transp((i. A(i) (idx i)), phi, do_im_head(x0))`.
  - `do_im_tail(VTranspIM(im_iclo, phi, x0))`: transports `b1` backward along `B(i) (idx i) (h_fill i)` and returns lazy `VTranspIM` over `im_tail x0 b0`.

---

## 7. Complete Module-B `conv`, `conv_neutral` & `SilVM-0` `ictx_len == 0` Lock

### 7.1 `conv` & `conv_neutral` Extensions (`R-B-CONV`, `R-B-CONV-NEUTRAL`)

- **New $\eta$-types in `conv`:** `VPath` (§5.1) and `VGlue` (§5.3). (NO $\eta$ on `VIdF`, `VPushout`, `VSetQuot`, `VPropTrunc`, `VIM`, `VIW`!)
- **Structural values in `conv`:**
  - `VPath`: compare `A_line(i_at)`, `a0`, `a1` (§5.1).
  - `VGlue`: compare `face_eq(phi1, phi2)`, `A1 ≡ A2`, and under `phi1`: `T1 ≡ T2` and `e1 ≡ e2`.
  - `VIdBox`: compare `face_eq(phi1, phi2)` and `p1 ≡ p2` at `VPath((_. A), a, b)`.
  - `VPushout`: compare `A, B, C, f, g`. `VPoInl`/`VPoInr`/`VPoPush`: compare args (`ival_eq` on `r`).
  - `VSetQuot`: compare `A, R`. `VQMk`/`VQEq`/`VQTrunc`: compare args (`ival_eq` on `r, s`).
  - `VPropTrunc`: compare `A`. `VTMk`/`VTSquash`: compare args (`ival_eq` on `r`).
  - `VIM`: compare `I, A, B, r, idx`. `VIMCorec`: compare `S, h_step, t_step, seed` (NO unfolding!). `VIMBisim`: compare `Rel, bh, bt, x, y, rel_xy, ival_eq(k1, k2)`.
  - `VHComp(ty1, phi1, u1, b1)` vs `VHComp(ty2, phi2, u2, b2)`: `face_eq(phi1, phi2)`, `conv(ty1, b1, b2)`, and under `phi1` with fresh `i_at`: `conv(ty1, u1(i_at), u2(i_at))`.
  - `VTranspIM(im1, phi1, x1)` vs `VTranspIM(im2, phi2, x2)`: `face_eq(phi1, phi2)`, `conv(Sort(F,0), im1(i_at), im2(i_at))`, `conv(im1(I0), x1, x2)`.
  - `VSys`: compare under every overlapping face cube (or identical `m`, `face_eq`, and branches under each `phi_k`).
- **New `conv_neutral` heads:** `NPApp`, `NTransp`, `NUnglue`, `NIdUnbox`, `NPoRec`, `NSetQuotRec`, `NPropTruncRec`, `NIMHead`, `NIMTail` — each checks head match, converts all sub-values/intervals/faces at their dependent types, and returns `Some(result_ty)`.

### 7.2 Strict `SilVM-0` `ictx_len == 0` Lock (`R-B-SILVM-ICTX`)

1. `R-SILVM-STEP-FAST` and `R-SILVM-EXEC-FAST` MUST check **`EvalCtx.ictx_len == 0`** BEFORE touching native execution or `slab_vm_steps`. Whenever `ictx_len > 0`, `do_silvm` MUST stay strictly symbolic (`R-SILVM-EXEC-HALF` + `R-SILVM-STEP-SYM`), charging `0` to `slab_vm_steps` and never touching `closed_vm`.
2. Closed-node `closed_ty` memoization (`R-CLOSED-MEMO`) fires ONLY when `max_free_var[ni] == 0 && max_free_ivar[ni] == 0 && ictx_len == 0 && !under_bot`.
3. `R-VM-SUMMARY` (`compute_vm_summary`) selects ONLY nodes `i` with `max_free_var[i] == 0 && max_free_ivar[i] == 0 && reach_ictx0[i] == 1` evaluated at `ictx_len == 0`. Thus `SilVM-0` expressions appearing solely inside interval binders (`ictx_len > 0`) contribute `0` to `slab_vm_steps` and `0` to `vm_summary`.

---

## 8. Complete Module-B Error Code Table & Budgets

### 8.1 Module-B Error Extensions (Appended to `SLIR-v3.md` §10.3)

All Module-A error codes (`101..106`, `201..208`, `301..311`, `401..408`, `501..515`, `601..610`, `701`, `801..805`) and pipeline precedence (`IO -> HDR -> TLV -> IMPORT -> DAG -> INFER/CONV -> BUDGET`) remain 100% unchanged.

| Exit | Phase | `code_id` | Constant Name | Trigger Condition (`item_idx`, `node_idx`) |
|---:|---|---:|---|---|
| `1` | `TLV` | `312` | `ERR_TLV_LEM_CUBICAL_CONFLICT` | `ItemEntry` has `AX_LEM (0x0001)` alongside `CAP_CUBICAL_I (0x0001)` (`item_idx, 0`). |
| `1` | `IMPORT` | `409` | `ERR_IMP_LEM_CUBICAL_CONFLICT` | `ImportSigEntry` has `AX_LEM (0x0001)` alongside `CAP_CUBICAL_I (0x0001)` (`imp_idx, 0`). |
| `1` | `DAG` | `516` | `ERR_DAG_CAP_REQUIRED` | Module-B opcode (`0x80..0xAD`) in a item with `(item.caps & CAP_CUBICAL_I) == 0` (`item_idx, node_idx`). |
| `1` | `DAG` | `517` | `ERR_DAG_UNBOUND_IVAR` | `OP_IVAR` `dim_idx >= 32` OR free interval variable escapes root (`item_idx, node_idx`). |
| `1` | `INFER` | `611` | `ERR_INFER_INTERVAL_ESCAPE` | Interval `I` or face `Φ` used in a non-interval/non-face type or term slot (`item_idx, node_idx`). |
| `1` | `INFER` | `612` | `ERR_INFER_EXPECTED_INTERVAL` | Non-interval term where interval `I` required, OR `ictx_len > 32` (`item_idx, node_idx`). |
| `1` | `INFER` | `613` | `ERR_INFER_EXPECTED_FACE` | Non-face term where face `Φ` required (`item_idx, node_idx`). |
| `1` | `INFER` | `614` | `ERR_INFER_SYS_COVERAGE` | `OP_SYS` faces fail to cover context (`!under_bot && !face_is_top(∨ phi_k)`) (`item_idx, node_idx`). |
| `1` | `INFER` | `615` | `ERR_INFER_EXPECTED_PATH_OR_GLUE` | Expected `VPath` (`papp`), `VGlue` (`glue`/`unglue`), or `VIdF` (`idUnbox`) (`item_idx, node_idx`). |
| `1` | `INFER` | `616` | `ERR_INFER_EXPECTED_PUSHOUT` | Expected `VPushout` (`inl`, `inr`, `push`, `Pushout.rec`) (`item_idx, node_idx`). |
| `1` | `INFER` | `617` | `ERR_INFER_EXPECTED_SETQUOT` | Expected `VSetQuot` (`qmk`, `qeq`, `qtrunc`, `SetQuot.rec`) (`item_idx, node_idx`). |
| `1` | `INFER` | `618` | `ERR_INFER_EXPECTED_PROPTRUNC` | Expected `VPropTrunc` (`tmk`, `tsquash`, `PropTrunc.rec`) (`item_idx, node_idx`). |
| `1` | `INFER` | `619` | `ERR_INFER_EXPECTED_IM` | Expected `VIM` (`im_head`, `im_tail`, `im_corec`, `im_bisim`) (`item_idx, node_idx`). |
| `1` | `INFER` | `620` | `ERR_INFER_GLUE_LEVEL_MISMATCH` | `Glue(A, phi, T, e)` where `A : Sort(F, u_A)` and `T : Sort(F, u_T)` have `u_A != u_T` (`item_idx, node_idx`). |
| `1` | `CONV` | `702` | `ERR_CONV_SYS_DISAGREE` | Pairwise face-overlap disagreement in `OP_SYS` (`item_idx, node_idx`). |
| `1` | `CONV` | `703` | `ERR_CONV_BOUNDARY_MISMATCH` | `transp` non-constant family on `phi`, `hcomp` cap mismatch on `phi`, `glue` boundary mismatch on `phi`, or `idBox` non-constant path on `phi` (`item_idx, node_idx`). |

### 8.2 Resource Budgets (`R-B-BUDGET`)

All 5 canonical resource caps from `2LTT-SILICON-A.md` §10 remain unchanged (`nbe_steps <= 2^24`, `arena_slots <= 2^22`, `stack_depth <= 4096`, `live_slice_words <= 2^23`, `slab_vm_steps <= 2^30`). Every Module-B `do_*` eliminator, `apply_iclo`, and `act_val` increments `nbe_steps += 1` and `stack_depth += 1 / -1`. Every boxed Module-B semantic value, neutral node, and `ienv` cons-cell increments `arena_slots += 1`. Any `IVal`/`FaceVal` DNF normalization exceeding `64` clauses rejects with `ERR BUDGET 802`.

---

## 9. Concrete `Module A _ {<K}` Consistency Anchor in `Sort(S, K + 1)`

Under Module A (`caps = 0`, `axiom_mask = 0x0000`) and preserved verbatim under Module B, `units/cubical/module_a_consistency.py` constructs a closed, non-vacuous, zero-import `.slab` proof (`axiom_mask = 0x0000`) inside `Sort(S, K + 1)` (instantiated concretely at `K = 1` in `Sort(S, 2)`) that:
1. Defines the strict Setoid / Partial Equivalence Relation (`PER`) semantic universe `SemType : Sort(S, K + 1)` (`Σ (Car : Sort(S, K)), Σ (Rel : Car -> Car -> Sort(S, K)), isPER(Car, Rel)`), interpreting fibrant `Sort(F, 0)` types (`Empty`, `Unit`, `Bool`, `Nat`, `Word64`, `WordSlice`, `VMState`), dependent `Π`/`Σ`, and Paulin–Mohring `IdF` via `EqS` + `K _ s` in `Sort(S, K + 1)`.
2. Constructively proves EVERY Module-A primitive `IdF`/`EqS` law (`WordSlice` 7 laws + `Word64` ALU 18 laws + `w64_bin_rec_step_f/s` + `silvm_exec_step` + `vm_state_eta` + `w64_ext`, 30/30 laws!) inside the Setoid/PER model in `Sort(S, K + 1)` with ZERO undischarged premises.
3. Derives `Model(Empty) -> Empty` constructively inside `Sort(S, K + 1)`, certifying relative consistency of concrete `Module A _ {<K}` (`K < 65534`) against `Sort(S, K + 1)`.
