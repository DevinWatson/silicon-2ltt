import Silicon2LTT.Syntax

/-!
# `Silicon2LTT.SiliconAxioms`: Executable Models & Machine-Checked Proofs of All 30 Primitive Axioms

Constructive, axiom-free Lean 4.36.0 models of `Word64` (`BitVec 64`), `WordSlice`
(bounded `List (BitVec 64)` with `len ≤ 2^21`), `VmState`, and the full 21-opcode
`SilVM-0` ISA (`silvm_step`, `silvm_exec`), together with machine-checked proofs of
ALL 30 primitive silicon axioms `0x53`–`0x70` (`spec/2LTT-SILICON-A.md` §8.5):

- Group A (`0x53`–`0x57`): `OP_AX_W64_BIN_REC_STEP_F`, `OP_AX_W64_BIN_REC_STEP_S`,
  `OP_AX_SILVM_EXEC_STEP`, `OP_AX_VM_STATE_ETA`, `OP_AX_W64_EXT`
- Group B (`0x58`–`0x5E`): all 7 `WordSlice` laws (`LEN_SET`, `GET_SET_EQ`,
  `GET_SET_NE`, `GET_OOB`, `SET_OOB`, `LEN_ZERO`, `GET_ZERO`)
- Group C (`0x5F`–`0x70`): all 18 `Word64` ALU laws (`AND_BIT`, `OR_BIT`, `XOR_BIT`,
  `SHL_BIT`, `SHR_BIT`, `CMOV_SPEC`, `EQ_REFL`, `EQ_SOUND`, `LT_SPEC`, `CLZ_SPEC`,
  `ADD_LO_SPEC`, `ADD_COUT_SPEC`, `SUB_LO_SPEC`, `SUB_BOUT_SPEC`, `MUL_LO_SPEC`,
  `MUL_HI_SPEC`, `CLMUL_LO_SPEC`, `CLMUL_HI_SPEC`)

Purely constructive: zero incomplete proofs, zero custom postulates, zero `Classical.choice`, zero `bv_decide`/`native_decide`.
-/

namespace Silicon2LTT.Silicon

/-! ## 1. `Word64` (`BitVec 64`) and All 18 ALU Operations (`spec/2LTT-SILICON-A.md` §8.2) -/

abbrev Word64 := BitVec 64

def W64_MAX : Word64 := BitVec.allOnes 64

def w64_and (a b : Word64) : Word64 := a &&& b
def w64_or  (a b : Word64) : Word64 := a ||| b
def w64_xor (a b : Word64) : Word64 := a ^^^ b

/-- Guarded left shift (`s >= 64 => 0`, zero UB). -/
def w64_shl (a s : Word64) : Word64 :=
  if s.toNat < 64 then a <<< s.toNat else 0

/-- Guarded logical right shift (`s >= 64 => 0`, zero UB). -/
def w64_shr (a s : Word64) : Word64 :=
  if s.toNat < 64 then a >>> s.toNat else 0

/-- Conditional move: `if cond ≠ 0 then if_nz else if_z`. -/
def w64_cmov (cond if_nz if_z : Word64) : Word64 :=
  if cond = 0 then if_z else if_nz

/-- Unsigned equality predicate. -/
def w64_eq (a b : Word64) : Bool := decide (a = b)

/-- Unsigned strict less-than predicate. -/
def w64_lt (a b : Word64) : Bool := decide (a.toNat < b.toNat)

/-- Bit extraction (`k >= 64 => false`). -/
def w64_bit (a k : Word64) : Bool :=
  if k.toNat < 64 then a.getLsbD k.toNat else false

/-- Unsigned addition low 64 bits (`(a + b + (cin & 1)) mod 2^64`). -/
def w64_add_lo (a b cin : Word64) : Word64 :=
  BitVec.ofNat 64 (a.toNat + b.toNat + cin.toNat % 2)

/-- Exact unsigned addition carry-out (`1` iff `a + b + (cin & 1) ≥ 2^64`). -/
def w64_add_cout (a b cin : Word64) : Word64 :=
  if 2 ^ 64 ≤ a.toNat + b.toNat + cin.toNat % 2 then 1 else 0

/-- Unsigned subtraction low 64 bits (`(a - b - (bin & 1)) mod 2^64`). -/
def w64_sub_lo (a b bin : Word64) : Word64 :=
  a - b - BitVec.ofNat 64 (bin.toNat % 2)

/-- Exact unsigned borrow-out (`1` iff `a < b + (bin & 1)` over ℕ, never wrapping `b + bin`). -/
def w64_sub_bout (a b bin : Word64) : Word64 :=
  if a.toNat < b.toNat + bin.toNat % 2 then 1 else 0

/-- Unsigned 64×64→128 product, low 64 bits. -/
def w64_mul_lo (a b : Word64) : Word64 :=
  BitVec.ofNat 64 (a.toNat * b.toNat)

/-- Unsigned 64×64→128 product, high 64 bits. -/
def w64_mul_hi (a b : Word64) : Word64 :=
  BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64)

/-- Bit length of a natural number (`0 ↦ 0`, `n > 0 ↦ bitLen (n / 2) + 1`). -/
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => bitLen ((n + 1) / 2) + 1
termination_by n => n

/-- Exact count leading zeros (`clz(0) = 64`, `clz(a > 0) = 64 - bitLen(a)`). -/
def w64_clz (a : Word64) : Word64 :=
  BitVec.ofNat 64 (64 - bitLen a.toNat)

/-- Exact 128-bit carry-less product over `GF(2)[x]` defined by binary halving recursion. -/
def clmul128Nat (n : Nat) (b : BitVec 128) : BitVec 128 :=
  if h : n = 0 then 0
  else
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    ((clmul128Nat (n / 2) b) <<< 1) ^^^ (if n % 2 = 1 then b else 0)
termination_by n

/-- Bit-loop definition matching `check/siv3_check.c` lines 916–921 (`XOR_{i<k} bit(a,i) * (b<<i)`). -/
def clmul128Loop (a : Word64) (b : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | k + 1 =>
      let prev := clmul128Loop a b k
      if a.getLsbD k then prev ^^^ (b <<< k) else prev

def clmul128 (a b : Word64) : BitVec 128 :=
  clmul128Nat a.toNat (b.zeroExtend 128)

/-- Carry-less product low 64 bits. -/
def w64_clmul_lo (a b : Word64) : Word64 :=
  (clmul128 a b).truncate 64

/-- Carry-less product high 64 bits. -/
def w64_clmul_hi (a b : Word64) : Word64 :=
  ((clmul128 a b) >>> 64).truncate 64

private theorem shr_one_toNat (a : Word64) : (w64_shr a 1).toNat = a.toNat / 2 := by
  simp [w64_shr, Nat.shiftRight_eq_div_pow]

/-- `w64_bin_rec` (`0x4C`, well-founded binary halving recursion on `g : Word64`). -/
def w64_bin_rec.{u} (P : Word64 → Sort u)
    (base : P 0)
    (step : (x : Word64) → w64_eq x 0 = false → P (w64_shr x 1) → P x)
    (g : Word64) : P g :=
  if h : w64_eq g 0 = true then
    have hg : g = 0 := by
      simp [w64_eq] at h
      exact h
    hg ▸ base
  else
    have hfalse : w64_eq g 0 = false := by
      cases hq : w64_eq g 0
      · rfl
      · exact False.elim (h hq)
    have hgt : 0 < g.toNat := by
      have hne : g ≠ 0 := by
        intro heq
        subst heq
        simp [w64_eq] at hfalse
      have hneNat : g.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
      omega
    have hlt : (w64_shr g 1).toNat < g.toNat := by
      rw [shr_one_toNat]
      exact Nat.div_lt_self hgt (by decide)
    step g hfalse (w64_bin_rec P base step (w64_shr g 1))
termination_by g.toNat

theorem w64_bin_rec_zero.{u} (P : Word64 → Sort u)
    (base : P 0)
    (step : (x : Word64) → w64_eq x 0 = false → P (w64_shr x 1) → P x) :
    w64_bin_rec P base step 0 = base := by
  rw [w64_bin_rec]
  simp [w64_eq]

/-! ### Bit-level & Arithmetic Helper Lemmas -/

private theorem bitLen_pos_eq (n : Nat) (h : n ≠ 0) : bitLen n = bitLen (n / 2) + 1 := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ m => simp [bitLen]

private theorem bitLen_le_of_lt_pow2 : ∀ (k n : Nat), n < 2 ^ k → bitLen n ≤ k
  | 0, n, h => by
      have : n = 0 := by omega
      subst this
      simp [bitLen]
  | k + 1, n, h => by
      by_cases hz : n = 0
      · subst hz; simp [bitLen]
      · rw [bitLen_pos_eq n hz]
        have hd : n / 2 < 2 ^ k := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
          omega
        have ih := bitLen_le_of_lt_pow2 k (n / 2) hd
        omega

private theorem shl_one_toNat (a : Word64) : (w64_shl a 1).toNat = (a.toNat * 2) % 2 ^ 64 := by
  simp [w64_shl, Nat.shiftLeft_eq]

private theorem and_one_toNat (a : Word64) : (w64_and a 1).toNat = a.toNat % 2 := by
  simp [w64_and, BitVec.toNat_and, Nat.and_one_is_mod]

private theorem shr_63_toNat (a : Word64) : (w64_shr a 63).toNat = a.toNat / 2 ^ 63 := by
  simp [w64_shr, Nat.shiftRight_eq_div_pow]

private theorem bit_zero_eq (a : Word64) : w64_bit a 0 = decide (a.toNat % 2 = 1) := by
  have h0 : (0 : Word64).toNat = 0 := rfl
  simp only [w64_bit, h0]
  have hlt : (0 : Nat) < 64 := by decide
  simp only [hlt, ↓reduceIte, BitVec.getLsbD, Nat.testBit_zero]

private theorem clmul128Nat_unfold_ne (n : Nat) (b : BitVec 128) (hn : n ≠ 0) :
    clmul128Nat n b = ((clmul128Nat (n / 2) b) <<< 1) ^^^ (if n % 2 = 1 then b else 0) := by
  rw [clmul128Nat]
  simp [hn]

private theorem clmul128Nat_shiftLeft (n : Nat) :
    ∀ (y : BitVec 128), (clmul128Nat n y) <<< 1 = clmul128Nat n (y <<< 1) := by
  induction n using Nat.strongRecOn with
  | ind n ihn =>
      intro y
      by_cases hn : n = 0
      · subst hn; simp [clmul128Nat]
      · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        rw [clmul128Nat_unfold_ne n y hn, clmul128Nat_unfold_ne n (y <<< 1) hn]
        rw [BitVec.shiftLeft_xor_distrib, ihn (n / 2) hlt y]
        split <;> simp

private theorem bv_eq_of_xor_zero {w : Nat} {x y : BitVec w} (h : x ^^^ y = 0) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor] at h1
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all

private theorem clmul128Nat_eq_loop_aux (b : BitVec 128) (a : Word64) :
    ∀ (m k : Nat), k + m = 64 →
      clmul128Nat (a.toNat / 2 ^ k) (b <<< k) =
      (clmul128Loop a b (k + m)) ^^^ (clmul128Loop a b k) := by
  intro m
  induction m with
  | zero =>
      intro k hk
      have hk64 : k = 64 := by omega
      subst hk64
      have hz : a.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt a.isLt
      rw [hz]
      simp [clmul128Nat]
  | succ m ih =>
      intro k hk
      have hstep : k + (m + 1) = (k + 1) + m := by omega
      have ih1 := ih (k + 1) (by omega)
      have hdiv : a.toNat / 2 ^ k / 2 = a.toNat / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      have hbit : a.getLsbD k = decide (a.toNat / 2 ^ k % 2 = 1) := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        cases h : (a.toNat / 2 ^ k % 2) with
        | zero => decide
        | succ r =>
            have hr : r = 0 := by omega
            subst hr; decide
      have hloop_step : ∀ (x : BitVec 128),
          x ^^^ (clmul128Loop a b (k + 1)) =
          (x ^^^ clmul128Loop a b k) ^^^ (if a.getLsbD k then b <<< k else 0) := by
        intro x
        simp only [clmul128Loop]
        split
        · rw [BitVec.xor_assoc]
        · simp
      by_cases hq : a.toNat / 2 ^ k = 0
      · rw [hq]
        have hq1 : a.toNat / 2 ^ (k + 1) = 0 := by rw [← hdiv, hq]
        have hbit0 : a.getLsbD k = false := by rw [hbit, hq]; rfl
        have h0 : clmul128Nat (a.toNat / 2 ^ (k + 1)) (b <<< (k + 1)) = 0 := by
          rw [hq1]; simp [clmul128Nat]
        rw [h0] at ih1
        have heq : clmul128Loop a b (k + 1 + m) = clmul128Loop a b (k + 1) :=
          bv_eq_of_xor_zero ih1.symm
        rw [hstep, heq]
        simp [clmul128Loop, hbit0, clmul128Nat]
      · rw [clmul128Nat_unfold_ne _ _ hq, hdiv, clmul128Nat_shiftLeft]
        have hshb : (b <<< k) <<< 1 = b <<< (k + 1) := by
          rw [← BitVec.shiftLeft_add]
        rw [hshb, ih1, hstep, hloop_step]
        have hcond : (if a.toNat / 2 ^ k % 2 = 1 then b <<< k else 0) =
                     (if a.getLsbD k then b <<< k else 0) := by
          rw [hbit]
          cases hdec : decide (a.toNat / 2 ^ k % 2 = 1)
          · have : ¬(a.toNat / 2 ^ k % 2 = 1) := by simpa using hdec
            simp [this]
          · have : a.toNat / 2 ^ k % 2 = 1 := by simpa using hdec
            simp [this]
        rw [hcond, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Exact equivalence between binary-halving `clmul128` and the C99 64-iteration bit loop. -/
theorem clmul128_eq_loop (a b : Word64) :
    clmul128 a b = clmul128Loop a (b.zeroExtend 128) 64 := by
  have h := clmul128Nat_eq_loop_aux (b.zeroExtend 128) a 64 0 (by decide)
  simp [clmul128, clmul128Loop] at h ⊢
  exact h

/-! ## 2. `WordSlice` Model (`len ≤ 2^21`, `spec/2LTT-SILICON-A.md` §8.1–§8.2) -/

/-- Exact `WordSlice` model carrying the kernel length invariant `words.length ≤ 2^21`. -/
structure WordSlice : Type where
  words : List Word64
  hlen  : words.length ≤ SLICE_CAP
  deriving DecidableEq

namespace WordSlice

def empty : WordSlice := ⟨[], Nat.zero_le _⟩

def len (s : WordSlice) : Word64 :=
  BitVec.ofNat 64 s.words.length

def get (s : WordSlice) (i : Word64) : Word64 :=
  if h : i.toNat < s.words.length then s.words[i.toNat] else 0

def set (s : WordSlice) (i v : Word64) : WordSlice :=
  if i.toNat < s.words.length then
    ⟨s.words.set i.toNat v, by rw [List.length_set]; exact s.hlen⟩
  else s

def zero (n : Word64) : WordSlice :=
  ⟨List.replicate (min n.toNat SLICE_CAP) 0, by rw [List.length_replicate]; exact Nat.min_le_right _ _⟩

def push (s : WordSlice) (v : Word64) : WordSlice :=
  if _ : s.words.length < SLICE_CAP then
    ⟨s.words ++ [v], by simp; omega⟩
  else s

def concat (s1 s2 : WordSlice) : WordSlice :=
  let takeN := SLICE_CAP - s1.words.length
  ⟨s1.words ++ s2.words.take takeN, by
    have h1 := s1.hlen
    simp [List.length_take]
    omega⟩

def slice (s : WordSlice) (off len : Nat) : WordSlice :=
  ⟨(s.words.drop off).take len, by
    have h1 := s.hlen
    simp [List.length_take, List.length_drop]
    omega⟩

theorem len_toNat (s : WordSlice) : (s.len).toNat = s.words.length := by
  have hcap : SLICE_CAP < 2 ^ 64 := by decide
  have hlt : s.words.length < 2 ^ 64 := Nat.lt_of_le_of_lt s.hlen hcap
  simp [len, Nat.mod_eq_of_lt hlt]

end WordSlice

abbrev slice_len  := WordSlice.len
abbrev slice_get  := WordSlice.get
abbrev slice_set  := WordSlice.set
abbrev slice_zero := WordSlice.zero

/-! ## 3. `VmState` & Exact 21-Opcode `SilVM-0` ISA (`spec/2LTT-SILICON-A.md` §8.3–§8.4) -/

/-- Exact `VMState` record `(pc, status, r0..r15, mem)`. -/
structure VmState : Type where
  pc     : Word64
  status : Word64
  regs   : Fin 16 → Word64
  mem    : WordSlice

def mk_vm_state (pc status : Word64) (regs : Fin 16 → Word64) (mem : WordSlice) : VmState :=
  ⟨pc, status, regs, mem⟩

def vm_pc     (s : VmState) : Word64 := s.pc
def vm_status (s : VmState) : Word64 := s.status
def vm_reg    (k : Fin 16) (s : VmState) : Word64 := s.regs k
def vm_mem    (s : VmState) : WordSlice := s.mem

/-- Register file functional update. -/
def regsUpdate (r : Fin 16 → Word64) (idx : Fin 16) (v : Word64) : Fin 16 → Word64 :=
  fun k => if k = idx then v else r k

/-- Exact unused-bit hex masks for opcodes `0..20` (`spec/2LTT-SILICON-A.md` §8.3, `siv3_check.c` L963). -/
def silvmUnusedMask : Nat → Word64
  | 0  => BitVec.ofNat 64 0x0000003FFFFFFFFF  -- ADD_CARRY
  | 1  => BitVec.ofNat 64 0x0000003FFFFFFFFF  -- SUB_BORROW
  | 2  => BitVec.ofNat 64 0x000003FFFFFFFFFF  -- MUL_WIDE
  | 3  => BitVec.ofNat 64 0x000003FFFFFFFFFF  -- CLMUL_WIDE
  | 4  => BitVec.ofNat 64 0x003C3FFFFFFFFFFF  -- CLZ64
  | 5  => BitVec.ofNat 64 0x003C03FFFFFFFFFF  -- SHL
  | 6  => BitVec.ofNat 64 0x003C03FFFFFFFFFF  -- SHR
  | 7  => BitVec.ofNat 64 0x003C03FFFFFFFFFF  -- AND
  | 8  => BitVec.ofNat 64 0x003C03FFFFFFFFFF  -- OR
  | 9  => BitVec.ofNat 64 0x003C03FFFFFFFFFF  -- XOR
  | 10 => BitVec.ofNat 64 0x003C003FFFFFFFFF  -- CMOV
  | 11 => BitVec.ofNat 64 0x003C03FFFFFFFFFF  -- EQ
  | 12 => BitVec.ofNat 64 0x003C03FFFFFFFFFF  -- LT
  | 13 => BitVec.ofNat 64 0x003C3FFFFFFFFFFF  -- LOAD_IN
  | 14 => BitVec.ofNat 64 0x003C3FFFFFFFFFFF  -- LOAD_MEM
  | 15 => BitVec.ofNat 64 0x03FC03FFFFFFFFFF  -- STORE_MEM
  | 16 => BitVec.ofNat 64 0x003FFFFFFFFFFFFF  -- LEN_IN
  | 17 => BitVec.ofNat 64 0x003FFFFFFFFFFFFF  -- LEN_MEM
  | 18 => BitVec.ofNat 64 0x003FFFC000000000  -- MOVI
  | 19 => BitVec.ofNat 64 0x03FC3FC000000000  -- BR_IF
  | 20 => BitVec.ofNat 64 0x03FFFFFFFFFFFFFF  -- HALT
  | _  => W64_MAX

private def extractReg (w : Word64) (shift : Nat) : Fin 16 :=
  ⟨((w >>> shift) &&& 15).toNat % 16, Nat.mod_lt _ (by decide)⟩

/-- Exact deterministic 1-step `SilVM-0` transition covering all 21 opcodes & all 4 `TRAP(2)` triggers. -/
def silvm_step (prog inp : WordSlice) (st : VmState) : VmState :=
  if st.status ≠ 0 then st
  else
    let pc := st.pc
    if !(w64_lt pc (slice_len prog)) then
      { st with status := 2 }
    else
      let w := slice_get prog pc
      let op := (w >>> 58).toNat
      if op ≥ 21 ∨ (w &&& silvmUnusedMask op) ≠ 0 then
        { st with status := 2 }
      else
        let rd1 := extractReg w 54
        let rd2 := extractReg w 50
        let rs1 := extractReg w 46
        let rs2 := extractReg w 42
        let rs3 := extractReg w 38
        let v1 := st.regs rs1
        let v2 := st.regs rs2
        let v3 := st.regs rs3
        let imm := w &&& BitVec.ofNat 64 0x3FFFFFFFFF
        let pc1 := pc + 1
        match op with
        | 0 =>
            let r1 := regsUpdate st.regs rd1 (w64_add_lo v1 v2 v3)
            let r2 := regsUpdate r1 rd2 (w64_add_cout v1 v2 v3)
            { st with pc := pc1, regs := r2 }
        | 1 =>
            let r1 := regsUpdate st.regs rd1 (w64_sub_lo v1 v2 v3)
            let r2 := regsUpdate r1 rd2 (w64_sub_bout v1 v2 v3)
            { st with pc := pc1, regs := r2 }
        | 2 =>
            let r1 := regsUpdate st.regs rd1 (w64_mul_lo v1 v2)
            let r2 := regsUpdate r1 rd2 (w64_mul_hi v1 v2)
            { st with pc := pc1, regs := r2 }
        | 3 =>
            let r1 := regsUpdate st.regs rd1 (w64_clmul_lo v1 v2)
            let r2 := regsUpdate r1 rd2 (w64_clmul_hi v1 v2)
            { st with pc := pc1, regs := r2 }
        | 4 => { st with pc := pc1, regs := regsUpdate st.regs rd1 (w64_clz v1) }
        | 5 => { st with pc := pc1, regs := regsUpdate st.regs rd1 (w64_shl v1 v2) }
        | 6 => { st with pc := pc1, regs := regsUpdate st.regs rd1 (w64_shr v1 v2) }
        | 7 => { st with pc := pc1, regs := regsUpdate st.regs rd1 (w64_and v1 v2) }
        | 8 => { st with pc := pc1, regs := regsUpdate st.regs rd1 (w64_or v1 v2) }
        | 9 => { st with pc := pc1, regs := regsUpdate st.regs rd1 (w64_xor v1 v2) }
        | 10 => { st with pc := pc1, regs := regsUpdate st.regs rd1 (w64_cmov v1 v2 v3) }
        | 11 =>
            let res := if w64_eq v1 v2 then 1 else 0
            { st with pc := pc1, regs := regsUpdate st.regs rd1 res }
        | 12 =>
            let res := if w64_lt v1 v2 then 1 else 0
            { st with pc := pc1, regs := regsUpdate st.regs rd1 res }
        | 13 =>
            if w64_lt v1 (slice_len inp) then
              { st with pc := pc1, regs := regsUpdate st.regs rd1 (slice_get inp v1) }
            else
              { st with status := 2 }
        | 14 =>
            if w64_lt v1 (slice_len st.mem) then
              { st with pc := pc1, regs := regsUpdate st.regs rd1 (slice_get st.mem v1) }
            else
              { st with status := 2 }
        | 15 =>
            if w64_lt v1 (slice_len st.mem) then
              { st with pc := pc1, mem := slice_set st.mem v1 v2 }
            else
              { st with status := 2 }
        | 16 => { st with pc := pc1, regs := regsUpdate st.regs rd1 (slice_len inp) }
        | 17 => { st with pc := pc1, regs := regsUpdate st.regs rd1 (slice_len st.mem) }
        | 18 => { st with pc := pc1, regs := regsUpdate st.regs rd1 imm }
        | 19 => { st with pc := if v1 ≠ 0 then imm else pc1 }
        | 20 => { st with status := 1 }
        | _ => { st with status := 2 }

/-- Linear `n`-step execution loop. -/
def silvm_exec_nat (prog inp : WordSlice) (st : VmState) : Nat → VmState
  | 0 => st
  | n + 1 => silvm_exec_nat prog inp (silvm_step prog inp st) n

/-- Exact `silvm_exec` bounded by 64-bit unsigned gas. -/
def silvm_exec (prog inp : WordSlice) (st : VmState) (gas : Word64) : VmState :=
  silvm_exec_nat prog inp st gas.toNat

theorem silvm_step_idle (prog inp : WordSlice) (st : VmState) (h : st.status ≠ 0) :
    silvm_step prog inp st = st := by
  have hne : st.status ≠ 0#64 := h
  simp [silvm_step, hne]

theorem silvm_exec_nat_idle (prog inp : WordSlice) (st : VmState) (h : st.status ≠ 0) :
    ∀ n, silvm_exec_nat prog inp st n = st
  | 0 => rfl
  | n + 1 => by
      simp [silvm_exec_nat, silvm_step_idle prog inp st h, silvm_exec_nat_idle prog inp st h n]

theorem silvm_exec_idle (prog inp : WordSlice) (st : VmState) (gas : Word64) (h : st.status ≠ 0) :
    silvm_exec prog inp st gas = st :=
  silvm_exec_nat_idle prog inp st h gas.toNat

theorem silvm_exec_zero (prog inp : WordSlice) (st : VmState) :
    silvm_exec prog inp st 0 = st := rfl

theorem silvm_exec_nat_add (prog inp : WordSlice) :
    ∀ (m n : Nat) (st : VmState),
      silvm_exec_nat prog inp st (m + n) =
      silvm_exec_nat prog inp (silvm_exec_nat prog inp st m) n
  | 0, _, _ => by simp [silvm_exec_nat]
  | m + 1, n, st => by
      rw [Nat.succ_add]
      simp only [silvm_exec_nat]
      exact silvm_exec_nat_add prog inp m n (silvm_step prog inp st)

/-! ## 4. Machine-Checked Proofs of ALL 30 Primitive Silicon Axioms (`0x53`–`0x70`) -/

/-! ### Group A: Binary Gas, `silvm_exec`, `VmState` & Extensionality (`0x53`–`0x57`) -/

/-- `0x53` `OP_AX_W64_BIN_REC_STEP_F` (`R-AX-BINREC-F`): fibrant `w64_bin_rec` step law. -/
theorem OP_AX_W64_BIN_REC_STEP_F.{u} (P : Word64 → Type u)
    (base : P 0)
    (step : (x : Word64) → w64_eq x 0 = false → P (w64_shr x 1) → P x)
    (g : Word64)
    (nz : w64_eq g 0 = false) :
    w64_bin_rec P base step g = step g nz (w64_bin_rec P base step (w64_shr g 1)) := by
  have nz' : w64_eq g 0#64 = false := nz
  rw [w64_bin_rec]
  simp [nz']

/-- `0x54` `OP_AX_W64_BIN_REC_STEP_S` (`R-AX-BINREC-S`): strict/exo `w64_bin_rec` step law. -/
theorem OP_AX_W64_BIN_REC_STEP_S.{u} (P : Word64 → Type u)
    (base : P 0)
    (step : (x : Word64) → w64_eq x 0 = false → P (w64_shr x 1) → P x)
    (g : Word64)
    (nz : w64_eq g 0 = false) :
    w64_bin_rec P base step g = step g nz (w64_bin_rec P base step (w64_shr g 1)) :=
  OP_AX_W64_BIN_REC_STEP_F P base step g nz

/-- `0x55` `OP_AX_SILVM_EXEC_STEP` (`R-AX-SILVM-EXEC`): halving recurrence for `silvm_exec`. -/
theorem OP_AX_SILVM_EXEC_STEP (prog inp : WordSlice) (st : VmState) (g : Word64)
    (_nz : w64_eq g 0 = false) :
    let h := w64_shr g 1
    let s2 := silvm_exec prog inp (silvm_exec prog inp st h) h
    silvm_exec prog inp st g =
      if w64_bit g 0 then silvm_step prog inp s2 else s2 := by
  dsimp only
  simp only [silvm_exec]
  rw [← silvm_exec_nat_add, shr_one_toNat, bit_zero_eq]
  cases hmod : decide (g.toNat % 2 = 1)
  · have hm : g.toNat % 2 = 0 := by
      have : ¬ (g.toNat % 2 = 1) := by simpa using hmod
      omega
    have hsum : g.toNat / 2 + g.toNat / 2 = g.toNat := by omega
    simp [hsum]
  · have hm : g.toNat % 2 = 1 := by simpa using hmod
    have hsum : g.toNat = (g.toNat / 2 + g.toNat / 2) + 1 := by omega
    simp only [↓reduceIte]
    have h1 : silvm_exec_nat prog inp st g.toNat =
              silvm_exec_nat prog inp st ((g.toNat / 2 + g.toNat / 2) + 1) :=
      congrArg (silvm_exec_nat prog inp st) hsum
    rw [h1, silvm_exec_nat_add]
    rfl

/-- `0x56` `OP_AX_VM_STATE_ETA` (`R-AX-VM-ETA`): propositional eta for `VmState`. -/
theorem OP_AX_VM_STATE_ETA (s : VmState) :
    mk_vm_state (vm_pc s) (vm_status s) (fun k => vm_reg k s) (vm_mem s) = s := by
  cases s
  rfl

/-- `0x57` `OP_AX_W64_EXT` (`R-AX-W64-EXT`): 64-bit extensionality. -/
theorem OP_AX_W64_EXT (a b : Word64)
    (h : ∀ k : Word64, w64_lt k 64 = true → w64_bit a k = w64_bit b k) :
    a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let k : Word64 := BitVec.ofNat 64 i
  have hkToNat : k.toNat = i := by
    have hlt64 : i < 2 ^ 64 := Nat.lt_trans hi (by decide)
    simp [k, Nat.mod_eq_of_lt hlt64]
  have hlt : w64_lt k 64 = true := by
    simp [w64_lt, hkToNat, hi]
  have hb := h k hlt
  simpa [w64_bit, hkToNat, hi] using hb

/-! ### Group B: All 7 `WordSlice` Laws (`0x58`–`0x5E`) -/

/-- `0x58` `OP_AX_SLICE_LEN_SET` (`R-AX-SLICE-LEN-SET`). -/
theorem OP_AX_SLICE_LEN_SET (s : WordSlice) (i v : Word64) :
    slice_len (slice_set s i v) = slice_len s := by
  simp only [slice_len, slice_set, WordSlice.len, WordSlice.set]
  split
  · simp
  · rfl

/-- `0x59` `OP_AX_SLICE_GET_SET_EQ` (`R-AX-SLICE-GET-SET-EQ`). -/
theorem OP_AX_SLICE_GET_SET_EQ (s : WordSlice) (i v : Word64)
    (h_lt : w64_lt i (slice_len s) = true) :
    slice_get (slice_set s i v) i = v := by
  have hi : i.toNat < s.words.length := by
    simpa [w64_lt, WordSlice.len_toNat] using h_lt
  simp [slice_get, slice_set, WordSlice.get, WordSlice.set, hi]

/-- `0x5A` `OP_AX_SLICE_GET_SET_NE` (`R-AX-SLICE-GET-SET-NE`). -/
theorem OP_AX_SLICE_GET_SET_NE (s : WordSlice) (i j v : Word64)
    (h_ne : w64_eq i j = false) :
    slice_get (slice_set s i v) j = slice_get s j := by
  have hne : i.toNat ≠ j.toNat := by
    intro heq
    have : i = j := BitVec.eq_of_toNat_eq heq
    subst this
    simp [w64_eq] at h_ne
  simp only [slice_get, slice_set, WordSlice.get, WordSlice.set]
  split
  · split
    · next hj =>
        have hj' : j.toNat < s.words.length := by simpa using hj
        simp [List.getElem_set_ne hne, hj']
    · next hj =>
        have hj' : ¬ (j.toNat < s.words.length) := by simpa using hj
        simp [hj']
  · rfl

/-- `0x5B` `OP_AX_SLICE_GET_OOB` (`R-AX-SLICE-GET-OOB`). -/
theorem OP_AX_SLICE_GET_OOB (s : WordSlice) (i : Word64)
    (h_oob : w64_lt i (slice_len s) = false) :
    slice_get s i = 0 := by
  have hi : ¬ (i.toNat < s.words.length) := by
    simpa [w64_lt, WordSlice.len_toNat] using h_oob
  simp [slice_get, WordSlice.get, hi]

/-- `0x5C` `OP_AX_SLICE_SET_OOB` (`R-AX-SLICE-SET-OOB`). -/
theorem OP_AX_SLICE_SET_OOB (s : WordSlice) (i v : Word64)
    (h_oob : w64_lt i (slice_len s) = false) :
    slice_set s i v = s := by
  have hi : ¬ (i.toNat < s.words.length) := by
    simpa [w64_lt, WordSlice.len_toNat] using h_oob
  simp [slice_set, WordSlice.set, hi]

/-- `0x5D` `OP_AX_SLICE_LEN_ZERO` (`R-AX-SLICE-LEN-ZERO`, explicitly clamped to `2^21`). -/
theorem OP_AX_SLICE_LEN_ZERO (n : Word64) :
    let cap : Word64 := BitVec.ofNat 64 SLICE_CAP
    slice_len (slice_zero n) = if w64_lt n cap then n else cap := by
  dsimp only
  have hcapToNat : (BitVec.ofNat 64 SLICE_CAP).toNat = SLICE_CAP := by decide
  simp only [slice_len, slice_zero, WordSlice.len, WordSlice.zero, List.length_replicate,
    w64_lt, hcapToNat]
  by_cases hlt : n.toNat < SLICE_CAP
  · have hmin : min n.toNat SLICE_CAP = n.toNat := Nat.min_eq_left (Nat.le_of_lt hlt)
    simp only [hlt, decide_true, ↓reduceIte, hmin]
    apply BitVec.eq_of_toNat_eq
    simp
  · have hmin : min n.toNat SLICE_CAP = SLICE_CAP := Nat.min_eq_right (Nat.le_of_not_lt hlt)
    simp [hlt, hmin]

/-- `0x5E` `OP_AX_SLICE_GET_ZERO` (`R-AX-SLICE-GET-ZERO`). -/
theorem OP_AX_SLICE_GET_ZERO (n i : Word64) :
    slice_get (slice_zero n) i = 0 := by
  unfold slice_get slice_zero WordSlice.get WordSlice.zero
  simp

/-! ### Group C: All 18 `Word64` ALU Laws (`0x5F`–`0x70`) -/

/-- `0x5F` `OP_AX_W64_AND_BIT` (`R-AX-ALU-AND`). -/
theorem OP_AX_W64_AND_BIT (a b k : Word64) :
    w64_bit (w64_and a b) k = if w64_bit a k then w64_bit b k else false := by
  simp only [w64_bit, w64_and]
  split
  · rw [BitVec.getLsbD_and]
    cases a.getLsbD k.toNat <;> simp
  · rfl

/-- `0x60` `OP_AX_W64_OR_BIT` (`R-AX-ALU-OR`). -/
theorem OP_AX_W64_OR_BIT (a b k : Word64) :
    w64_bit (w64_or a b) k = if w64_bit a k then true else w64_bit b k := by
  simp only [w64_bit, w64_or]
  split
  · rw [BitVec.getLsbD_or]
    cases a.getLsbD k.toNat <;> simp
  · rfl

/-- `0x61` `OP_AX_W64_XOR_BIT` (`R-AX-ALU-XOR`). -/
theorem OP_AX_W64_XOR_BIT (a b k : Word64) :
    w64_bit (w64_xor a b) k =
      if w64_bit a k then (if w64_bit b k then false else true) else w64_bit b k := by
  simp only [w64_bit, w64_xor]
  split
  · rw [BitVec.getLsbD_xor]
    cases a.getLsbD k.toNat <;> cases b.getLsbD k.toNat <;> rfl
  · rfl

/-- `0x62` `OP_AX_W64_SHL_BIT` (`R-AX-ALU-SHL`). -/
theorem OP_AX_W64_SHL_BIT (a s k : Word64) :
    w64_bit (w64_shl a s) k =
      if w64_lt k 64 then
        if w64_lt k s then false else w64_bit a (w64_sub_lo k s 0)
      else false := by
  have h64 : (64 : Word64).toNat = 64 := rfl
  simp only [w64_bit, w64_shl, w64_lt, h64]
  by_cases hk : k.toNat < 64
  · simp only [hk, decide_true, ↓reduceIte]
    by_cases hks : k.toNat < s.toNat
    · simp only [hks, decide_true, ↓reduceIte]
      split
      · rw [BitVec.getLsbD_shiftLeft]
        simp [hk, hks]
      · simp
    · simp only [hks, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hs : s.toNat < 64 := by omega
      have hsub : (w64_sub_lo k s 0).toNat = k.toNat - s.toNat := by
        simp only [w64_sub_lo]
        have h0 : BitVec.ofNat 64 ((0 : Word64).toNat % 2) = 0#64 := rfl
        rw [h0, BitVec.sub_zero, BitVec.toNat_sub_of_le (Nat.le_of_not_lt hks)]
      have hsubLt : k.toNat - s.toNat < 64 := by omega
      simp only [hs, ↓reduceIte, hsub, hsubLt]
      rw [BitVec.getLsbD_shiftLeft]
      simp [hk, hks]
  · simp [hk]

/-- `0x63` `OP_AX_W64_SHR_BIT` (`R-AX-ALU-SHR`). -/
theorem OP_AX_W64_SHR_BIT (a s k : Word64) :
    w64_bit (w64_shr a s) k =
      if w64_lt k 64 then
        if w64_lt s 64 then w64_bit a (w64_add_lo k s 0) else false
      else false := by
  have h64 : (64 : Word64).toNat = 64 := rfl
  simp only [w64_bit, w64_shr, w64_lt, h64]
  by_cases hk : k.toNat < 64
  · simp only [hk, decide_true, ↓reduceIte]
    by_cases hs : s.toNat < 64
    · simp only [hs, decide_true, ↓reduceIte]
      have hadd : (w64_add_lo k s 0).toNat = k.toNat + s.toNat := by
        have hlt : k.toNat + s.toNat < 2 ^ 64 := by omega
        simp [w64_add_lo, Nat.mod_eq_of_lt hlt]
      rw [hadd, BitVec.getLsbD_ushiftRight]
      by_cases hsum : k.toNat + s.toNat < 64
      · have hsum' : s.toNat + k.toNat < 64 := by omega
        simp [hsum', Nat.add_comm]
      · have hge : 64 ≤ s.toNat + k.toNat := by omega
        simp [hsum, BitVec.getLsbD_of_ge a (s.toNat + k.toNat) hge]
    · simp [hs]
  · simp [hk]

/-- `0x64` `OP_AX_W64_CMOV_SPEC` (`R-AX-ALU-CMOV`). -/
theorem OP_AX_W64_CMOV_SPEC (cond if_nz if_z : Word64) :
    w64_cmov cond if_nz if_z = if w64_eq cond 0 then if_z else if_nz := by
  simp [w64_cmov, w64_eq]

/-- `0x65` `OP_AX_W64_EQ_REFL` (`R-AX-ALU-EQ-REFL`). -/
theorem OP_AX_W64_EQ_REFL (a : Word64) :
    w64_eq a a = true := by
  simp [w64_eq]

/-- `0x66` `OP_AX_W64_EQ_SOUND` (`R-AX-ALU-EQ-SOUND`). -/
theorem OP_AX_W64_EQ_SOUND (a b : Word64) (h_eq : w64_eq a b = true) :
    a = b := by
  simpa [w64_eq] using h_eq

/-- `0x67` `OP_AX_W64_LT_SPEC` (`R-AX-ALU-LT`). -/
theorem OP_AX_W64_LT_SPEC (a b : Word64) :
    let sa := w64_shr a 1
    let sb := w64_shr b 1
    w64_lt a b =
      if w64_lt sa sb then true
      else if w64_eq sa sb then
        if w64_bit a 0 then false else w64_bit b 0
      else false := by
  dsimp only
  have hltShr : w64_lt (w64_shr a 1) (w64_shr b 1) = decide (a.toNat / 2 < b.toNat / 2) := by
    unfold w64_lt
    rw [shr_one_toNat, shr_one_toNat]
  have heqShr : w64_eq (w64_shr a 1) (w64_shr b 1) = decide (a.toNat / 2 = b.toNat / 2) := by
    simp only [w64_eq]
    by_cases h : a.toNat / 2 = b.toNat / 2
    · have hv : w64_shr a 1 = w64_shr b 1 := BitVec.eq_of_toNat_eq (by rw [shr_one_toNat, shr_one_toNat, h])
      rw [decide_eq_true hv, decide_eq_true h]
    · have hv : w64_shr a 1 ≠ w64_shr b 1 := fun he => h (by
        have hnat := congrArg BitVec.toNat he
        rw [shr_one_toNat, shr_one_toNat] at hnat; exact hnat)
      rw [decide_eq_false hv, decide_eq_false h]
  rw [hltShr, heqShr, bit_zero_eq, bit_zero_eq, w64_lt]
  by_cases hlt : a.toNat / 2 < b.toNat / 2
  · have : a.toNat < b.toNat := by omega
    simp [hlt, this]
  · by_cases heq2 : a.toNat / 2 = b.toNat / 2
    · have hltf : decide (a.toNat / 2 < b.toNat / 2) = false := decide_eq_false hlt
      have heqt : decide (a.toNat / 2 = b.toNat / 2) = true := decide_eq_true heq2
      rw [hltf, heqt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases ha0 : a.toNat % 2 = 1 <;> by_cases hb0 : b.toNat % 2 = 1 <;>
        simp [ha0, hb0] <;> omega
    · have hnot : ¬ (a.toNat < b.toNat) := by omega
      simp [hlt, heq2, hnot]

/-- `0x68` `OP_AX_W64_CLZ_SPEC` (`R-AX-ALU-CLZ`). -/
theorem OP_AX_W64_CLZ_SPEC (a : Word64) :
    w64_clz a =
      if w64_eq a 0 then 64
      else w64_sub_lo (w64_clz (w64_shr a 1)) 1 0 := by
  by_cases hz : a = 0
  · subst hz
    simp [w64_clz, w64_eq, bitLen]
  · have hne : w64_eq a 0 = false := decide_eq_false hz
    have hna : a.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, w64_clz, w64_sub_lo]
    rw [shr_one_toNat]
    have h0 : BitVec.ofNat 64 ((0 : Word64).toNat % 2) = 0#64 := rfl
    rw [h0, BitVec.sub_zero]
    have hbl_eq : bitLen a.toNat = bitLen (a.toNat / 2) + 1 := bitLen_pos_eq a.toNat hna
    have hbl_le : bitLen a.toNat ≤ 64 := bitLen_le_of_lt_pow2 64 a.toNat a.isLt
    apply BitVec.eq_of_toNat_eq
    have hle1 : (1 : Word64).toNat ≤ (BitVec.ofNat 64 (64 - bitLen (a.toNat / 2))).toNat := by
      have hlt64 : 64 - bitLen (a.toNat / 2) < 2 ^ 64 := by omega
      simp [Nat.mod_eq_of_lt hlt64]
      omega
    rw [BitVec.toNat_sub_of_le hle1]
    have hltA : 64 - bitLen a.toNat < 2 ^ 64 := by omega
    have hltH : 64 - bitLen (a.toNat / 2) < 2 ^ 64 := by omega
    simp [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltH]
    omega

private theorem and_one_eq_ofNat (a : Word64) :
    w64_and a 1 = BitVec.ofNat 64 (a.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_one_toNat]
  simp; omega

private theorem full_adder_bit_identities (a b cin : Word64) :
    let a0 := w64_and a 1
    let b0 := w64_and b 1
    let c0 := w64_and cin 1
    let xab := w64_xor a0 b0
    let s0 := w64_xor xab c0
    let c1 := w64_or (w64_and a0 b0) (w64_and c0 xab)
    s0.toNat = (a.toNat % 2 + b.toNat % 2 + cin.toNat % 2) % 2 ∧
    c1.toNat = (a.toNat % 2 + b.toNat % 2 + cin.toNat % 2) / 2 := by
  dsimp only
  rw [and_one_eq_ofNat a, and_one_eq_ofNat b, and_one_eq_ofNat cin]
  have ha : a.toNat % 2 = 0 ∨ a.toNat % 2 = 1 := by omega
  have hb : b.toNat % 2 = 0 ∨ b.toNat % 2 = 1 := by omega
  have hc : cin.toNat % 2 = 0 ∨ cin.toNat % 2 = 1 := by omega
  cases ha with
  | inl ha =>
    cases hb with
    | inl hb => cases hc with | inl hc => rw [ha, hb, hc]; decide | inr hc => rw [ha, hb, hc]; decide
    | inr hb => cases hc with | inl hc => rw [ha, hb, hc]; decide | inr hc => rw [ha, hb, hc]; decide
  | inr ha =>
    cases hb with
    | inl hb => cases hc with | inl hc => rw [ha, hb, hc]; decide | inr hc => rw [ha, hb, hc]; decide
    | inr hb => cases hc with | inl hc => rw [ha, hb, hc]; decide | inr hc => rw [ha, hb, hc]; decide

private theorem nat_lor_even_one (m : Nat) : (2 * m) ||| 1 = 2 * m + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
      have h1 : Nat.testBit 1 (j + 1) = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hp : 2 ≤ 2 ^ (j + 1) := by have := @Nat.one_le_two_pow j; rw [Nat.pow_succ]; omega
        have hd : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by omega)
        rw [hd]; rfl
      rw [h1, Bool.or_false]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [Nat.testBit_succ, hdiv]

private theorem or_shl1_bit_toNat (S bit : Word64) (hbit : bit.toNat < 2) :
    (w64_or (w64_shl S 1) bit).toNat = (S.toNat * 2) % 2 ^ 64 + bit.toNat := by
  have hb : bit.toNat = 0 ∨ bit.toNat = 1 := by omega
  cases hb with
  | inl h0 =>
      have hbv : bit = 0#64 := BitVec.eq_of_toNat_eq h0
      subst hbv
      have h0n : (0#64 : Word64).toNat = 0 := rfl
      rw [w64_or, BitVec.or_zero, h0n, Nat.add_zero]
      exact shl_one_toNat S
  | inr h1 =>
      have hbv : bit = 1#64 := BitVec.eq_of_toNat_eq h1
      subst hbv
      simp only [w64_or, BitVec.toNat_or, shl_one_toNat]
      have h1n : (1#64 : Word64).toNat = 1 := rfl
      rw [h1n]
      have hev : (S.toNat * 2) % 2 ^ 64 = 2 * (((S.toNat * 2) % 2 ^ 64) / 2) := by omega
      rw [hev, nat_lor_even_one]

/-- `0x69` `OP_AX_W64_ADD_LO_SPEC` (`R-AX-ALU-ADD-LO`). -/
theorem OP_AX_W64_ADD_LO_SPEC (a b cin : Word64) :
    let a0 := w64_and a 1
    let b0 := w64_and b 1
    let c0 := w64_and cin 1
    let xab := w64_xor a0 b0
    let s0 := w64_xor xab c0
    let c1 := w64_or (w64_and a0 b0) (w64_and c0 xab)
    let S := w64_add_lo (w64_shr a 1) (w64_shr b 1) c1
    w64_add_lo a b cin = w64_or (w64_shl S 1) s0 := by
  intro a0 b0 c0 xab s0 c1 S
  have ⟨hs0, hc1⟩ := full_adder_bit_identities a b cin
  change s0.toNat = _ at hs0
  change c1.toNat = _ at hc1
  have hS_nat : S.toNat = a.toNat / 2 + b.toNat / 2 + c1.toNat := by
    have ha := a.isLt; have hb := b.isLt; have hc1_le : c1.toNat < 2 := by omega
    simp only [S, w64_add_lo, shr_one_toNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hc1_le, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [or_shl1_bit_toNat S s0 (by omega), hS_nat, hs0, hc1]
  simp only [w64_add_lo, BitVec.toNat_ofNat]
  omega

/-- `0x6A` `OP_AX_W64_ADD_COUT_SPEC` (`R-AX-ALU-ADD-COUT`). -/
theorem OP_AX_W64_ADD_COUT_SPEC (a b cin : Word64) :
    let a0 := w64_and a 1
    let b0 := w64_and b 1
    let c0 := w64_and cin 1
    let xab := w64_xor a0 b0
    let c1 := w64_or (w64_and a0 b0) (w64_and c0 xab)
    let S := w64_add_lo (w64_shr a 1) (w64_shr b 1) c1
    w64_add_cout a b cin = w64_shr S 63 := by
  intro a0 b0 c0 xab c1 S
  have ⟨_, hc1⟩ := full_adder_bit_identities a b cin
  change c1.toNat = _ at hc1
  have hS_nat : S.toNat = a.toNat / 2 + b.toNat / 2 + c1.toNat := by
    have ha := a.isLt; have hb := b.isLt; have hc1_le : c1.toNat < 2 := by omega
    simp only [S, w64_add_lo, shr_one_toNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hc1_le, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [shr_63_toNat, hS_nat, hc1]
  simp only [w64_add_cout]
  have ha := a.isLt; have hb := b.isLt
  split <;> simp <;> omega

private theorem nat_xor_pow2_sub_one : ∀ (k x : Nat), x < 2 ^ k → x ^^^ (2 ^ k - 1) = 2 ^ k - 1 - x
  | 0, x, hx => by
      have hx0 : x = 0 := by omega
      rw [hx0]; rfl
  | k + 1, x, hx => by
      have hq : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
      have ih := nat_xor_pow2_sub_one k (x / 2) hq
      have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor]
      cases i with
      | zero =>
          simp only [Nat.testBit_zero, hpow]
          have h1 : (2 * (2 ^ k - 1) + 1) % 2 = 1 := by omega
          have h2 : (2 * (2 ^ k - 1) + 1 - x) % 2 = 1 - x % 2 := by omega
          have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
          cases hr with
          | inl hr => simp [h1, h2, hr]
          | inr hr => simp [h1, h2, hr]
      | succ j =>
          simp only [Nat.testBit_succ, hpow]
          have hd1 : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
          have hd2 : (2 * (2 ^ k - 1) + 1 - x) / 2 = 2 ^ k - 1 - x / 2 := by omega
          rw [hd1, hd2, ← Nat.testBit_xor, ih]

private theorem xor_allOnes_toNat (b : Word64) :
    (w64_xor b W64_MAX).toNat = 2 ^ 64 - 1 - b.toNat := by
  simp only [w64_xor, BitVec.toNat_xor]
  have hm : W64_MAX.toNat = 2 ^ 64 - 1 := rfl
  rw [hm]
  exact nat_xor_pow2_sub_one 64 b.toNat b.isLt

private theorem xor_one_mod2_toNat (bin : Word64) :
    (w64_xor (w64_and bin 1) 1).toNat = 1 - bin.toNat % 2 := by
  rw [and_one_eq_ofNat bin]
  have h : bin.toNat % 2 = 0 ∨ bin.toNat % 2 = 1 := by omega
  cases h with
  | inl h => rw [h]; decide
  | inr h => rw [h]; decide

/-- `0x6B` `OP_AX_W64_SUB_LO_SPEC` (`R-AX-ALU-SUB-LO`). -/
theorem OP_AX_W64_SUB_LO_SPEC (a b bin : Word64) :
    let nb := w64_xor b W64_MAX
    let nc := w64_xor (w64_and bin 1) 1
    w64_sub_lo a b bin = w64_add_lo a nb nc := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  simp only [w64_sub_lo, w64_add_lo, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [xor_allOnes_toNat, xor_one_mod2_toNat]
  have ha := a.isLt; have hb := b.isLt
  omega

/-- `0x6C` `OP_AX_W64_SUB_BOUT_SPEC` (`R-AX-ALU-SUB-BOUT`). -/
theorem OP_AX_W64_SUB_BOUT_SPEC (a b bin : Word64) :
    let nb := w64_xor b W64_MAX
    let nc := w64_xor (w64_and bin 1) 1
    w64_sub_bout a b bin = w64_xor (w64_add_cout a nb nc) 1 := by
  dsimp only
  simp only [w64_sub_bout, w64_add_cout]
  rw [xor_allOnes_toNat, xor_one_mod2_toNat]
  have ha := a.isLt; have hb := b.isLt
  split <;> split <;> first | decide | omega

private theorem cmov_and_one_toNat (a b : Word64) :
    (w64_cmov (w64_and a 1) b 0).toNat = (a.toNat % 2) * b.toNat := by
  rw [and_one_eq_ofNat a]
  have h : a.toNat % 2 = 0 ∨ a.toNat % 2 = 1 := by omega
  cases h with
  | inl h => rw [h]; simp [w64_cmov]
  | inr h => rw [h]; simp [w64_cmov]

private theorem cmov_and_one_eq (a b : Word64) :
    w64_cmov (w64_and a 1) b 0 = if a.toNat % 2 = 1 then b else 0 := by
  rw [and_one_eq_ofNat a]
  have h : a.toNat % 2 = 0 ∨ a.toNat % 2 = 1 := by omega
  cases h with
  | inl h => rw [h]; simp [w64_cmov]
  | inr h => rw [h]; simp [w64_cmov]

/-- `0x6D` `OP_AX_W64_MUL_LO_SPEC` (`R-AX-ALU-MUL-LO`). -/
theorem OP_AX_W64_MUL_LO_SPEC (a b : Word64) :
    let p_lo := w64_mul_lo (w64_shr a 1) b
    let term := w64_cmov (w64_and a 1) b 0
    w64_mul_lo a b =
      if w64_eq a 0 then 0
      else w64_add_lo (w64_shl p_lo 1) term 0 := by
  dsimp only
  by_cases hz : a = 0
  · subst hz; simp [w64_mul_lo, w64_eq]
  · have hne : w64_eq a 0 = false := decide_eq_false hz
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [w64_mul_lo, w64_add_lo, shl_one_toNat, shr_one_toNat, BitVec.toNat_ofNat]
    rw [cmov_and_one_toNat]
    have h0 : (0 : Word64).toNat % 2 = 0 := rfl
    rw [h0, Nat.add_zero]
    have hsplit : a.toNat * b.toNat = (a.toNat / 2 * b.toNat) * 2 + (a.toNat % 2) * b.toNat := by
      have hdiv : a.toNat = (a.toNat / 2) * 2 + a.toNat % 2 := by omega
      calc a.toNat * b.toNat
          = ((a.toNat / 2) * 2 + a.toNat % 2) * b.toNat := by rw [← hdiv]
        _ = (a.toNat / 2 * b.toNat) * 2 + (a.toNat % 2) * b.toNat := by
            rw [Nat.add_mul, Nat.mul_right_comm]
    rw [hsplit]
    simp [Nat.add_mod, Nat.mul_mod]

/-- `0x6E` `OP_AX_W64_MUL_HI_SPEC` (`R-AX-ALU-MUL-HI`). -/
theorem OP_AX_W64_MUL_HI_SPEC (a b : Word64) :
    let ha := w64_shr a 1
    let p_lo := w64_mul_lo ha b
    let p_hi := w64_mul_hi ha b
    let sh := w64_shl p_lo 1
    let term := w64_cmov (w64_and a 1) b 0
    let c_lo := w64_add_cout sh term 0
    w64_mul_hi a b =
      if w64_eq a 0 then 0
      else w64_add_lo (w64_or (w64_shl p_hi 1) (w64_shr p_lo 63)) c_lo 0 := by
  intro ha p_lo p_hi sh term c_lo
  by_cases hz : a = 0
  · subst hz; simp [w64_mul_hi, w64_eq]
  · have hne : w64_eq a 0 = false := decide_eq_false hz
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hha : ha.toNat = a.toNat / 2 := shr_one_toNat a
    have hplo : p_lo.toNat = (a.toNat / 2 * b.toNat) % 2 ^ 64 := by
      simp [p_lo, w64_mul_lo, hha]
    have hphi_lt : (a.toNat / 2 * b.toNat) / 2 ^ 64 < 2 ^ 63 := by
      have haLt : a.toNat / 2 < 2 ^ 63 := by have := a.isLt; omega
      have hbLt : b.toNat < 2 ^ 64 := b.isLt
      have hmul : a.toNat / 2 * b.toNat < 2 ^ 63 * 2 ^ 64 :=
        Nat.mul_lt_mul_of_lt_of_lt haLt hbLt
      by_cases hdiv : (a.toNat / 2 * b.toNat) / 2 ^ 64 < 2 ^ 63
      · exact hdiv
      · exfalso
        have hge : 2 ^ 63 ≤ (a.toNat / 2 * b.toNat) / 2 ^ 64 := Nat.le_of_not_lt hdiv
        have hm2 : 2 ^ 63 * 2 ^ 64 ≤ ((a.toNat / 2 * b.toNat) / 2 ^ 64) * 2 ^ 64 := Nat.mul_le_mul_right _ hge
        have hdm := Nat.div_add_mod (a.toNat / 2 * b.toNat) (2 ^ 64)
        omega
    have hphi : p_hi.toNat = (a.toNat / 2 * b.toNat) / 2 ^ 64 := by
      have hlt64 : (a.toNat / 2 * b.toNat) / 2 ^ 64 < 2 ^ 64 := by omega
      simp [p_hi, w64_mul_hi, hha, Nat.mod_eq_of_lt hlt64]
    have hbitLt2 : (w64_shr p_lo 63).toNat < 2 := by
      rw [shr_63_toNat]; have := p_lo.isLt; omega
    have hor_nat : (w64_or (w64_shl p_hi 1) (w64_shr p_lo 63)).toNat =
        p_hi.toNat * 2 + p_lo.toNat / 2 ^ 63 := by
      rw [or_shl1_bit_toNat p_hi (w64_shr p_lo 63) hbitLt2, shr_63_toNat]
      have h1 : p_hi.toNat * 2 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1]
    have hterm : term.toNat = (a.toNat % 2) * b.toNat := cmov_and_one_toNat a b
    have hclo_nat : c_lo.toNat = ((p_lo.toNat * 2) % 2 ^ 64 + term.toNat) / 2 ^ 64 := by
      simp only [c_lo, w64_add_cout, sh, shl_one_toNat]
      have h0 : (0 : Word64).toNat % 2 = 0 := rfl
      rw [h0, Nat.add_zero]
      have htb : term.toNat < 2 ^ 64 := term.isLt
      split <;> simp <;> omega
    have hsplit : a.toNat * b.toNat =
        2 ^ 64 * (p_hi.toNat * 2 + p_lo.toNat / 2 ^ 63) +
        ((p_lo.toNat * 2) % 2 ^ 64 + term.toNat) := by
      have hdivmod : a.toNat / 2 * b.toNat = p_hi.toNat * 2 ^ 64 + p_lo.toNat := by
        have hdm := Nat.div_add_mod (a.toNat / 2 * b.toNat) (2 ^ 64)
        rw [hphi, hplo]; omega
      have ha_eq : a.toNat = (a.toNat / 2) * 2 + a.toNat % 2 := by omega
      have h1 : a.toNat * b.toNat = (a.toNat / 2 * b.toNat) * 2 + term.toNat := by
        rw [hterm]
        calc a.toNat * b.toNat
            = ((a.toNat / 2) * 2 + a.toNat % 2) * b.toNat := by rw [← ha_eq]
          _ = (a.toNat / 2 * b.toNat) * 2 + (a.toNat % 2) * b.toNat := by
              rw [Nat.add_mul, Nat.mul_right_comm]
      have h2 : p_lo.toNat * 2 = (p_lo.toNat / 2 ^ 63) * 2 ^ 64 + (p_lo.toNat * 2) % 2 ^ 64 := by
        have := p_lo.isLt; omega
      rw [h1, hdivmod, Nat.add_mul, Nat.mul_right_comm, h2]
      omega
    have hdiv_eq : (a.toNat * b.toNat) / 2 ^ 64 =
        (p_hi.toNat * 2 + p_lo.toNat / 2 ^ 63) + c_lo.toNat := by
      rw [hsplit, hclo_nat]
      exact Nat.mul_add_div (by decide) _ _
    apply BitVec.eq_of_toNat_eq
    simp only [w64_mul_hi, w64_add_lo, BitVec.toNat_ofNat]
    have h0 : (0 : Word64).toNat % 2 = 0 := rfl
    rw [h0, Nat.add_zero, hor_nat, ← hdiv_eq]

/-- `0x6F` `OP_AX_W64_CLMUL_LO_SPEC` (`R-AX-ALU-CLMUL-LO`). -/
theorem OP_AX_W64_CLMUL_LO_SPEC (a b : Word64) :
    let p_lo := w64_clmul_lo (w64_shr a 1) b
    let term := w64_cmov (w64_and a 1) b 0
    w64_clmul_lo a b =
      if w64_eq a 0 then 0
      else w64_xor (w64_shl p_lo 1) term := by
  dsimp only
  by_cases hz : a = 0
  · subst hz; simp [-BitVec.setWidth_ofNat_of_le, w64_clmul_lo, clmul128, clmul128Nat, w64_eq]
  · have hne : w64_eq a 0 = false := decide_eq_false hz
    have hna : a.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cmov_and_one_eq a b]
    simp only [w64_clmul_lo, clmul128, w64_xor, w64_shl]
    rw [shr_one_toNat]
    have h1lt : (1 : Word64).toNat < 64 := by decide
    simp only [h1lt, ↓reduceIte]
    rw [clmul128Nat_unfold_ne a.toNat (b.zeroExtend 128) hna]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : (1 : Word64).toNat = 1 := rfl
    rw [h1]
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    cases i with
    | zero =>
        split <;> simp [-BitVec.setWidth_ofNat_of_le]
    | succ j =>
        have hj64 : j < 64 := by omega
        have hj128 : j + 1 < 128 := by omega
        have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
        split <;> simp [-BitVec.setWidth_ofNat_of_le, hj64, hj128, hsub, hi]

/-- `0x70` `OP_AX_W64_CLMUL_HI_SPEC` (`R-AX-ALU-CLMUL-HI`). -/
theorem OP_AX_W64_CLMUL_HI_SPEC (a b : Word64) :
    let ha := w64_shr a 1
    let p_lo := w64_clmul_lo ha b
    let p_hi := w64_clmul_hi ha b
    w64_clmul_hi a b =
      if w64_eq a 0 then 0
      else w64_or (w64_shl p_hi 1) (w64_shr p_lo 63) := by
  dsimp only
  by_cases hz : a = 0
  · subst hz; simp [-BitVec.setWidth_ofNat_of_le, w64_clmul_hi, clmul128, clmul128Nat, w64_eq]
  · have hne : w64_eq a 0 = false := decide_eq_false hz
    have hna : a.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [w64_clmul_hi, w64_clmul_lo, clmul128, w64_or]
    rw [shr_one_toNat]
    simp only [w64_shl, w64_shr]
    have h1lt : (1 : Word64).toNat < 64 := by decide
    have h63lt : (63 : Word64).toNat < 64 := by decide
    simp only [h1lt, h63lt, ↓reduceIte]
    rw [clmul128Nat_unfold_ne a.toNat (b.zeroExtend 128) hna]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : (1 : Word64).toNat = 1 := rfl
    have h63 : (63 : Word64).toNat = 63 := rfl
    rw [h1, h63]
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, hi, decide_true,
      Bool.true_and]
    have hzeroExtHi : (if a.toNat % 2 = 1 then b.zeroExtend 128 else 0).getLsbD (64 + i) = false := by
      split
      · simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth]
        have hge : 64 ≤ 64 + i := by omega
        rw [BitVec.getLsbD_of_ge b (64 + i) hge]
        simp
      · simp
    rw [hzeroExtHi, Bool.xor_false]
    cases i with
    | zero => simp [-BitVec.setWidth_ofNat_of_le]
    | succ j =>
        have hj64 : j < 64 := by omega
        have hj128 : 64 + (j + 1) < 128 := by omega
        have h63j : ¬ (63 + (j + 1) < 64) := by omega
        have hsub : 64 + (j + 1) - 1 = 64 + j := by omega
        simp [-BitVec.setWidth_ofNat_of_le, hj64, hj128, h63j, hsub]

end Silicon2LTT.Silicon
