import Silicon2LTT.Model

/-!
# `Silicon2LTT.Denote`: Structural Denotational Semantics `Denotes` & All 30 Silicon Axioms

Defines the constructive, deterministic relational denotation `Denotes (ρ : Env) : Tm → Dyn → Prop`
for the entire `2LTT-SILICON-A` calculus (`0x01`–`0x70`) using `Silicon2LTT.Model` and ALL 30
machine-checked primitive silicon laws in `Silicon2LTT.SiliconAxioms`, and proves:
- `denotes_unique` / `tyDenotes_unique` / `tyInterp_unique` (functionality)
- `Tm.shift_zero` / `Tm.shift_add`
- `denotes_shift` (weakening at arbitrary cutoff `c`)
- `denotes_subst` (capture-avoiding substitution at arbitrary depth `k`)

Purely constructive: zero incomplete proofs, zero custom postulates, zero `Classical.choice`.
-/

namespace Silicon2LTT.Model

open Silicon2LTT
open Silicon2LTT.Silicon
open Silicon2LTT.Sem

/-! ## 1. Base Semantic Types & Eliminator Helpers -/

abbrev semEmpty   : SemTy := .t0 PEmpty.{1}
abbrev semUnit    : SemTy := .t0 PUnit.{1}
abbrev semBool    : SemTy := .t0 Bool
abbrev semNat     : SemTy := .t0 Nat
abbrev semW64     : SemTy := .t0 Word64
abbrev semSlice   : SemTy := .t0 WordSlice
abbrev semVmState : SemTy := .t0 VmState

abbrev ty0Dyn   (A : Type 0)   : Dyn := ⟨semSort 0, ULift.up A⟩
abbrev w64Dyn   (w : Word64)   : Dyn := ⟨semW64, ULift.up w⟩
abbrev boolDyn  (b : Bool)     : Dyn := ⟨semBool, ULift.up b⟩
abbrev natDyn   (n : Nat)      : Dyn := ⟨semNat, ULift.up n⟩
abbrev sliceDyn (s : WordSlice): Dyn := ⟨semSlice, ULift.up s⟩
abbrev vmDyn    (s : VmState)  : Dyn := ⟨semVmState, ULift.up s⟩

/-- Extract `v1 = v2` from `⟨T, v1⟩ = ⟨T, v2⟩` in `Dyn`. -/
theorem dyn_snd_eq {T : SemTy} {v1 v2 : T.Dom} (h : (⟨T, v1⟩ : Dyn) = ⟨T, v2⟩) : v1 = v2 := by
  cases h; rfl

theorem semPi0_level {u2 : Nat} (hu2 : u2 ≤ 4) {TA : SemTy} (hA : TA.level = 0)
    (TB : TA.Dom → SemTy) : (semPi 0 u2 TA hA TB).level = u2 := by
  have h := semPi_level (Nat.zero_le 3) hu2 TA hA TB; omega

theorem semPi_0_level {u1 : Nat} (hu1 : u1 ≤ 3) {TA : SemTy} (hA : TA.level = u1)
    (TB : TA.Dom → SemTy) : (semPi u1 0 TA hA TB).level = u1 := by
  have h := semPi_level hu1 (by omega : 0 ≤ 4) TA hA TB; omega

theorem semPi_same_level {u : Nat} (hu : u ≤ 3) {TA : SemTy} (hA : TA.level = u)
    (TB : TA.Dom → SemTy) : (semPi u u TA hA TB).level = u := by
  have h := semPi_level hu (by omega : u ≤ 4) TA hA TB; omega

/-- Semantic `BoolRec` motive decoder (`w ≤ 3`). -/
def boolMotive (w : Nat) (hw : w ≤ 3)
    (vP : (semPi 0 (w + 1) semBool rfl (fun _ => semSort w)).Dom) (b : Bool) : SemTy :=
  decodeTy w (unpackPi (Nat.zero_le 3) (by omega) semBool rfl (fun _ => semSort w)
    (fun _ => semSort_level hw) vP (ULift.up b))

theorem boolMotive_level (w : Nat) (hw : w ≤ 3)
    (vP : (semPi 0 (w + 1) semBool rfl (fun _ => semSort w)).Dom) (b : Bool) :
    (boolMotive w hw vP b).level = w :=
  decodeTy_level hw _

/-- Semantic `NatRec` motive decoder (`w ≤ 3`). -/
def natMotive (w : Nat) (hw : w ≤ 3)
    (vP : (semPi 0 (w + 1) semNat rfl (fun _ => semSort w)).Dom) (n : Nat) : SemTy :=
  decodeTy w (unpackPi (Nat.zero_le 3) (by omega) semNat rfl (fun _ => semSort w)
    (fun _ => semSort_level hw) vP (ULift.up n))

theorem natMotive_level (w : Nat) (hw : w ≤ 3)
    (vP : (semPi 0 (w + 1) semNat rfl (fun _ => semSort w)).Dom) (n : Nat) :
    (natMotive w hw vP n).level = w :=
  decodeTy_level hw _

def semNatStepTy (w : Nat) (_hw : w ≤ 3) (Pfn : Nat → SemTy) (hP : ∀ n, (Pfn n).level = w) : SemTy :=
  semPi 0 w semNat rfl (fun k => semPi w w (Pfn k.down) (hP k.down) (fun _ => Pfn (k.down + 1)))

def unpackNatStep (w : Nat) (hw : w ≤ 3) (Pfn : Nat → SemTy) (hP : ∀ n, (Pfn n).level = w)
    (vst : (semNatStepTy w hw Pfn hP).Dom) (k : Nat) (ih : (Pfn k).Dom) : (Pfn (k + 1)).Dom :=
  let f1 := unpackPi (Nat.zero_le 3) (by omega) semNat rfl
    (fun k => semPi w w (Pfn k.down) (hP k.down) (fun _ => Pfn (k.down + 1)))
    (fun k => by rw [semPi_level hw (by omega)]; simp) vst (ULift.up k)
  unpackPi hw (by omega) (Pfn k) (hP k) (fun _ => Pfn (k + 1)) (fun _ => hP (k + 1)) f1 ih

def semNatRec (w : Nat) (hw : w ≤ 3) (Pfn : Nat → SemTy) (hP : ∀ n, (Pfn n).level = w)
    (vz : (Pfn 0).Dom) (vst : (semNatStepTy w hw Pfn hP).Dom) : (n : Nat) → (Pfn n).Dom
  | 0 => vz
  | k + 1 => unpackNatStep w hw Pfn hP vst k (semNatRec w hw Pfn hP vz vst k)

/-- Semantic `EmptyRec` motive decoder (`w < 3`). -/
def emptyMotive (w : Nat) (hw : w < 3)
    (vP : (semPi 0 (w + 1) semEmpty rfl (fun _ => semSort w)).Dom) (e : semEmpty.Dom) : SemTy :=
  decodeTy w (unpackPi (Nat.zero_le 3) (by omega) semEmpty rfl (fun _ => semSort w)
    (fun _ => semSort_level (Nat.le_of_lt hw)) vP e)

/-- Semantic `W64BinRec` motive, step type, and exact recursion via `Silicon.w64_bin_rec`. -/
def w64Motive (w : Nat) (hw : w < 3)
    (vP : (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)).Dom) (x : Word64) : SemTy :=
  decodeTy w (unpackPi (Nat.zero_le 3) (by omega) semW64 rfl (fun _ => semSort w)
    (fun _ => semSort_level (Nat.le_of_lt hw)) vP (ULift.up x))

theorem w64Motive_level (w : Nat) (hw : w < 3)
    (vP : (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)).Dom) (x : Word64) :
    (w64Motive w hw vP x).level = w :=
  decodeTy_level (Nat.le_of_lt hw) _

def semW64BinStepTy (w : Nat) (_hw : w < 3) (Pfn : Word64 → SemTy) (hP : ∀ x, (Pfn x).level = w) : SemTy :=
  semPi 0 w semW64 rfl (fun x =>
    semPi 0 w (semEq 0 semBool (ULift.up (w64_eq x.down 0)) (ULift.up false)) rfl (fun _ =>
      semPi w w (Pfn (w64_shr x.down 1)) (hP _) (fun _ => Pfn x.down)))

def unpackW64BinStep (w : Nat) (hw : w < 3) (Pfn : Word64 → SemTy) (hP : ∀ x, (Pfn x).level = w)
    (vst : (semW64BinStepTy w hw Pfn hP).Dom)
    (x : Word64) (hnz : w64_eq x 0 = false) (ih : (Pfn (w64_shr x 1)).Dom) : (Pfn x).Dom :=
  have hw3 : w ≤ 3 := Nat.le_of_lt hw
  have hw4 : w ≤ 4 := by omega
  let f1 := unpackPi (Nat.zero_le 3) hw4 semW64 rfl
    (fun x => semPi 0 w (semEq 0 semBool (ULift.up (w64_eq x.down 0)) (ULift.up false)) rfl
      (fun _ => semPi w w (Pfn (w64_shr x.down 1)) (hP _) (fun _ => Pfn x.down)))
    (fun _ => semPi0_level hw4 _ _) vst (ULift.up x)
  let f2 := unpackPi (Nat.zero_le 3) hw4
    (semEq 0 semBool (ULift.up (w64_eq x 0)) (ULift.up false)) rfl
    (fun _ => semPi w w (Pfn (w64_shr x 1)) (hP _) (fun _ => Pfn x))
    (fun _ => semPi_same_level hw3 _ _) f1
    (packEq (Nat.zero_le 3) semBool (congrArg ULift.up hnz))
  unpackPi hw3 hw4 (Pfn (w64_shr x 1)) (hP _) (fun _ => Pfn x) (fun _ => hP x) f2 ih

def semW64BinRec (w : Nat) (hw : w < 3) (Pfn : Word64 → SemTy) (hP : ∀ x, (Pfn x).level = w)
    (vbase : (Pfn 0).Dom) (vst : (semW64BinStepTy w hw Pfn hP).Dom) (g : Word64) : (Pfn g).Dom :=
  w64_bin_rec (fun x => (Pfn x).Dom) vbase (unpackW64BinStep w hw Pfn hP vst) g

/-- Semantic `OP_AX_W64_EXT` hypothesis type and unpacker. -/
def semW64ExtHypTy (a b : Word64) : SemTy :=
  semPi 0 0 semW64 rfl (fun k =>
    semPi 0 0 (semEq 0 semBool (ULift.up (w64_lt k.down 64)) (ULift.up true)) rfl (fun _ =>
      semEq 0 semBool (ULift.up (w64_bit a k.down)) (ULift.up (w64_bit b k.down))))

theorem unpackW64ExtHyp (a b : Word64) (vh : (semW64ExtHypTy a b).Dom) :
    ∀ k : Word64, w64_lt k 64 = true → w64_bit a k = w64_bit b k := by
  intro k hlt
  let f1 := unpackPi (Nat.zero_le 3) (Nat.zero_le 4) semW64 rfl
    (fun k => semPi 0 0 (semEq 0 semBool (ULift.up (w64_lt k.down 64)) (ULift.up true)) rfl
      (fun _ => semEq 0 semBool (ULift.up (w64_bit a k.down)) (ULift.up (w64_bit b k.down))))
    (fun _ => rfl) vh (ULift.up k)
  let eqv := unpackPi (Nat.zero_le 3) (Nat.zero_le 4)
    (semEq 0 semBool (ULift.up (w64_lt k 64)) (ULift.up true)) rfl
    (fun _ => semEq 0 semBool (ULift.up (w64_bit a k)) (ULift.up (w64_bit b k)))
    (fun _ => rfl) f1 (packEq (Nat.zero_le 3) semBool (congrArg ULift.up hlt))
  exact ULift.up.inj (unpackEq (Nat.zero_le 3) semBool eqv)

/-- Semantic `J` (`IdF`/`EqS`) and `K` (`EqS`) eliminators. -/
def semJMotiveTy (u w : Nat) (hu : u ≤ 3) (_hw : w < 3)
    (TA : SemTy) (hTA : TA.level = u) (va : TA.Dom) : SemTy :=
  semPi u (max u (w + 1)) TA hTA (fun x =>
    semPi u (w + 1) (semEq u TA va x) (semEq_level hu TA va x) (fun _ => semSort w))

def jMotive (u w : Nat) (hu : u ≤ 3) (hw : w < 3)
    (TA : SemTy) (hTA : TA.level = u) (va : TA.Dom)
    (vP : (semJMotiveTy u w hu hw TA hTA va).Dom)
    (x : TA.Dom) (q : (semEq u TA va x).Dom) : SemTy :=
  let f1 := unpackPi hu (by omega) TA hTA
    (fun x => semPi u (w + 1) (semEq u TA va x) (semEq_level hu TA va x) (fun _ => semSort w))
    (fun x => semPi_level hu (by omega) (semEq u TA va x) (semEq_level hu TA va x) _) vP x
  decodeTy w (unpackPi hu (by omega) (semEq u TA va x) (semEq_level hu TA va x)
    (fun _ => semSort w) (fun _ => semSort_level (Nat.le_of_lt hw)) f1 q)

def semJ {u : Nat} (hu : u ≤ 3) (TA : SemTy) (va vy : TA.Dom)
    (Pfn : (x : TA.Dom) → (semEq u TA va x).Dom → SemTy)
    (vd0 : (Pfn va (packEq hu TA rfl)).Dom) (vp : (semEq u TA va vy).Dom) : (Pfn vy vp).Dom := by
  have heq : va = vy := unpackEq hu TA vp
  subst heq
  have hp : packEq hu TA rfl = vp := semEq_eta hu TA _ vp
  exact hp ▸ vd0

theorem semJ_refl {u : Nat} (hu : u ≤ 3) (TA : SemTy) (va : TA.Dom)
    (Pfn : (x : TA.Dom) → (semEq u TA va x).Dom → SemTy)
    (vd0 : (Pfn va (packEq hu TA rfl)).Dom) :
    semJ hu TA va va Pfn vd0 (packEq hu TA rfl) = vd0 := rfl

def semKMotiveTy (u w : Nat) (hu : u ≤ 3) (_hw : w < 3)
    (TA : SemTy) (va : TA.Dom) : SemTy :=
  semPi u (w + 1) (semEq u TA va va) (semEq_level hu TA va va) (fun _ => semSort w)

def kMotive (u w : Nat) (hu : u ≤ 3) (hw : w < 3)
    (TA : SemTy) (va : TA.Dom)
    (vP : (semKMotiveTy u w hu hw TA va).Dom)
    (q : (semEq u TA va va).Dom) : SemTy :=
  decodeTy w (unpackPi hu (by omega) (semEq u TA va va) (semEq_level hu TA va va)
    (fun _ => semSort w) (fun _ => semSort_level (Nat.le_of_lt hw)) vP q)

def semK {u : Nat} (hu : u ≤ 3) (TA : SemTy) (va : TA.Dom)
    (Pfn : (semEq u TA va va).Dom → SemTy)
    (vd0 : (Pfn (packEq hu TA rfl)).Dom) (ve : (semEq u TA va va).Dom) : (Pfn ve).Dom :=
  (semEq_eta hu TA (packEq hu TA rfl) ve) ▸ vd0

theorem semK_refl {u : Nat} (hu : u ≤ 3) (TA : SemTy) (va : TA.Dom)
    (Pfn : (semEq u TA va va).Dom → SemTy)
    (vd0 : (Pfn (packEq hu TA rfl)).Dom) :
    semK hu TA va Pfn vd0 (packEq hu TA rfl) = vd0 := rfl

/-! ## 2. `IW` Descriptor Matching (`IWDescOk`) & `IWRec` Motive/Step Packing -/

/-- Exact relation linking the 7 dynamic denotations `(dI, dA, dkf, drf, dhi, dB, dri)` to a
    semantic `IWBundle`. -/
structure IWDescOk (stage : Stage) (uI uA uB : Nat)
    (dI dA dkf drf dhi dB dri : Dyn) (B : IWBundle) : Prop where
  hstage : B.stage = stage
  huI    : B.uI = uI
  huA    : B.uA = uA
  huB    : B.uB = uB
  hI     : dI = ⟨semSort B.uI, encodeTy B.uI B.huI B.TI B.hTI⟩
  hA     : dA = ⟨semPi B.uI (B.uA + 1) B.TI B.hTI (fun _ => semSort B.uA),
                 packPi B.huI (by have := B.huA; omega) B.TI B.hTI (fun _ => semSort B.uA)
                   (fun _ => semSort_level (Nat.le_of_lt B.huA))
                   (fun i => encodeTy B.uA (Nat.le_of_lt B.huA) (B.TA i) (B.hTA i))⟩
  hkf    : dkf = ⟨semPi B.uI B.uA B.TI B.hTI (fun i => semPi B.uA 0 (B.TA i) (B.hTA i) (fun _ => semNat)),
                  packPi B.huI (by have := B.huA; omega) B.TI B.hTI
                    (fun i => semPi B.uA 0 (B.TA i) (B.hTA i) (fun _ => semNat))
                    (fun i => semPi_0_level (Nat.le_of_lt B.huA) (B.hTA i) _)
                    (fun i => packPi (Nat.le_of_lt B.huA) (Nat.zero_le 4) (B.TA i) (B.hTA i)
                      (fun _ => semNat) (fun _ => rfl) (fun a => ULift.up (B.tkf i a)))⟩
  hrf    : drf = ⟨semPi B.uI (max B.uA B.uI) B.TI B.hTI
                    (fun i => semPi B.uA B.uI (B.TA i) (B.hTA i)
                      (fun _ => semPi 0 B.uI semNat rfl (fun _ => B.TI))),
                  packPi B.huI (by have := B.huA; have := B.huI; omega) B.TI B.hTI
                    (fun i => semPi B.uA B.uI (B.TA i) (B.hTA i)
                      (fun _ => semPi 0 B.uI semNat rfl (fun _ => B.TI)))
                    (fun i => semPi_level (Nat.le_of_lt B.huA) (by have := B.huI; omega) _ _ _)
                    (fun i => packPi (Nat.le_of_lt B.huA) (by have := B.huI; omega) (B.TA i) (B.hTA i)
                      (fun _ => semPi 0 B.uI semNat rfl (fun _ => B.TI))
                      (fun _ => semPi0_level (by have := B.huI; omega) rfl _)
                      (fun a => packPi (Nat.zero_le 3) (by have := B.huI; omega) semNat rfl
                        (fun _ => B.TI) (fun _ => B.hTI) (fun n => B.trf i a n.down)))⟩
  hhi    : dhi = ⟨semPi B.uI B.uA B.TI B.hTI (fun i => semPi B.uA 0 (B.TA i) (B.hTA i) (fun _ => semBool)),
                  packPi B.huI (by have := B.huA; omega) B.TI B.hTI
                    (fun i => semPi B.uA 0 (B.TA i) (B.hTA i) (fun _ => semBool))
                    (fun i => semPi_0_level (Nat.le_of_lt B.huA) (B.hTA i) _)
                    (fun i => packPi (Nat.le_of_lt B.huA) (Nat.zero_le 4) (B.TA i) (B.hTA i)
                      (fun _ => semBool) (fun _ => rfl) (fun a => ULift.up (B.thi i a)))⟩
  hB     : dB = ⟨semPi B.uI (max B.uA (B.uB + 1)) B.TI B.hTI
                   (fun i => semPi B.uA (B.uB + 1) (B.TA i) (B.hTA i) (fun _ => semSort B.uB)),
                 packPi B.huI (by have := B.huA; have := B.huB; omega) B.TI B.hTI
                   (fun i => semPi B.uA (B.uB + 1) (B.TA i) (B.hTA i) (fun _ => semSort B.uB))
                   (fun i => semPi_level (Nat.le_of_lt B.huA) (by have := B.huB; omega) _ _ _)
                   (fun i => packPi (Nat.le_of_lt B.huA) (by have := B.huB; omega) (B.TA i) (B.hTA i)
                     (fun _ => semSort B.uB) (fun _ => semSort_level (Nat.le_of_lt B.huB))
                     (fun a => encodeTy B.uB (Nat.le_of_lt B.huB) (B.TB i a) (B.hTB i a)))⟩
  hri    : dri = ⟨semPi B.uI (max B.uA (max B.uB B.uI)) B.TI B.hTI
                    (fun i => semPi B.uA (max B.uB B.uI) (B.TA i) (B.hTA i)
                      (fun a => semPi B.uB B.uI (B.TB i a) (B.hTB i a) (fun _ => B.TI))),
                  packPi B.huI (by have := B.huA; have := B.huB; have := B.huI; omega) B.TI B.hTI
                    (fun i => semPi B.uA (max B.uB B.uI) (B.TA i) (B.hTA i)
                      (fun a => semPi B.uB B.uI (B.TB i a) (B.hTB i a) (fun _ => B.TI)))
                    (fun i => semPi_level (Nat.le_of_lt B.huA) (by have := B.huB; have := B.huI; omega) _ _ _)
                    (fun i => packPi (Nat.le_of_lt B.huA) (by have := B.huB; have := B.huI; omega) (B.TA i) (B.hTA i)
                      (fun a => semPi B.uB B.uI (B.TB i a) (B.hTB i a) (fun _ => B.TI))
                      (fun a => semPi_level (Nat.le_of_lt B.huB) (by have := B.huI; omega) _ _ _)
                      (fun a => packPi (Nat.le_of_lt B.huB) (by have := B.huI; omega) (B.TB i a) (B.hTB i a)
                        (fun _ => B.TI) (fun _ => B.hTI) (fun b => B.tri i a b)))⟩

theorem iwDescOk_unique {stage : Stage} {uI uA uB : Nat}
    {dI dA dkf drf dhi dB dri : Dyn} {B1 B2 : IWBundle}
    (h1 : IWDescOk stage uI uA uB dI dA dkf drf dhi dB dri B1)
    (h2 : IWDescOk stage uI uA uB dI dA dkf drf dhi dB dri B2) : B1 = B2 := by
  rcases B1 with ⟨s1, uI1, uA1, uB1, huI1, huA1, huB1, TI1, hTI1, TA1, hTA1, tkf1, trf1, thi1, TB1, hTB1, tri1⟩
  rcases B2 with ⟨s2, uI2, uA2, uB2, huI2, huA2, huB2, TI2, hTI2, TA2, hTA2, tkf2, trf2, thi2, TB2, hTB2, tri2⟩
  rcases h1 with ⟨hs1, huI1', huA1', huB1', hI1, hA1, hkf1, hrf1, hhi1, hB1, hri1⟩
  rcases h2 with ⟨hs2, huI2', huA2', huB2', hI2, hA2, hkf2, hrf2, hhi2, hB2, hri2⟩
  change s1 = stage at hs1; change uI1 = uI at huI1'; change uA1 = uA at huA1'; change uB1 = uB at huB1'
  change s2 = stage at hs2; change uI2 = uI at huI2'; change uA2 = uA at huA2'; change uB2 = uB at huB2'
  dsimp only at hI1 hA1 hkf1 hrf1 hhi1 hB1 hri1 hI2 hA2 hkf2 hrf2 hhi2 hB2 hri2
  subst stage; subst uI; subst uA; subst uB
  have hs2' := hs2.symm; have huI2'' := huI2'.symm; have huA2'' := huA2'.symm; have huB2'' := huB2'.symm
  subst hs2'; subst huI2''; subst huA2''; subst huB2''
  have hIeq := dyn_snd_eq (hI1.symm.trans hI2)
  have hTIeq : TI1 = TI2 := by
    have := congrArg (decodeTy uI1) hIeq
    rwa [decodeTy_encodeTy, decodeTy_encodeTy] at this
  subst hTIeq
  have hAeq := dyn_snd_eq (hA1.symm.trans hA2)
  have hTAeq : TA1 = TA2 := by
    funext i
    have hi := congrArg (fun f => unpackPi huI1 (by omega : uA1 + 1 ≤ 4) TI1 hTI1 (fun _ => semSort uA1)
      (fun _ => semSort_level (Nat.le_of_lt huA1)) f i) hAeq
    rw [unpackPi_packPi, unpackPi_packPi] at hi
    have := congrArg (decodeTy uA1) hi
    rwa [decodeTy_encodeTy, decodeTy_encodeTy] at this
  subst hTAeq
  have hkfEq : tkf1 = tkf2 := by
    funext i a
    have h0 := dyn_snd_eq (hkf1.symm.trans hkf2)
    have h0i := congrArg (fun f => unpackPi huI1 (by omega : uA1 ≤ 4) TI1 hTI1
      (fun i => semPi uA1 0 (TA1 i) (hTA1 i) (fun _ => semNat))
      (fun i => semPi_0_level (Nat.le_of_lt huA1) (hTA1 i) _) f i) h0
    rw [unpackPi_packPi, unpackPi_packPi] at h0i
    have h0ia := congrArg (fun f => unpackPi (Nat.le_of_lt huA1) (Nat.zero_le 4) (TA1 i) (hTA1 i)
      (fun _ => semNat) (fun _ => rfl) f a) h0i
    exact ULift.up.inj ((unpackPi_packPi _ _ _ _ _ _ _ _).symm.trans (h0ia.trans (unpackPi_packPi _ _ _ _ _ _ _ _)))
  have hrfEq : trf1 = trf2 := by
    funext i a n
    have h0 := dyn_snd_eq (hrf1.symm.trans hrf2)
    have h0i := congrArg (fun f => unpackPi huI1 (by omega : max uA1 uI1 ≤ 4) TI1 hTI1
      (fun i => semPi uA1 uI1 (TA1 i) (hTA1 i) (fun _ => semPi 0 uI1 semNat rfl (fun _ => TI1)))
      (fun i => semPi_level (Nat.le_of_lt huA1) (by omega : uI1 ≤ 4) _ _ _) f i) h0
    rw [unpackPi_packPi, unpackPi_packPi] at h0i
    have h0ia := congrArg (fun f => unpackPi (Nat.le_of_lt huA1) (by omega : uI1 ≤ 4) (TA1 i) (hTA1 i)
      (fun _ => semPi 0 uI1 semNat rfl (fun _ => TI1))
      (fun _ => semPi0_level (by omega : uI1 ≤ 4) rfl _) f a) h0i
    rw [unpackPi_packPi, unpackPi_packPi] at h0ia
    have h0ian := congrArg (fun f => unpackPi (Nat.zero_le 3) (by omega : uI1 ≤ 4) semNat rfl
      (fun _ => TI1) (fun _ => hTI1) f (ULift.up n)) h0ia
    exact (unpackPi_packPi _ _ _ _ _ _ _ _).symm.trans (h0ian.trans (unpackPi_packPi _ _ _ _ _ _ _ _))
  have hhiEq : thi1 = thi2 := by
    funext i a
    have h0 := dyn_snd_eq (hhi1.symm.trans hhi2)
    have h0i := congrArg (fun f => unpackPi huI1 (by omega : uA1 ≤ 4) TI1 hTI1
      (fun i => semPi uA1 0 (TA1 i) (hTA1 i) (fun _ => semBool))
      (fun i => semPi_0_level (Nat.le_of_lt huA1) (hTA1 i) _) f i) h0
    rw [unpackPi_packPi, unpackPi_packPi] at h0i
    have h0ia := congrArg (fun f => unpackPi (Nat.le_of_lt huA1) (Nat.zero_le 4) (TA1 i) (hTA1 i)
      (fun _ => semBool) (fun _ => rfl) f a) h0i
    exact ULift.up.inj ((unpackPi_packPi _ _ _ _ _ _ _ _).symm.trans (h0ia.trans (unpackPi_packPi _ _ _ _ _ _ _ _)))
  have hBeq : TB1 = TB2 := by
    funext i a
    have h0 := dyn_snd_eq (hB1.symm.trans hB2)
    have h0i := congrArg (fun f => unpackPi huI1 (by omega : max uA1 (uB1 + 1) ≤ 4) TI1 hTI1
      (fun i => semPi uA1 (uB1 + 1) (TA1 i) (hTA1 i) (fun _ => semSort uB1))
      (fun i => semPi_level (Nat.le_of_lt huA1) (by omega : uB1 + 1 ≤ 4) _ _ _) f i) h0
    rw [unpackPi_packPi, unpackPi_packPi] at h0i
    have h0ia := congrArg (fun f => unpackPi (Nat.le_of_lt huA1) (by omega : uB1 + 1 ≤ 4) (TA1 i) (hTA1 i)
      (fun _ => semSort uB1) (fun _ => semSort_level (Nat.le_of_lt huB1)) f a) h0i
    rw [unpackPi_packPi, unpackPi_packPi] at h0ia
    have := congrArg (decodeTy uB1) h0ia
    rwa [decodeTy_encodeTy, decodeTy_encodeTy] at this
  subst hBeq
  have hriEq : tri1 = tri2 := by
    funext i a b
    have h0 := dyn_snd_eq (hri1.symm.trans hri2)
    have h0i := congrArg (fun f => unpackPi huI1 (by omega : max uA1 (max uB1 uI1) ≤ 4) TI1 hTI1
      (fun i => semPi uA1 (max uB1 uI1) (TA1 i) (hTA1 i)
        (fun a => semPi uB1 uI1 (TB1 i a) (hTB1 i a) (fun _ => TI1)))
      (fun i => semPi_level (Nat.le_of_lt huA1) (by omega : max uB1 uI1 ≤ 4) _ _ _) f i) h0
    rw [unpackPi_packPi, unpackPi_packPi] at h0i
    have h0ia := congrArg (fun f => unpackPi (Nat.le_of_lt huA1) (by omega : max uB1 uI1 ≤ 4) (TA1 i) (hTA1 i)
      (fun a => semPi uB1 uI1 (TB1 i a) (hTB1 i a) (fun _ => TI1))
      (fun a => semPi_level (Nat.le_of_lt huB1) (by omega : uI1 ≤ 4) _ _ _) f a) h0i
    rw [unpackPi_packPi, unpackPi_packPi] at h0ia
    have h0iab := congrArg (fun f => unpackPi (Nat.le_of_lt huB1) (by omega : uI1 ≤ 4) (TB1 i a) (hTB1 i a)
      (fun _ => TI1) (fun _ => hTI1) f b) h0ia
    rwa [unpackPi_packPi, unpackPi_packPi] at h0iab
  subst hkfEq; subst hrfEq; subst hhiEq; subst hriEq
  rfl

/-- Helpers decoding `TA` and `TB` for `mkIWBundle`. -/
def mkIWBundleTA {uI uA : Nat} (huI : uI ≤ 3) (huA : uA < 3) (vI : (semSort uI).Dom)
    (vA : (semPi uI (uA + 1) (decodeTy uI vI) (decodeTy_level huI vI) (fun _ => semSort uA)).Dom)
    (i : (decodeTy uI vI).Dom) : SemTy :=
  decodeTy uA (unpackPi huI (by omega : uA + 1 ≤ 4) (decodeTy uI vI) (decodeTy_level huI vI)
    (fun _ => semSort uA) (fun _ => semSort_level (Nat.le_of_lt huA)) vA i)

theorem mkIWBundleTA_level {uI uA : Nat} (huI : uI ≤ 3) (huA : uA < 3) (vI : (semSort uI).Dom)
    (vA : (semPi uI (uA + 1) (decodeTy uI vI) (decodeTy_level huI vI) (fun _ => semSort uA)).Dom)
    (i : (decodeTy uI vI).Dom) : (mkIWBundleTA huI huA vI vA i).level = uA :=
  decodeTy_level (Nat.le_of_lt huA) _

def mkIWBundleTB {uI uA uB : Nat} (huI : uI ≤ 3) (huA : uA < 3) (huB : uB < 3)
    (vI : (semSort uI).Dom)
    (vA : (semPi uI (uA + 1) (decodeTy uI vI) (decodeTy_level huI vI) (fun _ => semSort uA)).Dom)
    (vB : (semPi uI (max uA (uB + 1)) (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA (uB + 1) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
        (fun _ => semSort uB))).Dom)
    (i : (decodeTy uI vI).Dom) (a : (mkIWBundleTA huI huA vI vA i).Dom) : SemTy :=
  decodeTy uB (unpackPi (Nat.le_of_lt huA) (by omega : uB + 1 ≤ 4)
    (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i) (fun _ => semSort uB)
    (fun _ => semSort_level (Nat.le_of_lt huB))
    (unpackPi huI (by omega : max uA (uB + 1) ≤ 4) (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA (uB + 1) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
        (fun _ => semSort uB))
      (fun i => semPi_level (Nat.le_of_lt huA) (by omega : uB + 1 ≤ 4) _ _ _) vB i) a)

theorem mkIWBundleTB_level {uI uA uB : Nat} (huI : uI ≤ 3) (huA : uA < 3) (huB : uB < 3)
    (vI : (semSort uI).Dom)
    (vA : (semPi uI (uA + 1) (decodeTy uI vI) (decodeTy_level huI vI) (fun _ => semSort uA)).Dom)
    (vB : (semPi uI (max uA (uB + 1)) (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA (uB + 1) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
        (fun _ => semSort uB))).Dom)
    (i : (decodeTy uI vI).Dom) (a : (mkIWBundleTA huI huA vI vA i).Dom) :
    (mkIWBundleTB huI huA huB vI vA vB i a).level = uB :=
  decodeTy_level (Nat.le_of_lt huB) _

/-- Construct an `IWBundle` directly from the 7 typed dynamic values (100% constructive!). -/
def mkIWBundle (stage : Stage) (uI uA uB : Nat) (huI : uI ≤ 3) (huA : uA < 3) (huB : uB < 3)
    (vI : (semSort uI).Dom)
    (vA : (semPi uI (uA + 1) (decodeTy uI vI) (decodeTy_level huI vI) (fun _ => semSort uA)).Dom)
    (vkf : (semPi uI uA (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA 0 (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i) (fun _ => semNat))).Dom)
    (vrf : (semPi uI (max uA uI) (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA uI (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
        (fun _ => semPi 0 uI semNat rfl (fun _ => decodeTy uI vI)))).Dom)
    (vhi : (semPi uI uA (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA 0 (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i) (fun _ => semBool))).Dom)
    (vB : (semPi uI (max uA (uB + 1)) (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA (uB + 1) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i) (fun _ => semSort uB))).Dom)
    (vri : (semPi uI (max uA (max uB uI)) (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA (max uB uI) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
        (fun a => semPi uB uI (mkIWBundleTB huI huA huB vI vA vB i a) (mkIWBundleTB_level huI huA huB vI vA vB i a)
          (fun _ => decodeTy uI vI)))).Dom) : IWBundle where
  stage := stage
  uI := uI; uA := uA; uB := uB; huI := huI; huA := huA; huB := huB
  TI := decodeTy uI vI; hTI := decodeTy_level huI vI
  TA := mkIWBundleTA huI huA vI vA; hTA := mkIWBundleTA_level huI huA vI vA
  tkf := fun i a =>
    (unpackPi (Nat.le_of_lt huA) (Nat.zero_le 4) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
      (fun _ => semNat) (fun _ => rfl)
      (unpackPi huI (by omega : uA ≤ 4) (decodeTy uI vI) (decodeTy_level huI vI)
        (fun i => semPi uA 0 (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i) (fun _ => semNat))
        (fun i => semPi_0_level (Nat.le_of_lt huA) (mkIWBundleTA_level huI huA vI vA i) _) vkf i) a).down
  trf := fun i a n =>
    unpackPi (Nat.zero_le 3) (by omega : uI ≤ 4) semNat rfl (fun _ => decodeTy uI vI) (fun _ => decodeTy_level huI vI)
      (unpackPi (Nat.le_of_lt huA) (by omega : uI ≤ 4) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
        (fun _ => semPi 0 uI semNat rfl (fun _ => decodeTy uI vI))
        (fun _ => semPi0_level (by omega : uI ≤ 4) rfl _)
        (unpackPi huI (by omega : max uA uI ≤ 4) (decodeTy uI vI) (decodeTy_level huI vI)
          (fun i => semPi uA uI (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
            (fun _ => semPi 0 uI semNat rfl (fun _ => decodeTy uI vI)))
          (fun i => semPi_level (Nat.le_of_lt huA) (by omega : uI ≤ 4) _ _ _) vrf i) a) (ULift.up n)
  thi := fun i a =>
    (unpackPi (Nat.le_of_lt huA) (Nat.zero_le 4) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
      (fun _ => semBool) (fun _ => rfl)
      (unpackPi huI (by omega : uA ≤ 4) (decodeTy uI vI) (decodeTy_level huI vI)
        (fun i => semPi uA 0 (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i) (fun _ => semBool))
        (fun i => semPi_0_level (Nat.le_of_lt huA) (mkIWBundleTA_level huI huA vI vA i) _) vhi i) a).down
  TB := mkIWBundleTB huI huA huB vI vA vB; hTB := mkIWBundleTB_level huI huA huB vI vA vB
  tri := fun i a b =>
    unpackPi (Nat.le_of_lt huB) (by omega : uI ≤ 4) (mkIWBundleTB huI huA huB vI vA vB i a) (mkIWBundleTB_level huI huA huB vI vA vB i a)
      (fun _ => decodeTy uI vI) (fun _ => decodeTy_level huI vI)
      (unpackPi (Nat.le_of_lt huA) (by omega : max uB uI ≤ 4) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
        (fun a => semPi uB uI (mkIWBundleTB huI huA huB vI vA vB i a) (mkIWBundleTB_level huI huA huB vI vA vB i a)
          (fun _ => decodeTy uI vI))
        (fun a => semPi_level (Nat.le_of_lt huB) (by omega : uI ≤ 4) _ _ _)
        (unpackPi huI (by omega : max uA (max uB uI) ≤ 4) (decodeTy uI vI) (decodeTy_level huI vI)
          (fun i => semPi uA (max uB uI) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
            (fun a => semPi uB uI (mkIWBundleTB huI huA huB vI vA vB i a) (mkIWBundleTB_level huI huA huB vI vA vB i a)
              (fun _ => decodeTy uI vI)))
          (fun i => semPi_level (Nat.le_of_lt huA) (by omega : max uB uI ≤ 4) _ _ _) vri i) a) b

theorem packPi_eq_self {u1 u2 : Nat} (h1 : u1 ≤ 3) (h2 : u2 ≤ 4)
    (TA : SemTy) (hA : TA.level = u1) (TB : TA.Dom → SemTy) (hB : ∀ x, (TB x).level = u2)
    (f : (semPi u1 u2 TA hA TB).Dom) (g : (x : TA.Dom) → (TB x).Dom)
    (hg : ∀ x, unpackPi h1 h2 TA hA TB hB f x = g x) :
    f = packPi h1 h2 TA hA TB hB g := by
  have hfun : unpackPi h1 h2 TA hA TB hB f = g := funext hg
  rw [← hfun]; exact (packPi_unpackPi h1 h2 TA hA TB hB f).symm

theorem mkIWBundle_ok (stage : Stage) (uI uA uB : Nat) (huI : uI ≤ 3) (huA : uA < 3) (huB : uB < 3)
    (vI : (semSort uI).Dom)
    (vA : (semPi uI (uA + 1) (decodeTy uI vI) (decodeTy_level huI vI) (fun _ => semSort uA)).Dom)
    (vkf : (semPi uI uA (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA 0 (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i) (fun _ => semNat))).Dom)
    (vrf : (semPi uI (max uA uI) (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA uI (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
        (fun _ => semPi 0 uI semNat rfl (fun _ => decodeTy uI vI)))).Dom)
    (vhi : (semPi uI uA (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA 0 (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i) (fun _ => semBool))).Dom)
    (vB : (semPi uI (max uA (uB + 1)) (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA (uB + 1) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i) (fun _ => semSort uB))).Dom)
    (vri : (semPi uI (max uA (max uB uI)) (decodeTy uI vI) (decodeTy_level huI vI)
      (fun i => semPi uA (max uB uI) (mkIWBundleTA huI huA vI vA i) (mkIWBundleTA_level huI huA vI vA i)
        (fun a => semPi uB uI (mkIWBundleTB huI huA huB vI vA vB i a) (mkIWBundleTB_level huI huA huB vI vA vB i a)
          (fun _ => decodeTy uI vI)))).Dom) :
    IWDescOk stage uI uA uB ⟨semSort uI, vI⟩ ⟨_, vA⟩ ⟨_, vkf⟩ ⟨_, vrf⟩ ⟨_, vhi⟩ ⟨_, vB⟩ ⟨_, vri⟩
      (mkIWBundle stage uI uA uB huI huA huB vI vA vkf vrf vhi vB vri) where
  hstage := rfl; huI := rfl; huA := rfl; huB := rfl
  hI := by simp only [mkIWBundle]; congr 1; exact (encodeTy_decodeTy huI vI).symm
  hA := by
    simp only [mkIWBundle, mkIWBundleTA]; congr 1
    apply packPi_eq_self; intro i; exact (encodeTy_decodeTy (Nat.le_of_lt huA) _).symm
  hkf := by
    simp only [mkIWBundle]; congr 1
    apply packPi_eq_self; intro i; apply packPi_eq_self; intro a; rfl
  hrf := by
    simp only [mkIWBundle]; congr 1
    apply packPi_eq_self; intro i; apply packPi_eq_self; intro a; apply packPi_eq_self; intro n; rfl
  hhi := by
    simp only [mkIWBundle]; congr 1
    apply packPi_eq_self; intro i; apply packPi_eq_self; intro a; rfl
  hB := by
    simp only [mkIWBundle, mkIWBundleTB]; congr 1
    apply packPi_eq_self; intro i; apply packPi_eq_self; intro a; exact (encodeTy_decodeTy (Nat.le_of_lt huB) _).symm
  hri := by
    simp only [mkIWBundle]; congr 1
    apply packPi_eq_self; intro i; apply packPi_eq_self; intro a; apply packPi_eq_self; intro b; rfl

/-- Semantic `IW.rec` motive type & decoder (`w < 3`). -/
def semIWMotiveTy (B : IWBundle) (w : Nat) (_hw : w < 3) : SemTy :=
  semPi B.uI (max (max B.uA B.uB) (w + 1)) B.TI B.hTI
    (fun i => semPi (max B.uA B.uB) (w + 1) (B.semIWType i) (B.semIWType_level i) (fun _ => semSort w))

def iwMotive (B : IWBundle) (w : Nat) (hw : w < 3)
    (vP : (semIWMotiveTy B w hw).Dom) (i : B.TI.Dom) (x : (B.semIWType i).Dom) : SemTy :=
  let f1 := unpackPi B.huI (by have := B.huA; have := B.huB; omega) B.TI B.hTI
    (fun i => semPi (max B.uA B.uB) (w + 1) (B.semIWType i) (B.semIWType_level i) (fun _ => semSort w))
    (fun i => semPi_level B.huW (by omega) (B.semIWType i) (B.semIWType_level i) _) vP i
  decodeTy w (unpackPi B.huW (by omega) (B.semIWType i) (B.semIWType_level i)
    (fun _ => semSort w) (fun _ => semSort_level (Nat.le_of_lt hw)) f1 x)

theorem iwMotive_level (B : IWBundle) (w : Nat) (hw : w < 3)
    (vP : (semIWMotiveTy B w hw).Dom) (i : B.TI.Dom) (x : (B.semIWType i).Dom) :
    (iwMotive B w hw vP i x).level = w :=
  decodeTy_level (Nat.le_of_lt hw) _

/-- Semantic `IW.rec` step type matching `IWDesc.recStepTy` level-for-level! -/
def semIWStepTy (B : IWBundle) (w : Nat) (hw : w < 3)
    (Pfn : (i : B.TI.Dom) → (B.semIWType i).Dom → SemTy)
    (hPfn : ∀ i x, (Pfn i x).level = w) : SemTy :=
  let uW := max B.uA B.uB
  let wInf := max B.uB w
  let u5 := max wInf w
  let u4 := max w u5
  let u3 := max uW u4
  let u2 := max uW u3
  let u1 := max B.uA u2
  semPi B.uI u1 B.TI B.hTI (fun i =>
    semPi B.uA u2 (B.TA i) (B.hTA i) (fun a =>
      semPi uW u3 (B.semChildrenFin (B.trf i a) (B.tkf i a))
        (iwChildrenFin_level B.stage B.huW B.semIWType B.semIWType_level (B.trf i a) (B.tkf i a)) (fun cf =>
        semPi uW u4 (B.semChildrenInf i a (B.thi i a))
          (iwChildrenInf_level B.stage (Nat.le_max_right B.uA B.uB) B.huW B.TA B.TB B.hTB B.tri B.semIWType i a (B.thi i a))
          (fun ci =>
          semPi w u5 (B.semIHFin hw Pfn hPfn (B.trf i a) (B.tkf i a) cf)
            (iwIHFin_level B.stage B.huW B.semIWType B.semIWType_level hw Pfn hPfn (B.trf i a) (B.tkf i a) cf) (fun _ =>
            semPi wInf w (B.semIHInf hw Pfn i a (B.thi i a) ci)
              (iwIHInf_level B.stage B.huB B.huW B.TA B.TB B.hTB B.tri B.semIWType B.semIWType_level hw Pfn i a (B.thi i a) ci)
              (fun _ => Pfn i (B.iwSup i a cf ci)))))))

def unpackIWStep (B : IWBundle) (w : Nat) (hw : w < 3)
    (Pfn : (i : B.TI.Dom) → (B.semIWType i).Dom → SemTy)
    (hPfn : ∀ i x, (Pfn i x).level = w)
    (vst : (semIWStepTy B w hw Pfn hPfn).Dom)
    (i : B.TI.Dom) (a : (B.TA i).Dom)
    (cf : (B.semChildrenFin (B.trf i a) (B.tkf i a)).Dom)
    (ci : (B.semChildrenInf i a (B.thi i a)).Dom)
    (ihf : (B.semIHFin hw Pfn hPfn (B.trf i a) (B.tkf i a) cf).Dom)
    (ihi : (B.semIHInf hw Pfn i a (B.thi i a) ci).Dom) :
    (Pfn i (B.iwSup i a cf ci)).Dom :=
  have huA := B.huA; have huB := B.huB
  let uW := max B.uA B.uB
  let wInf := max B.uB w
  let u5 := max wInf w
  let u4 := max w u5
  let u3 := max uW u4
  let u2 := max uW u3
  let u1 := max B.uA u2
  let T5 (i : B.TI.Dom) (a : (B.TA i).Dom) (cf : (B.semChildrenFin (B.trf i a) (B.tkf i a)).Dom)
      (ci : (B.semChildrenInf i a (B.thi i a)).Dom) : SemTy :=
    semPi wInf w (B.semIHInf hw Pfn i a (B.thi i a) ci)
      (iwIHInf_level B.stage huB B.huW B.TA B.TB B.hTB B.tri B.semIWType B.semIWType_level hw Pfn i a (B.thi i a) ci)
      (fun _ => Pfn i (B.iwSup i a cf ci))
  let T4 (i : B.TI.Dom) (a : (B.TA i).Dom) (cf : (B.semChildrenFin (B.trf i a) (B.tkf i a)).Dom)
      (ci : (B.semChildrenInf i a (B.thi i a)).Dom) : SemTy :=
    semPi w u5 (B.semIHFin hw Pfn hPfn (B.trf i a) (B.tkf i a) cf)
      (iwIHFin_level B.stage B.huW B.semIWType B.semIWType_level hw Pfn hPfn (B.trf i a) (B.tkf i a) cf)
      (fun _ => T5 i a cf ci)
  let T3 (i : B.TI.Dom) (a : (B.TA i).Dom) (cf : (B.semChildrenFin (B.trf i a) (B.tkf i a)).Dom) : SemTy :=
    semPi uW u4 (B.semChildrenInf i a (B.thi i a))
      (iwChildrenInf_level B.stage (Nat.le_max_right B.uA B.uB) B.huW B.TA B.TB B.hTB B.tri B.semIWType i a (B.thi i a))
      (fun ci => T4 i a cf ci)
  let T2 (i : B.TI.Dom) (a : (B.TA i).Dom) : SemTy :=
    semPi uW u3 (B.semChildrenFin (B.trf i a) (B.tkf i a))
      (iwChildrenFin_level B.stage B.huW B.semIWType B.semIWType_level (B.trf i a) (B.tkf i a))
      (fun cf => T3 i a cf)
  let T1 (i : B.TI.Dom) : SemTy := semPi B.uA u2 (B.TA i) (B.hTA i) (fun a => T2 i a)
  let f1 := unpackPi B.huI (by omega : u1 ≤ 4) B.TI B.hTI T1 (fun _ => semPi_level (Nat.le_of_lt huA) (by omega : u2 ≤ 4) _ _ _) vst i
  let f2 := unpackPi (Nat.le_of_lt huA) (by omega : u2 ≤ 4) (B.TA i) (B.hTA i) (T2 i) (fun _ => semPi_level B.huW (by omega : u3 ≤ 4) _ _ _) f1 a
  let f3 := unpackPi B.huW (by omega : u3 ≤ 4) _ (iwChildrenFin_level B.stage B.huW B.semIWType B.semIWType_level _ _) (T3 i a)
    (fun _ => semPi_level B.huW (by omega : u4 ≤ 4) _ _ _) f2 cf
  let f4 := unpackPi B.huW (by omega : u4 ≤ 4) _ (iwChildrenInf_level B.stage (Nat.le_max_right B.uA B.uB) B.huW B.TA B.TB B.hTB B.tri B.semIWType _ _ _) (T4 i a cf)
    (fun _ => semPi_level (Nat.le_of_lt hw) (by omega : u5 ≤ 4) _ _ _) f3 ci
  let f5 := unpackPi (Nat.le_of_lt hw) (by omega : u5 ≤ 4) _ (iwIHFin_level B.stage B.huW B.semIWType B.semIWType_level hw Pfn hPfn _ _ _) (fun _ => T5 i a cf ci)
    (fun _ => semPi_level (by omega : wInf ≤ 3) (by omega : w ≤ 4) _ _ _) f4 ihf
  unpackPi (by omega : wInf ≤ 3) (by omega : w ≤ 4) _
    (iwIHInf_level B.stage huB B.huW B.TA B.TB B.hTB B.tri B.semIWType B.semIWType_level hw Pfn i a (B.thi i a) ci)
    (fun _ => Pfn i (B.iwSup i a cf ci)) (fun _ => hPfn i _) f5 ihi

/-! ## 3. Semantic Interpretation of ALL 30 Primitive Silicon Axioms (`0x53`–`0x70`) -/

/-- Exact semantic value for every one of the 30 primitive silicon axioms `AxOp` (`0x53`–`0x70`),
    invoking the corresponding machine-checked theorem `Silicon.OP_AX_*` from `SiliconAxioms.lean`. -/
def AxDenotes : (op : AxOp) → Nat → (Fin op.arity → Dyn) → Dyn → Prop
  | .OP_AX_W64_BIN_REC_STEP_F, w, vs, d =>
      ∃ (hw : w < 3) (vP : (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)).Dom),
        vs 0 = ⟨semPi 0 (w + 1) semW64 rfl (fun _ => semSort w), vP⟩ ∧
        let Pfn := w64Motive w hw vP
        let hPfn := w64Motive_level w hw vP
        ∃ (vbase : (Pfn 0).Dom) (vstep : (semW64BinStepTy w hw Pfn hPfn).Dom)
          (g : Word64) (vnz : (semEq 0 semBool (ULift.up (w64_eq g 0)) (ULift.up false)).Dom),
          vs 1 = ⟨Pfn 0, vbase⟩ ∧
          vs 2 = ⟨semW64BinStepTy w hw Pfn hPfn, vstep⟩ ∧
          vs 3 = w64Dyn g ∧
          vs 4 = ⟨semEq 0 semBool (ULift.up (w64_eq g 0)) (ULift.up false), vnz⟩ ∧
          let hnz : w64_eq g 0 = false := ULift.up.inj (unpackEq (Nat.zero_le 3) semBool vnz)
          let lhs := semW64BinRec w hw Pfn hPfn vbase vstep g
          let rhs := unpackW64BinStep w hw Pfn hPfn vstep g hnz (semW64BinRec w hw Pfn hPfn vbase vstep (w64_shr g 1))
          d = ⟨semEq w (Pfn g) lhs rhs,
               packEq (Nat.le_of_lt hw) (Pfn g)
                 (Silicon.OP_AX_W64_BIN_REC_STEP_F (fun x => (Pfn x).Dom) vbase
                   (unpackW64BinStep w hw Pfn hPfn vstep) g hnz)⟩
  | .OP_AX_W64_BIN_REC_STEP_S, w, vs, d =>
      ∃ (hw : w < 3) (vP : (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)).Dom),
        vs 0 = ⟨semPi 0 (w + 1) semW64 rfl (fun _ => semSort w), vP⟩ ∧
        let Pfn := w64Motive w hw vP
        let hPfn := w64Motive_level w hw vP
        ∃ (vbase : (Pfn 0).Dom) (vstep : (semW64BinStepTy w hw Pfn hPfn).Dom)
          (g : Word64) (vnz : (semEq 0 semBool (ULift.up (w64_eq g 0)) (ULift.up false)).Dom),
          vs 1 = ⟨Pfn 0, vbase⟩ ∧
          vs 2 = ⟨semW64BinStepTy w hw Pfn hPfn, vstep⟩ ∧
          vs 3 = w64Dyn g ∧
          vs 4 = ⟨semEq 0 semBool (ULift.up (w64_eq g 0)) (ULift.up false), vnz⟩ ∧
          let hnz : w64_eq g 0 = false := ULift.up.inj (unpackEq (Nat.zero_le 3) semBool vnz)
          let lhs := semW64BinRec w hw Pfn hPfn vbase vstep g
          let rhs := unpackW64BinStep w hw Pfn hPfn vstep g hnz (semW64BinRec w hw Pfn hPfn vbase vstep (w64_shr g 1))
          d = ⟨semEq w (Pfn g) lhs rhs,
               packEq (Nat.le_of_lt hw) (Pfn g)
                 (Silicon.OP_AX_W64_BIN_REC_STEP_S (fun x => (Pfn x).Dom) vbase
                   (unpackW64BinStep w hw Pfn hPfn vstep) g hnz)⟩
  | .OP_AX_SILVM_EXEC_STEP, w, vs, d =>
      w = 0 ∧ ∃ (prog inp : WordSlice) (st : VmState) (g : Word64)
        (vnz : (semEq 0 semBool (ULift.up (w64_eq g 0)) (ULift.up false)).Dom),
        vs 0 = sliceDyn prog ∧ vs 1 = sliceDyn inp ∧ vs 2 = vmDyn st ∧ vs 3 = w64Dyn g ∧
        vs 4 = ⟨semEq 0 semBool (ULift.up (w64_eq g 0)) (ULift.up false), vnz⟩ ∧
        let hnz : w64_eq g 0 = false := ULift.up.inj (unpackEq (Nat.zero_le 3) semBool vnz)
        let h := w64_shr g 1
        let s2 := silvm_exec prog inp (silvm_exec prog inp st h) h
        d = ⟨semEq 0 semVmState (ULift.up (silvm_exec prog inp st g))
              (ULift.up (if w64_bit g 0 then silvm_step prog inp s2 else s2)),
             packEq (Nat.zero_le 3) semVmState (congrArg ULift.up (Silicon.OP_AX_SILVM_EXEC_STEP prog inp st g hnz))⟩
  | .OP_AX_VM_STATE_ETA, w, vs, d =>
      w = 0 ∧ ∃ s : VmState, vs 0 = vmDyn s ∧
        d = ⟨semEq 0 semVmState (ULift.up (mk_vm_state (vm_pc s) (vm_status s) (fun k => vm_reg k s) (vm_mem s)))
              (ULift.up s),
             packEq (Nat.zero_le 3) semVmState (congrArg ULift.up (Silicon.OP_AX_VM_STATE_ETA s))⟩
  | .OP_AX_W64_EXT, w, vs, d =>
      w = 0 ∧ ∃ (a b : Word64) (vh : (semW64ExtHypTy a b).Dom),
        vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧ vs 2 = ⟨semW64ExtHypTy a b, vh⟩ ∧
        d = ⟨semEq 0 semW64 (ULift.up a) (ULift.up b),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_EXT a b (unpackW64ExtHyp a b vh)))⟩
  | .OP_AX_SLICE_LEN_SET, w, vs, d =>
      w = 0 ∧ ∃ (s : WordSlice) (i v : Word64),
        vs 0 = sliceDyn s ∧ vs 1 = w64Dyn i ∧ vs 2 = w64Dyn v ∧
        d = ⟨semEq 0 semW64 (ULift.up (slice_len (slice_set s i v))) (ULift.up (slice_len s)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_SLICE_LEN_SET s i v))⟩
  | .OP_AX_SLICE_GET_SET_EQ, w, vs, d =>
      w = 0 ∧ ∃ (s : WordSlice) (i v : Word64)
        (hlt : (semEq 0 semBool (ULift.up (w64_lt i (slice_len s))) (ULift.up true)).Dom),
        vs 0 = sliceDyn s ∧ vs 1 = w64Dyn i ∧ vs 2 = w64Dyn v ∧
        vs 3 = ⟨semEq 0 semBool (ULift.up (w64_lt i (slice_len s))) (ULift.up true), hlt⟩ ∧
        d = ⟨semEq 0 semW64 (ULift.up (slice_get (slice_set s i v) i)) (ULift.up v),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up
               (Silicon.OP_AX_SLICE_GET_SET_EQ s i v (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool hlt))))⟩
  | .OP_AX_SLICE_GET_SET_NE, w, vs, d =>
      w = 0 ∧ ∃ (s : WordSlice) (i j v : Word64)
        (hne : (semEq 0 semBool (ULift.up (w64_eq i j)) (ULift.up false)).Dom),
        vs 0 = sliceDyn s ∧ vs 1 = w64Dyn i ∧ vs 2 = w64Dyn j ∧ vs 3 = w64Dyn v ∧
        vs 4 = ⟨semEq 0 semBool (ULift.up (w64_eq i j)) (ULift.up false), hne⟩ ∧
        d = ⟨semEq 0 semW64 (ULift.up (slice_get (slice_set s i v) j)) (ULift.up (slice_get s j)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up
               (Silicon.OP_AX_SLICE_GET_SET_NE s i j v (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool hne))))⟩
  | .OP_AX_SLICE_GET_OOB, w, vs, d =>
      w = 0 ∧ ∃ (s : WordSlice) (i : Word64)
        (hoob : (semEq 0 semBool (ULift.up (w64_lt i (slice_len s))) (ULift.up false)).Dom),
        vs 0 = sliceDyn s ∧ vs 1 = w64Dyn i ∧
        vs 2 = ⟨semEq 0 semBool (ULift.up (w64_lt i (slice_len s))) (ULift.up false), hoob⟩ ∧
        d = ⟨semEq 0 semW64 (ULift.up (slice_get s i)) (ULift.up 0),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up
               (Silicon.OP_AX_SLICE_GET_OOB s i (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool hoob))))⟩
  | .OP_AX_SLICE_SET_OOB, w, vs, d =>
      w = 0 ∧ ∃ (s : WordSlice) (i v : Word64)
        (hoob : (semEq 0 semBool (ULift.up (w64_lt i (slice_len s))) (ULift.up false)).Dom),
        vs 0 = sliceDyn s ∧ vs 1 = w64Dyn i ∧ vs 2 = w64Dyn v ∧
        vs 3 = ⟨semEq 0 semBool (ULift.up (w64_lt i (slice_len s))) (ULift.up false), hoob⟩ ∧
        d = ⟨semEq 0 semSlice (ULift.up (slice_set s i v)) (ULift.up s),
             packEq (Nat.zero_le 3) semSlice (congrArg ULift.up
               (Silicon.OP_AX_SLICE_SET_OOB s i v (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool hoob))))⟩
  | .OP_AX_SLICE_LEN_ZERO, w, vs, d =>
      w = 0 ∧ ∃ n : Word64, vs 0 = w64Dyn n ∧
        let cap : Word64 := BitVec.ofNat 64 SLICE_CAP
        d = ⟨semEq 0 semW64 (ULift.up (slice_len (slice_zero n))) (ULift.up (if w64_lt n cap then n else cap)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_SLICE_LEN_ZERO n))⟩
  | .OP_AX_SLICE_GET_ZERO, w, vs, d =>
      w = 0 ∧ ∃ n i : Word64, vs 0 = w64Dyn n ∧ vs 1 = w64Dyn i ∧
        d = ⟨semEq 0 semW64 (ULift.up (slice_get (slice_zero n) i)) (ULift.up 0),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_SLICE_GET_ZERO n i))⟩
  | .OP_AX_W64_AND_BIT, w, vs, d =>
      w = 0 ∧ ∃ a b k : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧ vs 2 = w64Dyn k ∧
        d = ⟨semEq 0 semBool (ULift.up (w64_bit (w64_and a b) k))
              (ULift.up (if w64_bit a k then w64_bit b k else false)),
             packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_AND_BIT a b k))⟩
  | .OP_AX_W64_OR_BIT, w, vs, d =>
      w = 0 ∧ ∃ a b k : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧ vs 2 = w64Dyn k ∧
        d = ⟨semEq 0 semBool (ULift.up (w64_bit (w64_or a b) k))
              (ULift.up (if w64_bit a k then true else w64_bit b k)),
             packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_OR_BIT a b k))⟩
  | .OP_AX_W64_XOR_BIT, w, vs, d =>
      w = 0 ∧ ∃ a b k : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧ vs 2 = w64Dyn k ∧
        d = ⟨semEq 0 semBool (ULift.up (w64_bit (w64_xor a b) k))
              (ULift.up (if w64_bit a k then (if w64_bit b k then false else true) else w64_bit b k)),
             packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_XOR_BIT a b k))⟩
  | .OP_AX_W64_SHL_BIT, w, vs, d =>
      w = 0 ∧ ∃ a s k : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn s ∧ vs 2 = w64Dyn k ∧
        d = ⟨semEq 0 semBool (ULift.up (w64_bit (w64_shl a s) k))
              (ULift.up (if w64_lt k 64 then (if w64_lt k s then false else w64_bit a (w64_sub_lo k s 0)) else false)),
             packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_SHL_BIT a s k))⟩
  | .OP_AX_W64_SHR_BIT, w, vs, d =>
      w = 0 ∧ ∃ a s k : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn s ∧ vs 2 = w64Dyn k ∧
        d = ⟨semEq 0 semBool (ULift.up (w64_bit (w64_shr a s) k))
              (ULift.up (if w64_lt k 64 then (if w64_lt s 64 then w64_bit a (w64_add_lo k s 0) else false) else false)),
             packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_SHR_BIT a s k))⟩
  | .OP_AX_W64_CMOV_SPEC, w, vs, d =>
      w = 0 ∧ ∃ c nz z : Word64, vs 0 = w64Dyn c ∧ vs 1 = w64Dyn nz ∧ vs 2 = w64Dyn z ∧
        d = ⟨semEq 0 semW64 (ULift.up (w64_cmov c nz z)) (ULift.up (if w64_eq c 0 then z else nz)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_CMOV_SPEC c nz z))⟩
  | .OP_AX_W64_EQ_REFL, w, vs, d =>
      w = 0 ∧ ∃ a : Word64, vs 0 = w64Dyn a ∧
        d = ⟨semEq 0 semBool (ULift.up (w64_eq a a)) (ULift.up true),
             packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_EQ_REFL a))⟩
  | .OP_AX_W64_EQ_SOUND, w, vs, d =>
      w = 0 ∧ ∃ (a b : Word64) (heq : (semEq 0 semBool (ULift.up (w64_eq a b)) (ULift.up true)).Dom),
        vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧
        vs 2 = ⟨semEq 0 semBool (ULift.up (w64_eq a b)) (ULift.up true), heq⟩ ∧
        d = ⟨semEq 0 semW64 (ULift.up a) (ULift.up b),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up
               (Silicon.OP_AX_W64_EQ_SOUND a b (ULift.up.inj (unpackEq (Nat.zero_le 3) semBool heq))))⟩
  | .OP_AX_W64_LT_SPEC, w, vs, d =>
      w = 0 ∧ ∃ a b : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧
        let sa := w64_shr a 1; let sb := w64_shr b 1
        d = ⟨semEq 0 semBool (ULift.up (w64_lt a b))
              (ULift.up (if w64_lt sa sb then true
                else if w64_eq sa sb then (if w64_bit a 0 then false else w64_bit b 0) else false)),
             packEq (Nat.zero_le 3) semBool (congrArg ULift.up (Silicon.OP_AX_W64_LT_SPEC a b))⟩
  | .OP_AX_W64_CLZ_SPEC, w, vs, d =>
      w = 0 ∧ ∃ a : Word64, vs 0 = w64Dyn a ∧
        d = ⟨semEq 0 semW64 (ULift.up (w64_clz a))
              (ULift.up (if w64_eq a 0 then 64 else w64_sub_lo (w64_clz (w64_shr a 1)) 1 0)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_CLZ_SPEC a))⟩
  | .OP_AX_W64_ADD_LO_SPEC, w, vs, d =>
      w = 0 ∧ ∃ a b cin : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧ vs 2 = w64Dyn cin ∧
        let a0 := w64_and a 1; let b0 := w64_and b 1; let c0 := w64_and cin 1
        let xab := w64_xor a0 b0; let s0 := w64_xor xab c0
        let c1 := w64_or (w64_and a0 b0) (w64_and c0 xab)
        let S := w64_add_lo (w64_shr a 1) (w64_shr b 1) c1
        d = ⟨semEq 0 semW64 (ULift.up (w64_add_lo a b cin)) (ULift.up (w64_or (w64_shl S 1) s0)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_ADD_LO_SPEC a b cin))⟩
  | .OP_AX_W64_ADD_COUT_SPEC, w, vs, d =>
      w = 0 ∧ ∃ a b cin : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧ vs 2 = w64Dyn cin ∧
        let a0 := w64_and a 1; let b0 := w64_and b 1; let c0 := w64_and cin 1
        let xab := w64_xor a0 b0; let c1 := w64_or (w64_and a0 b0) (w64_and c0 xab)
        let S := w64_add_lo (w64_shr a 1) (w64_shr b 1) c1
        d = ⟨semEq 0 semW64 (ULift.up (w64_add_cout a b cin)) (ULift.up (w64_shr S 63)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_ADD_COUT_SPEC a b cin))⟩
  | .OP_AX_W64_SUB_LO_SPEC, w, vs, d =>
      w = 0 ∧ ∃ a b bin : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧ vs 2 = w64Dyn bin ∧
        let nb := w64_xor b W64_MAX; let nc := w64_xor (w64_and bin 1) 1
        d = ⟨semEq 0 semW64 (ULift.up (w64_sub_lo a b bin)) (ULift.up (w64_add_lo a nb nc)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_SUB_LO_SPEC a b bin))⟩
  | .OP_AX_W64_SUB_BOUT_SPEC, w, vs, d =>
      w = 0 ∧ ∃ a b bin : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧ vs 2 = w64Dyn bin ∧
        let nb := w64_xor b W64_MAX; let nc := w64_xor (w64_and bin 1) 1
        d = ⟨semEq 0 semW64 (ULift.up (w64_sub_bout a b bin)) (ULift.up (w64_xor (w64_add_cout a nb nc) 1)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_SUB_BOUT_SPEC a b bin))⟩
  | .OP_AX_W64_MUL_LO_SPEC, w, vs, d =>
      w = 0 ∧ ∃ a b : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧
        let plo := w64_mul_lo (w64_shr a 1) b; let tm := w64_cmov (w64_and a 1) b 0
        d = ⟨semEq 0 semW64 (ULift.up (w64_mul_lo a b))
              (ULift.up (if w64_eq a 0 then 0 else w64_add_lo (w64_shl plo 1) tm 0)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_MUL_LO_SPEC a b))⟩
  | .OP_AX_W64_MUL_HI_SPEC, w, vs, d =>
      w = 0 ∧ ∃ a b : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧
        let ha := w64_shr a 1; let plo := w64_mul_lo ha b; let phi := w64_mul_hi ha b
        let sh := w64_shl plo 1; let tm := w64_cmov (w64_and a 1) b 0
        let clo := w64_add_cout sh tm 0
        d = ⟨semEq 0 semW64 (ULift.up (w64_mul_hi a b))
              (ULift.up (if w64_eq a 0 then 0 else w64_add_lo (w64_or (w64_shl phi 1) (w64_shr plo 63)) clo 0)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_MUL_HI_SPEC a b))⟩
  | .OP_AX_W64_CLMUL_LO_SPEC, w, vs, d =>
      w = 0 ∧ ∃ a b : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧
        let plo := w64_clmul_lo (w64_shr a 1) b; let tm := w64_cmov (w64_and a 1) b 0
        d = ⟨semEq 0 semW64 (ULift.up (w64_clmul_lo a b))
              (ULift.up (if w64_eq a 0 then 0 else w64_xor (w64_shl plo 1) tm)),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_CLMUL_LO_SPEC a b))⟩
  | .OP_AX_W64_CLMUL_HI_SPEC, w, vs, d =>
      w = 0 ∧ ∃ a b : Word64, vs 0 = w64Dyn a ∧ vs 1 = w64Dyn b ∧
        let ha := w64_shr a 1; let plo := w64_clmul_lo ha b; let phi := w64_clmul_hi ha b
        d = ⟨semEq 0 semW64 (ULift.up (w64_clmul_hi a b))
              (ULift.up (if w64_eq a 0 then 0 else w64_or (w64_shl phi 1) (w64_shr plo 63))),
             packEq (Nat.zero_le 3) semW64 (congrArg ULift.up (Silicon.OP_AX_W64_CLMUL_HI_SPEC a b))⟩

theorem axDenotes_unique {op : AxOp} {w : Nat} {vs : Fin op.arity → Dyn} {d1 d2 : Dyn}
    (h1 : AxDenotes op w vs d1) (h2 : AxDenotes op w vs d2) : d1 = d2 := by
  cases op
  · rcases h1 with ⟨hw1, vP1, hv0_1, vb1, vst1, g1, vnz1, hv1_1, hv2_1, hv3_1, hv4_1, hd1⟩
    rcases h2 with ⟨hw2, vP2, hv0_2, vb2, vst2, g2, vnz2, hv1_2, hv2_2, hv3_2, hv4_2, hd2⟩
    have hvP := dyn_snd_eq (hv0_1.symm.trans hv0_2); subst hvP
    have hvb := dyn_snd_eq (hv1_1.symm.trans hv1_2); subst hvb
    have hvst := dyn_snd_eq (hv2_1.symm.trans hv2_2); subst hvst
    have hg := ULift.up.inj (dyn_snd_eq (hv3_1.symm.trans hv3_2)); subst hg
    rw [hd1, hd2]
  · rcases h1 with ⟨hw1, vP1, hv0_1, vb1, vst1, g1, vnz1, hv1_1, hv2_1, hv3_1, hv4_1, hd1⟩
    rcases h2 with ⟨hw2, vP2, hv0_2, vb2, vst2, g2, vnz2, hv1_2, hv2_2, hv3_2, hv4_2, hd2⟩
    have hvP := dyn_snd_eq (hv0_1.symm.trans hv0_2); subst hvP
    have hvb := dyn_snd_eq (hv1_1.symm.trans hv1_2); subst hvb
    have hvst := dyn_snd_eq (hv2_1.symm.trans hv2_2); subst hvst
    have hg := ULift.up.inj (dyn_snd_eq (hv3_1.symm.trans hv3_2)); subst hg
    rw [hd1, hd2]
  · rcases h1 with ⟨_, p1, i1, s1, g1, _, hp1, hi1, hs1, hg1, _, hd1⟩
    rcases h2 with ⟨_, p2, i2, s2, g2, _, hp2, hi2, hs2, hg2, _, hd2⟩
    have := ULift.up.inj (dyn_snd_eq (hp1.symm.trans hp2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hi1.symm.trans hi2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hs1.symm.trans hs2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hg1.symm.trans hg2)); subst this
    rw [hd1, hd2]
  · rcases h1 with ⟨_, s1, hs1, hd1⟩; rcases h2 with ⟨_, s2, hs2, hd2⟩
    have := ULift.up.inj (dyn_snd_eq (hs1.symm.trans hs2)); subst this; rw [hd1, hd2]
  · rcases h1 with ⟨_, a1, b1, _, ha1, hb1, _, hd1⟩; rcases h2 with ⟨_, a2, b2, _, ha2, hb2, _, hd2⟩
    have := ULift.up.inj (dyn_snd_eq (ha1.symm.trans ha2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hb1.symm.trans hb2)); subst this; rw [hd1, hd2]
  · rcases h1 with ⟨_, s1, i1, v1, hs1, hi1, hv1, hd1⟩; rcases h2 with ⟨_, s2, i2, v2, hs2, hi2, hv2, hd2⟩
    have := ULift.up.inj (dyn_snd_eq (hs1.symm.trans hs2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hi1.symm.trans hi2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hv1.symm.trans hv2)); subst this; rw [hd1, hd2]
  · rcases h1 with ⟨_, s1, i1, v1, _, hs1, hi1, hv1, _, hd1⟩; rcases h2 with ⟨_, s2, i2, v2, _, hs2, hi2, hv2, _, hd2⟩
    have := ULift.up.inj (dyn_snd_eq (hs1.symm.trans hs2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hi1.symm.trans hi2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hv1.symm.trans hv2)); subst this; rw [hd1, hd2]
  · rcases h1 with ⟨_, s1, i1, j1, v1, _, hs1, hi1, hj1, hv1, _, hd1⟩
    rcases h2 with ⟨_, s2, i2, j2, v2, _, hs2, hi2, hj2, hv2, _, hd2⟩
    have := ULift.up.inj (dyn_snd_eq (hs1.symm.trans hs2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hi1.symm.trans hi2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hj1.symm.trans hj2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hv1.symm.trans hv2)); subst this; rw [hd1, hd2]
  · rcases h1 with ⟨_, s1, i1, _, hs1, hi1, _, hd1⟩; rcases h2 with ⟨_, s2, i2, _, hs2, hi2, _, hd2⟩
    have := ULift.up.inj (dyn_snd_eq (hs1.symm.trans hs2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hi1.symm.trans hi2)); subst this; rw [hd1, hd2]
  · rcases h1 with ⟨_, s1, i1, v1, _, hs1, hi1, hv1, _, hd1⟩; rcases h2 with ⟨_, s2, i2, v2, _, hs2, hi2, hv2, _, hd2⟩
    have := ULift.up.inj (dyn_snd_eq (hs1.symm.trans hs2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hi1.symm.trans hi2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hv1.symm.trans hv2)); subst this; rw [hd1, hd2]
  · rcases h1 with ⟨_, n1, hn1, hd1⟩; rcases h2 with ⟨_, n2, hn2, hd2⟩
    have := ULift.up.inj (dyn_snd_eq (hn1.symm.trans hn2)); subst this; rw [hd1, hd2]
  · rcases h1 with ⟨_, n1, i1, hn1, hi1, hd1⟩; rcases h2 with ⟨_, n2, i2, hn2, hi2, hd2⟩
    have := ULift.up.inj (dyn_snd_eq (hn1.symm.trans hn2)); subst this
    have := ULift.up.inj (dyn_snd_eq (hi1.symm.trans hi2)); subst this; rw [hd1, hd2]
  all_goals
    first
    | (rcases h1 with ⟨_, a1, b1, c1, ha1, hb1, hc1, hd1⟩; rcases h2 with ⟨_, a2, b2, c2, ha2, hb2, hc2, hd2⟩
       have := ULift.up.inj (dyn_snd_eq (ha1.symm.trans ha2)); subst this
       have := ULift.up.inj (dyn_snd_eq (hb1.symm.trans hb2)); subst this
       have := ULift.up.inj (dyn_snd_eq (hc1.symm.trans hc2)); subst this; rw [hd1, hd2])
    | (rcases h1 with ⟨_, a1, b1, _, ha1, hb1, _, hd1⟩; rcases h2 with ⟨_, a2, b2, _, ha2, hb2, _, hd2⟩
       have := ULift.up.inj (dyn_snd_eq (ha1.symm.trans ha2)); subst this
       have := ULift.up.inj (dyn_snd_eq (hb1.symm.trans hb2)); subst this; rw [hd1, hd2])
    | (rcases h1 with ⟨_, a1, b1, ha1, hb1, hd1⟩; rcases h2 with ⟨_, a2, b2, ha2, hb2, hd2⟩
       have := ULift.up.inj (dyn_snd_eq (ha1.symm.trans ha2)); subst this
       have := ULift.up.inj (dyn_snd_eq (hb1.symm.trans hb2)); subst this; rw [hd1, hd2])
    | (rcases h1 with ⟨_, a1, ha1, hd1⟩; rcases h2 with ⟨_, a2, ha2, hd2⟩
       have := ULift.up.inj (dyn_snd_eq (ha1.symm.trans ha2)); subst this; rw [hd1, hd2])

/-! ## 4. Structural Relational Denotation `Denotes (ρ : Env) : Tm → Dyn → Prop` -/

/-- Exact ALU semantic evaluators matching `Typing.evalAlu1/2/3`. -/
def semAlu1 : AluOp1 → Word64 → Dyn
  | .clz, a => w64Dyn (w64_clz a)

def semAlu2 : AluOp2 → Word64 → Word64 → Dyn
  | .mulLo,   a, b => w64Dyn (w64_mul_lo a b)
  | .mulHi,   a, b => w64Dyn (w64_mul_hi a b)
  | .clmulLo, a, b => w64Dyn (w64_clmul_lo a b)
  | .clmulHi, a, b => w64Dyn (w64_clmul_hi a b)
  | .shl,     a, b => w64Dyn (w64_shl a b)
  | .shr,     a, b => w64Dyn (w64_shr a b)
  | .and,     a, b => w64Dyn (w64_and a b)
  | .or,      a, b => w64Dyn (w64_or a b)
  | .xor,     a, b => w64Dyn (w64_xor a b)
  | .eq,      a, b => boolDyn (w64_eq a b)
  | .lt,      a, b => boolDyn (w64_lt a b)
  | .bit,     a, b => boolDyn (w64_bit a b)

def semAlu3 : AluOp3 → Word64 → Word64 → Word64 → Dyn
  | .addLo,   a, b, c => w64Dyn (w64_add_lo a b c)
  | .addCout, a, b, c => w64Dyn (w64_add_cout a b c)
  | .subLo,   a, b, c => w64Dyn (w64_sub_lo a b c)
  | .subBout, a, b, c => w64Dyn (w64_sub_bout a b c)
  | .cmov,    a, b, c => w64Dyn (w64_cmov a b c)

/-- Structural relational denotation of `2LTT-SILICON-A` terms & types into `Dyn`. -/
def Denotes : Env → Tm → Dyn → Prop
  | ρ, .Var k, d => ρ[k]? = some d
  | _, .Sort _ u, d => ∃ hu : u < 3, d = sortDyn u hu
  | ρ, .Pi u1 u2 A B, d =>
      ∃ (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3) (vA : (semSort u1).Dom)
        (TB : (decodeTy u1 vA).Dom → SemTy),
        Denotes ρ A ⟨semSort u1, vA⟩ ∧
        (∀ a : (decodeTy u1 vA).Dom, ∃ vB : (semSort u2).Dom,
          Denotes (⟨decodeTy u1 vA, a⟩ :: ρ) B ⟨semSort u2, vB⟩ ∧ TB a = decodeTy u2 vB) ∧
        d = ⟨semSort (max u1 u2), encodeTy (max u1 u2) (by omega)
              (semPi u1 u2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB)
              (semPi_level hu1 (by omega) _ _ TB)⟩
  | ρ, .Lam u1 u2 A B b, d =>
      ∃ (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 4) (vA : (semSort u1).Dom)
        (TB : (decodeTy u1 vA).Dom → SemTy) (hTB : ∀ a, (TB a).level = u2)
        (f : (a : (decodeTy u1 vA).Dom) → (TB a).Dom),
        Denotes ρ A ⟨semSort u1, vA⟩ ∧
        (if h2 : u2 ≤ 3 then
          ∀ a : (decodeTy u1 vA).Dom, ∃ vB : (semSort u2).Dom,
            Denotes (⟨decodeTy u1 vA, a⟩ :: ρ) B ⟨semSort u2, vB⟩ ∧ TB a = decodeTy u2 vB
        else
          u2 = 4 ∧ (B = .Sort .F 3 ∨ B = .Sort .S 3) ∧ ∀ a, TB a = semSort 3) ∧
        (∀ a : (decodeTy u1 vA).Dom, Denotes (⟨decodeTy u1 vA, a⟩ :: ρ) b ⟨TB a, f a⟩) ∧
        d = ⟨semPi u1 u2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB,
             packPi hu1 hu2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB hTB f⟩
  | ρ, .App u1 u2 A B f a, d =>
      ∃ (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 4) (vA : (semSort u1).Dom)
        (TB : (decodeTy u1 vA).Dom → SemTy) (hTB : ∀ x, (TB x).level = u2)
        (vf : (semPi u1 u2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB).Dom)
        (va : (decodeTy u1 vA).Dom),
        Denotes ρ A ⟨semSort u1, vA⟩ ∧
        (if h2 : u2 ≤ 3 then
          ∀ x : (decodeTy u1 vA).Dom, ∃ vB : (semSort u2).Dom,
            Denotes (⟨decodeTy u1 vA, x⟩ :: ρ) B ⟨semSort u2, vB⟩ ∧ TB x = decodeTy u2 vB
        else
          u2 = 4 ∧ (B = .Sort .F 3 ∨ B = .Sort .S 3) ∧ ∀ x, TB x = semSort 3) ∧
        Denotes ρ f ⟨semPi u1 u2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB, vf⟩ ∧
        Denotes ρ a ⟨decodeTy u1 vA, va⟩ ∧
        d = ⟨TB va, unpackPi hu1 hu2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB hTB vf va⟩
  | ρ, .Sigma u1 u2 A B, d =>
      ∃ (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3) (vA : (semSort u1).Dom)
        (TB : (decodeTy u1 vA).Dom → SemTy),
        Denotes ρ A ⟨semSort u1, vA⟩ ∧
        (∀ a : (decodeTy u1 vA).Dom, ∃ vB : (semSort u2).Dom,
          Denotes (⟨decodeTy u1 vA, a⟩ :: ρ) B ⟨semSort u2, vB⟩ ∧ TB a = decodeTy u2 vB) ∧
        d = ⟨semSort (max u1 u2), encodeTy (max u1 u2) (by omega)
              (semSigma u1 u2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB)
              (semSigma_level hu1 hu2 _ _ TB)⟩
  | ρ, .Pair u1 u2 A B a b, d =>
      ∃ (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3) (vA : (semSort u1).Dom)
        (TB : (decodeTy u1 vA).Dom → SemTy) (hTB : ∀ x, (TB x).level = u2)
        (va : (decodeTy u1 vA).Dom) (vb : (TB va).Dom),
        Denotes ρ A ⟨semSort u1, vA⟩ ∧
        (∀ x : (decodeTy u1 vA).Dom, ∃ vB : (semSort u2).Dom,
          Denotes (⟨decodeTy u1 vA, x⟩ :: ρ) B ⟨semSort u2, vB⟩ ∧ TB x = decodeTy u2 vB) ∧
        Denotes ρ a ⟨decodeTy u1 vA, va⟩ ∧
        Denotes ρ b ⟨TB va, vb⟩ ∧
        d = ⟨semSigma u1 u2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB,
             packSigma hu1 hu2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB hTB va vb⟩
  | ρ, .Fst u1 u2 A B p, d =>
      ∃ (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3) (vA : (semSort u1).Dom)
        (TB : (decodeTy u1 vA).Dom → SemTy)
        (vp : (semSigma u1 u2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB).Dom),
        Denotes ρ A ⟨semSort u1, vA⟩ ∧
        (∀ x : (decodeTy u1 vA).Dom, ∃ vB : (semSort u2).Dom,
          Denotes (⟨decodeTy u1 vA, x⟩ :: ρ) B ⟨semSort u2, vB⟩ ∧ TB x = decodeTy u2 vB) ∧
        Denotes ρ p ⟨semSigma u1 u2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB, vp⟩ ∧
        d = ⟨decodeTy u1 vA, fstSigma hu1 hu2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB vp⟩
  | ρ, .Snd u1 u2 A B p, d =>
      ∃ (hu1 : u1 ≤ 3) (hu2 : u2 ≤ 3) (vA : (semSort u1).Dom)
        (TB : (decodeTy u1 vA).Dom → SemTy) (hTB : ∀ x, (TB x).level = u2)
        (vp : (semSigma u1 u2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB).Dom),
        Denotes ρ A ⟨semSort u1, vA⟩ ∧
        (∀ x : (decodeTy u1 vA).Dom, ∃ vB : (semSort u2).Dom,
          Denotes (⟨decodeTy u1 vA, x⟩ :: ρ) B ⟨semSort u2, vB⟩ ∧ TB x = decodeTy u2 vB) ∧
        Denotes ρ p ⟨semSigma u1 u2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB, vp⟩ ∧
        d = ⟨TB (fstSigma hu1 hu2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB vp),
             sndSigma hu1 hu2 (decodeTy u1 vA) (decodeTy_level hu1 vA) TB hTB vp⟩
  | ρ, .Lift u v A, d =>
      ∃ (hu : u ≤ 3) (hv : v ≤ 3) (vA : (semSort u).Dom),
        Denotes ρ A ⟨semSort u, vA⟩ ∧
        d = ⟨semSort (max u v), encodeTy (max u v) (by omega)
              (semLift u (max u v) (decodeTy u vA))
              (semLift_level (Nat.le_max_left u v) (by omega) _)⟩
  | ρ, .LiftIntro u v A x, d =>
      ∃ (hu : u ≤ 3) (hv : v ≤ 3) (vA : (semSort u).Dom) (vx : (decodeTy u vA).Dom),
        Denotes ρ A ⟨semSort u, vA⟩ ∧
        Denotes ρ x ⟨decodeTy u vA, vx⟩ ∧
        d = ⟨semLift u (max u v) (decodeTy u vA),
             packLift (Nat.le_max_left u v) (by omega) (decodeTy u vA) (decodeTy_level hu vA) vx⟩
  | ρ, .LiftLower u v A e, d =>
      ∃ (hu : u ≤ 3) (hv : v ≤ 3) (vA : (semSort u).Dom)
        (ve : (semLift u (max u v) (decodeTy u vA)).Dom),
        Denotes ρ A ⟨semSort u, vA⟩ ∧
        Denotes ρ e ⟨semLift u (max u v) (decodeTy u vA), ve⟩ ∧
        d = ⟨decodeTy u vA,
             unpackLift (Nat.le_max_left u v) (by omega) (decodeTy u vA) (decodeTy_level hu vA) ve⟩
  | _, .Empty, d => d = ty0Dyn PEmpty.{1}
  | ρ, .EmptyRec w P e, d =>
      ∃ (hw : w < 3) (vP : (semPi 0 (w + 1) semEmpty rfl (fun _ => semSort w)).Dom)
        (ve : semEmpty.Dom),
        Denotes ρ P ⟨semPi 0 (w + 1) semEmpty rfl (fun _ => semSort w), vP⟩ ∧
        Denotes ρ e ⟨semEmpty, ve⟩ ∧
        d = ⟨emptyMotive w hw vP ve, PEmpty.elim ve.down⟩
  | _, .Unit, d => d = ty0Dyn PUnit.{1}
  | _, .Tt, d => d = ⟨semUnit, ULift.up PUnit.unit⟩
  | _, .Bool, d => d = ty0Dyn Bool
  | _, .BFalse, d => d = boolDyn false
  | _, .BTrue, d => d = boolDyn true
  | ρ, .BoolRec w P bf bt b, d =>
      ∃ (hw : w ≤ 3) (vP : (semPi 0 (w + 1) semBool rfl (fun _ => semSort w)).Dom),
        Denotes ρ P ⟨semPi 0 (w + 1) semBool rfl (fun _ => semSort w), vP⟩ ∧
        let Pfn := boolMotive w hw vP
        ∃ (vbf : (Pfn false).Dom) (vbt : (Pfn true).Dom) (vb : Bool),
          Denotes ρ bf ⟨Pfn false, vbf⟩ ∧
          Denotes ρ bt ⟨Pfn true, vbt⟩ ∧
          Denotes ρ b (boolDyn vb) ∧
          d = match vb with | false => ⟨Pfn false, vbf⟩ | true => ⟨Pfn true, vbt⟩
  | _, .Nat, d => d = ty0Dyn Nat
  | _, .Zero, d => d = natDyn 0
  | ρ, .Succ n, d => ∃ vn : Nat, Denotes ρ n (natDyn vn) ∧ d = natDyn (vn + 1)
  | ρ, .NatRec w P z st n, d =>
      ∃ (hw : w ≤ 3) (vP : (semPi 0 (w + 1) semNat rfl (fun _ => semSort w)).Dom),
        Denotes ρ P ⟨semPi 0 (w + 1) semNat rfl (fun _ => semSort w), vP⟩ ∧
        let Pfn := natMotive w hw vP
        let hPfn := natMotive_level w hw vP
        ∃ (vz : (Pfn 0).Dom) (vst : (semNatStepTy w hw Pfn hPfn).Dom) (vn : Nat),
          Denotes ρ z ⟨Pfn 0, vz⟩ ∧
          Denotes ρ st ⟨semNatStepTy w hw Pfn hPfn, vst⟩ ∧
          Denotes ρ n (natDyn vn) ∧
          d = ⟨Pfn vn, semNatRec w hw Pfn hPfn vz vst vn⟩
  | ρ, .IW stage uI uA uB I A kf rf hi B ri idx, d =>
      ∃ (dI dA dkf drf dhi dB dri : Dyn) (Bnd : IWBundle) (vIdx : Bnd.TI.Dom),
        Denotes ρ I dI ∧ Denotes ρ A dA ∧ Denotes ρ kf dkf ∧ Denotes ρ rf drf ∧
        Denotes ρ hi dhi ∧ Denotes ρ B dB ∧ Denotes ρ ri dri ∧
        IWDescOk stage uI uA uB dI dA dkf drf dhi dB dri Bnd ∧
        Denotes ρ idx ⟨Bnd.TI, vIdx⟩ ∧
        d = ⟨semSort (max Bnd.uA Bnd.uB),
             encodeTy (max Bnd.uA Bnd.uB) Bnd.huW (Bnd.semIWType vIdx) (Bnd.semIWType_level vIdx)⟩
  | ρ, .IWIntro stage uI uA uB I A kf rf hi B ri idx a cf ci, d =>
      ∃ (dI dA dkf drf dhi dB dri : Dyn) (Bnd : IWBundle)
        (vIdx : Bnd.TI.Dom) (va : (Bnd.TA vIdx).Dom)
        (vcf : (Bnd.semChildrenFin (Bnd.trf vIdx va) (Bnd.tkf vIdx va)).Dom)
        (vci : (Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va)).Dom),
        Denotes ρ I dI ∧ Denotes ρ A dA ∧ Denotes ρ kf dkf ∧ Denotes ρ rf drf ∧
        Denotes ρ hi dhi ∧ Denotes ρ B dB ∧ Denotes ρ ri dri ∧
        IWDescOk stage uI uA uB dI dA dkf drf dhi dB dri Bnd ∧
        Denotes ρ idx ⟨Bnd.TI, vIdx⟩ ∧
        Denotes ρ a ⟨Bnd.TA vIdx, va⟩ ∧
        Denotes ρ cf ⟨Bnd.semChildrenFin (Bnd.trf vIdx va) (Bnd.tkf vIdx va), vcf⟩ ∧
        Denotes ρ ci ⟨Bnd.semChildrenInf vIdx va (Bnd.thi vIdx va), vci⟩ ∧
        d = ⟨Bnd.semIWType vIdx, Bnd.iwSup vIdx va vcf vci⟩
  | ρ, .IWRec stage uI uA uB w I A kf rf hi B ri idx P st x, d =>
      ∃ (hw : w < 3) (dI dA dkf drf dhi dB dri : Dyn) (Bnd : IWBundle)
        (vIdx : Bnd.TI.Dom) (vP : (semIWMotiveTy Bnd w hw).Dom),
        Denotes ρ I dI ∧ Denotes ρ A dA ∧ Denotes ρ kf dkf ∧ Denotes ρ rf drf ∧
        Denotes ρ hi dhi ∧ Denotes ρ B dB ∧ Denotes ρ ri dri ∧
        IWDescOk stage uI uA uB dI dA dkf drf dhi dB dri Bnd ∧
        Denotes ρ idx ⟨Bnd.TI, vIdx⟩ ∧
        Denotes ρ P ⟨semIWMotiveTy Bnd w hw, vP⟩ ∧
        let Pfn := iwMotive Bnd w hw vP
        let hPfn := iwMotive_level Bnd w hw vP
        ∃ (vst : (semIWStepTy Bnd w hw Pfn hPfn).Dom) (vx : (Bnd.semIWType vIdx).Dom),
          Denotes ρ st ⟨semIWStepTy Bnd w hw Pfn hPfn, vst⟩ ∧
          Denotes ρ x ⟨Bnd.semIWType vIdx, vx⟩ ∧
          d = ⟨Pfn vIdx vx, Bnd.iwRec hw Pfn hPfn (unpackIWStep Bnd w hw Pfn hPfn vst) vIdx vx⟩
  | ρ, .IdF u A a b, d =>
      ∃ (hu : u ≤ 3) (vA : (semSort u).Dom) (va vb : (decodeTy u vA).Dom),
        Denotes ρ A ⟨semSort u, vA⟩ ∧
        Denotes ρ a ⟨decodeTy u vA, va⟩ ∧
        Denotes ρ b ⟨decodeTy u vA, vb⟩ ∧
        d = ⟨semSort u, encodeTy u hu (semEq u (decodeTy u vA) va vb) (semEq_level hu _ va vb)⟩
  | ρ, .ReflF u A a, d =>
      ∃ (hu : u ≤ 3) (vA : (semSort u).Dom) (va : (decodeTy u vA).Dom),
        Denotes ρ A ⟨semSort u, vA⟩ ∧
        Denotes ρ a ⟨decodeTy u vA, va⟩ ∧
        d = ⟨semEq u (decodeTy u vA) va va, packEq hu (decodeTy u vA) rfl⟩
  | ρ, .Jf u w A a P d0 y p, d =>
      ∃ (hu : u ≤ 3) (hw : w < 3) (vA : (semSort u).Dom) (va : (decodeTy u vA).Dom)
        (vP : (semJMotiveTy u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va).Dom),
        Denotes ρ A ⟨semSort u, vA⟩ ∧
        Denotes ρ a ⟨decodeTy u vA, va⟩ ∧
        Denotes ρ P ⟨semJMotiveTy u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va, vP⟩ ∧
        let Pfn := jMotive u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va vP
        ∃ (vd0 : (Pfn va (packEq hu (decodeTy u vA) rfl)).Dom)
          (vy : (decodeTy u vA).Dom) (vp : (semEq u (decodeTy u vA) va vy).Dom),
          Denotes ρ d0 ⟨Pfn va (packEq hu (decodeTy u vA) rfl), vd0⟩ ∧
          Denotes ρ y ⟨decodeTy u vA, vy⟩ ∧
          Denotes ρ p ⟨semEq u (decodeTy u vA) va vy, vp⟩ ∧
          d = ⟨Pfn vy vp, semJ hu (decodeTy u vA) va vy Pfn vd0 vp⟩
  | ρ, .EqS u A a b, d =>
      ∃ (hu : u ≤ 3) (vA : (semSort u).Dom) (va vb : (decodeTy u vA).Dom),
        Denotes ρ A ⟨semSort u, vA⟩ ∧
        Denotes ρ a ⟨decodeTy u vA, va⟩ ∧
        Denotes ρ b ⟨decodeTy u vA, vb⟩ ∧
        d = ⟨semSort u, encodeTy u hu (semEq u (decodeTy u vA) va vb) (semEq_level hu _ va vb)⟩
  | ρ, .ReflS u A a, d =>
      ∃ (hu : u ≤ 3) (vA : (semSort u).Dom) (va : (decodeTy u vA).Dom),
        Denotes ρ A ⟨semSort u, vA⟩ ∧
        Denotes ρ a ⟨decodeTy u vA, va⟩ ∧
        d = ⟨semEq u (decodeTy u vA) va va, packEq hu (decodeTy u vA) rfl⟩
  | ρ, .Js u w A a P d0 y p, d =>
      ∃ (hu : u ≤ 3) (hw : w < 3) (vA : (semSort u).Dom) (va : (decodeTy u vA).Dom)
        (vP : (semJMotiveTy u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va).Dom),
        Denotes ρ A ⟨semSort u, vA⟩ ∧
        Denotes ρ a ⟨decodeTy u vA, va⟩ ∧
        Denotes ρ P ⟨semJMotiveTy u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va, vP⟩ ∧
        let Pfn := jMotive u w hu hw (decodeTy u vA) (decodeTy_level hu vA) va vP
        ∃ (vd0 : (Pfn va (packEq hu (decodeTy u vA) rfl)).Dom)
          (vy : (decodeTy u vA).Dom) (vp : (semEq u (decodeTy u vA) va vy).Dom),
          Denotes ρ d0 ⟨Pfn va (packEq hu (decodeTy u vA) rfl), vd0⟩ ∧
          Denotes ρ y ⟨decodeTy u vA, vy⟩ ∧
          Denotes ρ p ⟨semEq u (decodeTy u vA) va vy, vp⟩ ∧
          d = ⟨Pfn vy vp, semJ hu (decodeTy u vA) va vy Pfn vd0 vp⟩
  | ρ, .Ks u w A a P d0 e, d =>
      ∃ (hu : u ≤ 3) (hw : w < 3) (vA : (semSort u).Dom) (va : (decodeTy u vA).Dom)
        (vP : (semKMotiveTy u w hu hw (decodeTy u vA) va).Dom),
        Denotes ρ A ⟨semSort u, vA⟩ ∧
        Denotes ρ a ⟨decodeTy u vA, va⟩ ∧
        Denotes ρ P ⟨semKMotiveTy u w hu hw (decodeTy u vA) va, vP⟩ ∧
        let Pfn := kMotive u w hu hw (decodeTy u vA) va vP
        ∃ (vd0 : (Pfn (packEq hu (decodeTy u vA) rfl)).Dom)
          (ve : (semEq u (decodeTy u vA) va va).Dom),
          Denotes ρ d0 ⟨Pfn (packEq hu (decodeTy u vA) rfl), vd0⟩ ∧
          Denotes ρ e ⟨semEq u (decodeTy u vA) va va, ve⟩ ∧
          d = ⟨Pfn ve, semK hu (decodeTy u vA) va Pfn vd0 ve⟩
  | _, .Word64, d => d = ty0Dyn Word64
  | _, .W64Lit v, d => d = w64Dyn v
  | _, .WordSlice, d => d = ty0Dyn WordSlice
  | _, .WordSliceLit ws, d => ∃ hl : ws.length ≤ SLICE_CAP, d = sliceDyn ⟨ws, hl⟩
  | _, .VmState, d => d = ty0Dyn VmState
  | ρ, .MkVmState pc st regs mem, d =>
      ∃ (vpc vst : Word64) (vregs : Fin 16 → Word64) (vmem : WordSlice),
        Denotes ρ pc (w64Dyn vpc) ∧
        Denotes ρ st (w64Dyn vst) ∧
        (∀ k : Fin 16, Denotes ρ (regs k) (w64Dyn (vregs k))) ∧
        Denotes ρ mem (sliceDyn vmem) ∧
        d = vmDyn (mk_vm_state vpc vst vregs vmem)
  | ρ, .VmPc s, d => ∃ vs : VmState, Denotes ρ s (vmDyn vs) ∧ d = w64Dyn (vm_pc vs)
  | ρ, .VmStatus s, d => ∃ vs : VmState, Denotes ρ s (vmDyn vs) ∧ d = w64Dyn (vm_status vs)
  | ρ, .VmReg k s, d => ∃ vs : VmState, Denotes ρ s (vmDyn vs) ∧ d = w64Dyn (vm_reg k vs)
  | ρ, .VmMem s, d => ∃ vs : VmState, Denotes ρ s (vmDyn vs) ∧ d = sliceDyn (vm_mem vs)
  | ρ, .W64Alu1 op a, d => ∃ va : Word64, Denotes ρ a (w64Dyn va) ∧ d = semAlu1 op va
  | ρ, .W64Alu2 op a b, d =>
      ∃ va vb : Word64, Denotes ρ a (w64Dyn va) ∧ Denotes ρ b (w64Dyn vb) ∧ d = semAlu2 op va vb
  | ρ, .W64Alu3 op a b c, d =>
      ∃ va vb vc : Word64,
        Denotes ρ a (w64Dyn va) ∧ Denotes ρ b (w64Dyn vb) ∧ Denotes ρ c (w64Dyn vc) ∧
        d = semAlu3 op va vb vc
  | ρ, .W64BinRec w P base step g, d =>
      ∃ (hw : w < 3) (vP : (semPi 0 (w + 1) semW64 rfl (fun _ => semSort w)).Dom),
        Denotes ρ P ⟨semPi 0 (w + 1) semW64 rfl (fun _ => semSort w), vP⟩ ∧
        let Pfn := w64Motive w hw vP
        let hPfn := w64Motive_level w hw vP
        ∃ (vbase : (Pfn 0).Dom) (vst : (semW64BinStepTy w hw Pfn hPfn).Dom) (vg : Word64),
          Denotes ρ base ⟨Pfn 0, vbase⟩ ∧
          Denotes ρ step ⟨semW64BinStepTy w hw Pfn hPfn, vst⟩ ∧
          Denotes ρ g (w64Dyn vg) ∧
          d = ⟨Pfn vg, semW64BinRec w hw Pfn hPfn vbase vst vg⟩
  | ρ, .SliceLen s, d => ∃ vs : WordSlice, Denotes ρ s (sliceDyn vs) ∧ d = w64Dyn (slice_len vs)
  | ρ, .SliceGet s i, d =>
      ∃ (vs : WordSlice) (vi : Word64),
        Denotes ρ s (sliceDyn vs) ∧ Denotes ρ i (w64Dyn vi) ∧ d = w64Dyn (slice_get vs vi)
  | ρ, .SliceSet s i v, d =>
      ∃ (vs : WordSlice) (vi vv : Word64),
        Denotes ρ s (sliceDyn vs) ∧ Denotes ρ i (w64Dyn vi) ∧ Denotes ρ v (w64Dyn vv) ∧
        d = sliceDyn (slice_set vs vi vv)
  | ρ, .SliceZero n, d => ∃ vn : Word64, Denotes ρ n (w64Dyn vn) ∧ d = sliceDyn (slice_zero vn)
  | ρ, .SilVMStep p i s, d =>
      ∃ (vp vi : WordSlice) (vs : VmState),
        Denotes ρ p (sliceDyn vp) ∧ Denotes ρ i (sliceDyn vi) ∧ Denotes ρ s (vmDyn vs) ∧
        d = vmDyn (silvm_step vp vi vs)
  | ρ, .SilVMExec p i s g, d =>
      ∃ (vp vi : WordSlice) (vs : VmState) (vg : Word64),
        Denotes ρ p (sliceDyn vp) ∧ Denotes ρ i (sliceDyn vi) ∧ Denotes ρ s (vmDyn vs) ∧
        Denotes ρ g (w64Dyn vg) ∧ d = vmDyn (silvm_exec vp vi vs vg)
  | ρ, .Ax w op args, d =>
      ∃ vs : Fin op.arity → Dyn, (∀ i, Denotes ρ (args i) (vs i)) ∧ AxDenotes op w vs d

/-- Type denotation at explicit universe `u ≤ 4` (including top-level `Sort s 3` at `u = 4`). -/
def TyDenotes (ρ : Env) (u : Nat) (A : Tm) (T : SemTy) : Prop :=
  if u ≤ 3 then
    ∃ v : (semSort u).Dom, Denotes ρ A ⟨semSort u, v⟩ ∧ T = decodeTy u v
  else if u = 4 then
    (A = .Sort .F 3 ∨ A = .Sort .S 3) ∧ T = semSort 3
  else False

/-- Unified type denotation at any valid universe level. -/
def TyInterp (ρ : Env) (A : Tm) (T : SemTy) : Prop :=
  ∃ u : Nat, TyDenotes ρ u A T

/-! ## 5. Functionality (`denotes_unique`, `tyDenotes_unique`, `tyInterp_unique`) -/

theorem denotes_unique (t : Tm) : ∀ {ρ : Env} {d1 d2 : Dyn},
    Denotes ρ t d1 → Denotes ρ t d2 → d1 = d2 := by
  induction t with
  | Var k =>
      intro ρ d1 d2 h1 h2; simp only [Denotes] at h1 h2; rw [h1] at h2; exact Option.some.inj h2
  | «Sort» s u =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu1, rfl⟩; rcases h2 with ⟨hu2, rfl⟩; rfl
  | Pi u1 u2 A B ihA ihB =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu1, hu2, vA1, TB1, hA1, hB1, rfl⟩
      rcases h2 with ⟨_, _, vA2, TB2, hA2, hB2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hTB : TB1 = TB2 := by
        funext a
        rcases hB1 a with ⟨vB1, hd1, h1⟩; rcases hB2 a with ⟨vB2, hd2, h2⟩
        have hvB := dyn_snd_eq (ihB hd1 hd2); rw [h1, h2, hvB]
      subst hTB; rfl
  | Lam u1 u2 A B b ihA ihB ihb =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu1, hu2, vA1, TB1, hTB1, f1, hA1, hB1, hb1, rfl⟩
      rcases h2 with ⟨_, _, vA2, TB2, hTB2, f2, hA2, hB2, hb2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hTB : TB1 = TB2 := by
        split at hB1 <;> split at hB2
        · funext a
          rcases hB1 a with ⟨vB1, hd1, h1⟩; rcases hB2 a with ⟨vB2, hd2, h2⟩
          have hvB := dyn_snd_eq (ihB hd1 hd2); rw [h1, h2, hvB]
        · exact False.elim (by omega)
        · exact False.elim (by omega)
        · funext a; rw [hB1.2.2 a, hB2.2.2 a]
      subst hTB
      have hf : f1 = f2 := funext fun a => dyn_snd_eq (ihb (hb1 a) (hb2 a))
      subst hf; rfl
  | App u1 u2 A B f a ihA ihB ihf iha =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu1, hu2, vA1, TB1, hTB1, vf1, va1, hA1, hB1, hf1, ha1, rfl⟩
      rcases h2 with ⟨_, _, vA2, TB2, hTB2, vf2, va2, hA2, hB2, hf2, ha2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hTB : TB1 = TB2 := by
        split at hB1 <;> split at hB2
        · funext x
          rcases hB1 x with ⟨vB1, hd1, h1⟩; rcases hB2 x with ⟨vB2, hd2, h2⟩
          have hvB := dyn_snd_eq (ihB hd1 hd2); rw [h1, h2, hvB]
        · exact False.elim (by omega)
        · exact False.elim (by omega)
        · funext x; rw [hB1.2.2 x, hB2.2.2 x]
      subst hTB
      have hvf := dyn_snd_eq (ihf hf1 hf2); subst hvf
      have hva := dyn_snd_eq (iha ha1 ha2); subst hva; rfl
  | Sigma u1 u2 A B ihA ihB =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu1, hu2, vA1, TB1, hA1, hB1, rfl⟩
      rcases h2 with ⟨_, _, vA2, TB2, hA2, hB2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hTB : TB1 = TB2 := by
        funext a
        rcases hB1 a with ⟨vB1, hd1, h1⟩; rcases hB2 a with ⟨vB2, hd2, h2⟩
        have hvB := dyn_snd_eq (ihB hd1 hd2); rw [h1, h2, hvB]
      subst hTB; rfl
  | Pair u1 u2 A B a b ihA ihB iha ihb =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu1, hu2, vA1, TB1, hTB1, va1, vb1, hA1, hB1, ha1, hb1, rfl⟩
      rcases h2 with ⟨_, _, vA2, TB2, hTB2, va2, vb2, hA2, hB2, ha2, hb2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hTB : TB1 = TB2 := by
        funext x
        rcases hB1 x with ⟨vB1, hd1, h1⟩; rcases hB2 x with ⟨vB2, hd2, h2⟩
        have hvB := dyn_snd_eq (ihB hd1 hd2); rw [h1, h2, hvB]
      subst hTB
      have hva := dyn_snd_eq (iha ha1 ha2); subst hva
      have hvb := dyn_snd_eq (ihb hb1 hb2); subst hvb; rfl
  | Fst u1 u2 A B p ihA ihB ihp =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu1, hu2, vA1, TB1, vp1, hA1, hB1, hp1, rfl⟩
      rcases h2 with ⟨_, _, vA2, TB2, vp2, hA2, hB2, hp2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hTB : TB1 = TB2 := by
        funext x
        rcases hB1 x with ⟨vB1, hd1, h1⟩; rcases hB2 x with ⟨vB2, hd2, h2⟩
        have hvB := dyn_snd_eq (ihB hd1 hd2); rw [h1, h2, hvB]
      subst hTB
      have hvp := dyn_snd_eq (ihp hp1 hp2); subst hvp; rfl
  | Snd u1 u2 A B p ihA ihB ihp =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu1, hu2, vA1, TB1, hTB1, vp1, hA1, hB1, hp1, rfl⟩
      rcases h2 with ⟨_, _, vA2, TB2, hTB2, vp2, hA2, hB2, hp2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hTB : TB1 = TB2 := by
        funext x
        rcases hB1 x with ⟨vB1, hd1, h1⟩; rcases hB2 x with ⟨vB2, hd2, h2⟩
        have hvB := dyn_snd_eq (ihB hd1 hd2); rw [h1, h2, hvB]
      subst hTB
      have hvp := dyn_snd_eq (ihp hp1 hp2); subst hvp; rfl
  | Lift u v A ihA =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu, hv, vA1, hA1, rfl⟩; rcases h2 with ⟨_, _, vA2, hA2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA; rfl
  | LiftIntro u v A x ihA ihx =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu, hv, vA1, vx1, hA1, hx1, rfl⟩
      rcases h2 with ⟨_, _, vA2, vx2, hA2, hx2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hvx := dyn_snd_eq (ihx hx1 hx2); subst hvx; rfl
  | LiftLower u v A e ihA ihe =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu, hv, vA1, ve1, hA1, he1, rfl⟩
      rcases h2 with ⟨_, _, vA2, ve2, hA2, he2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hve := dyn_snd_eq (ihe he1 he2); subst hve; rfl
  | Empty => intro _ _ _ h1 h2; rw [h1, h2]
  | EmptyRec w P e _ _ =>
      intro _ _ _ h1 _; rcases h1 with ⟨_, _, ve, _, _, _⟩; exact PEmpty.elim ve.down
  | Unit => intro _ _ _ h1 h2; rw [h1, h2]
  | Tt => intro _ _ _ h1 h2; rw [h1, h2]
  | Bool => intro _ _ _ h1 h2; rw [h1, h2]
  | BFalse => intro _ _ _ h1 h2; rw [h1, h2]
  | BTrue => intro _ _ _ h1 h2; rw [h1, h2]
  | BoolRec w P bf bt b ihP ihbf ihbt ihb =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hw, vP1, hP1, vbf1, vbt1, vb1, hbf1, hbt1, hb1, rfl⟩
      rcases h2 with ⟨_, vP2, hP2, vbf2, vbt2, vb2, hbf2, hbt2, hb2, rfl⟩
      have hvP := dyn_snd_eq (ihP hP1 hP2); subst hvP
      have hvbf := dyn_snd_eq (ihbf hbf1 hbf2); subst hvbf
      have hvbt := dyn_snd_eq (ihbt hbt1 hbt2); subst hvbt
      have hvb := ULift.up.inj (dyn_snd_eq (ihb hb1 hb2)); subst hvb; rfl
  | Nat => intro _ _ _ h1 h2; rw [h1, h2]
  | Zero => intro _ _ _ h1 h2; rw [h1, h2]
  | Succ n ihn =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨vn1, hn1, rfl⟩; rcases h2 with ⟨vn2, hn2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihn hn1 hn2)); subst this; rfl
  | NatRec w P z st n ihP ihz ihst ihn =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hw, vP1, hP1, vz1, vst1, vn1, hz1, hst1, hn1, rfl⟩
      rcases h2 with ⟨_, vP2, hP2, vz2, vst2, vn2, hz2, hst2, hn2, rfl⟩
      have hvP := dyn_snd_eq (ihP hP1 hP2); subst hvP
      have hvz := dyn_snd_eq (ihz hz1 hz2); subst hvz
      have hvst := dyn_snd_eq (ihst hst1 hst2); subst hvst
      have hvn := ULift.up.inj (dyn_snd_eq (ihn hn1 hn2)); subst hvn; rfl
  | IW stage uI uA uB I A kf rf hi B ri idx ihI ihA ihkf ihrf ihhi ihB ihri ihidx =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨dI1, dA1, dkf1, drf1, dhi1, dB1, dri1, Bnd1, vIdx1, hI1, hA1, hkf1, hrf1, hhi1, hB1, hri1, hok1, hidx1, rfl⟩
      rcases h2 with ⟨dI2, dA2, dkf2, drf2, dhi2, dB2, dri2, Bnd2, vIdx2, hI2, hA2, hkf2, hrf2, hhi2, hB2, hri2, hok2, hidx2, rfl⟩
      have := ihI hI1 hI2; subst this; have := ihA hA1 hA2; subst this
      have := ihkf hkf1 hkf2; subst this; have := ihrf hrf1 hrf2; subst this
      have := ihhi hhi1 hhi2; subst this; have := ihB hB1 hB2; subst this
      have := ihri hri1 hri2; subst this
      have hBnd := iwDescOk_unique hok1 hok2; subst hBnd
      have hvIdx := dyn_snd_eq (ihidx hidx1 hidx2); subst hvIdx; rfl
  | IWIntro stage uI uA uB I A kf rf hi B ri idx a cf ci ihI ihA ihkf ihrf ihhi ihB ihri ihidx iha ihcf ihci =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨dI1, dA1, dkf1, drf1, dhi1, dB1, dri1, Bnd1, vIdx1, va1, vcf1, vci1,
        hI1, hA1, hkf1, hrf1, hhi1, hB1, hri1, hok1, hidx1, ha1, hcf1, hci1, rfl⟩
      rcases h2 with ⟨dI2, dA2, dkf2, drf2, dhi2, dB2, dri2, Bnd2, vIdx2, va2, vcf2, vci2,
        hI2, hA2, hkf2, hrf2, hhi2, hB2, hri2, hok2, hidx2, ha2, hcf2, hci2, rfl⟩
      have := ihI hI1 hI2; subst this; have := ihA hA1 hA2; subst this
      have := ihkf hkf1 hkf2; subst this; have := ihrf hrf1 hrf2; subst this
      have := ihhi hhi1 hhi2; subst this; have := ihB hB1 hB2; subst this
      have := ihri hri1 hri2; subst this
      have hBnd := iwDescOk_unique hok1 hok2; subst hBnd
      have hvIdx := dyn_snd_eq (ihidx hidx1 hidx2); subst hvIdx
      have hva := dyn_snd_eq (iha ha1 ha2); subst hva
      have hvcf := dyn_snd_eq (ihcf hcf1 hcf2); subst hvcf
      have hvci := dyn_snd_eq (ihci hci1 hci2); subst hvci; rfl
  | IWRec stage uI uA uB w I A kf rf hi B ri idx P st x ihI ihA ihkf ihrf ihhi ihB ihri ihidx ihP ihst ihx =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hw, dI1, dA1, dkf1, drf1, dhi1, dB1, dri1, Bnd1, vIdx1, vP1,
        hI1, hA1, hkf1, hrf1, hhi1, hB1, hri1, hok1, hidx1, hP1, vst1, vx1, hst1, hx1, rfl⟩
      rcases h2 with ⟨_, dI2, dA2, dkf2, drf2, dhi2, dB2, dri2, Bnd2, vIdx2, vP2,
        hI2, hA2, hkf2, hrf2, hhi2, hB2, hri2, hok2, hidx2, hP2, vst2, vx2, hst2, hx2, rfl⟩
      have := ihI hI1 hI2; subst this; have := ihA hA1 hA2; subst this
      have := ihkf hkf1 hkf2; subst this; have := ihrf hrf1 hrf2; subst this
      have := ihhi hhi1 hhi2; subst this; have := ihB hB1 hB2; subst this
      have := ihri hri1 hri2; subst this
      have hBnd := iwDescOk_unique hok1 hok2; subst hBnd
      have hvIdx := dyn_snd_eq (ihidx hidx1 hidx2); subst hvIdx
      have hvP := dyn_snd_eq (ihP hP1 hP2); subst hvP
      have hvst := dyn_snd_eq (ihst hst1 hst2); subst hvst
      have hvx := dyn_snd_eq (ihx hx1 hx2); subst hvx; rfl
  | IdF u A a b ihA iha ihb =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu, vA1, va1, vb1, hA1, ha1, hb1, rfl⟩
      rcases h2 with ⟨_, vA2, va2, vb2, hA2, ha2, hb2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hva := dyn_snd_eq (iha ha1 ha2); subst hva
      have hvb := dyn_snd_eq (ihb hb1 hb2); subst hvb; rfl
  | ReflF u A a ihA iha =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu, vA1, va1, hA1, ha1, rfl⟩
      rcases h2 with ⟨_, vA2, va2, hA2, ha2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hva := dyn_snd_eq (iha ha1 ha2); subst hva; rfl
  | Jf u w A a P d0 y p ihA iha ihP ihd0 ihy ihp =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu, hw, vA1, va1, vP1, hA1, ha1, hP1, vd01, vy1, vp1, hd01, hy1, hp1, rfl⟩
      rcases h2 with ⟨_, _, vA2, va2, vP2, hA2, ha2, hP2, vd02, vy2, vp2, hd02, hy2, hp2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hva := dyn_snd_eq (iha ha1 ha2); subst hva
      have hvP := dyn_snd_eq (ihP hP1 hP2); subst hvP
      have hvd0 := dyn_snd_eq (ihd0 hd01 hd02); subst hvd0
      have hvy := dyn_snd_eq (ihy hy1 hy2); subst hvy
      have hvp := dyn_snd_eq (ihp hp1 hp2); subst hvp; rfl
  | EqS u A a b ihA iha ihb =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu, vA1, va1, vb1, hA1, ha1, hb1, rfl⟩
      rcases h2 with ⟨_, vA2, va2, vb2, hA2, ha2, hb2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hva := dyn_snd_eq (iha ha1 ha2); subst hva
      have hvb := dyn_snd_eq (ihb hb1 hb2); subst hvb; rfl
  | ReflS u A a ihA iha =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu, vA1, va1, hA1, ha1, rfl⟩
      rcases h2 with ⟨_, vA2, va2, hA2, ha2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hva := dyn_snd_eq (iha ha1 ha2); subst hva; rfl
  | Js u w A a P d0 y p ihA iha ihP ihd0 ihy ihp =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu, hw, vA1, va1, vP1, hA1, ha1, hP1, vd01, vy1, vp1, hd01, hy1, hp1, rfl⟩
      rcases h2 with ⟨_, _, vA2, va2, vP2, hA2, ha2, hP2, vd02, vy2, vp2, hd02, hy2, hp2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hva := dyn_snd_eq (iha ha1 ha2); subst hva
      have hvP := dyn_snd_eq (ihP hP1 hP2); subst hvP
      have hvd0 := dyn_snd_eq (ihd0 hd01 hd02); subst hvd0
      have hvy := dyn_snd_eq (ihy hy1 hy2); subst hvy
      have hvp := dyn_snd_eq (ihp hp1 hp2); subst hvp; rfl
  | Ks u w A a P d0 e ihA iha ihP ihd0 ihe =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hu, hw, vA1, va1, vP1, hA1, ha1, hP1, vd01, ve1, hd01, he1, rfl⟩
      rcases h2 with ⟨_, _, vA2, va2, vP2, hA2, ha2, hP2, vd02, ve2, hd02, he2, rfl⟩
      have hvA := dyn_snd_eq (ihA hA1 hA2); subst hvA
      have hva := dyn_snd_eq (iha ha1 ha2); subst hva
      have hvP := dyn_snd_eq (ihP hP1 hP2); subst hvP
      have hvd0 := dyn_snd_eq (ihd0 hd01 hd02); subst hvd0
      have hve := dyn_snd_eq (ihe he1 he2); subst hve; rfl
  | Word64 => intro _ _ _ h1 h2; rw [h1, h2]
  | W64Lit _ => intro _ _ _ h1 h2; rw [h1, h2]
  | WordSlice => intro _ _ _ h1 h2; rw [h1, h2]
  | WordSliceLit ws =>
      intro _ _ _ h1 h2; rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, rfl⟩; rfl
  | VmState => intro _ _ _ h1 h2; rw [h1, h2]
  | MkVmState pc st regs mem ihpc ihst ihregs ihmem =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨vpc1, vst1, vr1, vm1, hpc1, hst1, hr1, hm1, rfl⟩
      rcases h2 with ⟨vpc2, vst2, vr2, vm2, hpc2, hst2, hr2, hm2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihpc hpc1 hpc2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihst hst1 hst2)); subst this
      have hvr : vr1 = vr2 := funext fun k => ULift.up.inj (dyn_snd_eq (ihregs k (hr1 k) (hr2 k)))
      subst hvr
      have := ULift.up.inj (dyn_snd_eq (ihmem hm1 hm2)); subst this; rfl
  | VmPc s ihs =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vs1, hs1, rfl⟩; rcases h2 with ⟨vs2, hs2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihs hs1 hs2)); subst this; rfl
  | VmStatus s ihs =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vs1, hs1, rfl⟩; rcases h2 with ⟨vs2, hs2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihs hs1 hs2)); subst this; rfl
  | VmReg _ s ihs =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vs1, hs1, rfl⟩; rcases h2 with ⟨vs2, hs2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihs hs1 hs2)); subst this; rfl
  | VmMem s ihs =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vs1, hs1, rfl⟩; rcases h2 with ⟨vs2, hs2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihs hs1 hs2)); subst this; rfl
  | W64Alu1 op a iha =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨va1, ha1, rfl⟩; rcases h2 with ⟨va2, ha2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (iha ha1 ha2)); subst this; rfl
  | W64Alu2 op a b iha ihb =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨va1, vb1, ha1, hb1, rfl⟩; rcases h2 with ⟨va2, vb2, ha2, hb2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (iha ha1 ha2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihb hb1 hb2)); subst this; rfl
  | W64Alu3 op a b c iha ihb ihc =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨va1, vb1, vc1, ha1, hb1, hc1, rfl⟩
      rcases h2 with ⟨va2, vb2, vc2, ha2, hb2, hc2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (iha ha1 ha2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihb hb1 hb2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihc hc1 hc2)); subst this; rfl
  | W64BinRec w P base step g ihP ihb ihst ihg =>
      intro ρ d1 d2 h1 h2
      rcases h1 with ⟨hw, vP1, hP1, vb1, vst1, vg1, hb1, hst1, hg1, rfl⟩
      rcases h2 with ⟨_, vP2, hP2, vb2, vst2, vg2, hb2, hst2, hg2, rfl⟩
      have hvP := dyn_snd_eq (ihP hP1 hP2); subst hvP
      have hvb := dyn_snd_eq (ihb hb1 hb2); subst hvb
      have hvst := dyn_snd_eq (ihst hst1 hst2); subst hvst
      have hvg := ULift.up.inj (dyn_snd_eq (ihg hg1 hg2)); subst hvg; rfl
  | SliceLen s ihs =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vs1, hs1, rfl⟩; rcases h2 with ⟨vs2, hs2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihs hs1 hs2)); subst this; rfl
  | SliceGet s i ihs ihi =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vs1, vi1, hs1, hi1, rfl⟩; rcases h2 with ⟨vs2, vi2, hs2, hi2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihs hs1 hs2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihi hi1 hi2)); subst this; rfl
  | SliceSet s i v ihs ihi ihv =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vs1, vi1, vv1, hs1, hi1, hv1, rfl⟩
      rcases h2 with ⟨vs2, vi2, vv2, hs2, hi2, hv2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihs hs1 hs2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihi hi1 hi2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihv hv1 hv2)); subst this; rfl
  | SliceZero n ihn =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vn1, hn1, rfl⟩; rcases h2 with ⟨vn2, hn2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihn hn1 hn2)); subst this; rfl
  | SilVMStep p i s ihp ihi ihs =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vp1, vi1, vs1, hp1, hi1, hs1, rfl⟩
      rcases h2 with ⟨vp2, vi2, vs2, hp2, hi2, hs2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihp hp1 hp2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihi hi1 hi2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihs hs1 hs2)); subst this; rfl
  | SilVMExec p i s g ihp ihi ihs ihg =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vp1, vi1, vs1, vg1, hp1, hi1, hs1, hg1, rfl⟩
      rcases h2 with ⟨vp2, vi2, vs2, vg2, hp2, hi2, hs2, hg2, rfl⟩
      have := ULift.up.inj (dyn_snd_eq (ihp hp1 hp2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihi hi1 hi2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihs hs1 hs2)); subst this
      have := ULift.up.inj (dyn_snd_eq (ihg hg1 hg2)); subst this; rfl
  | Ax w op args ihargs =>
      intro _ _ _ h1 h2
      rcases h1 with ⟨vs1, hvs1, hax1⟩; rcases h2 with ⟨vs2, hvs2, hax2⟩
      have hvs : vs1 = vs2 := funext fun i => ihargs i (hvs1 i) (hvs2 i)
      subst hvs
      exact axDenotes_unique hax1 hax2

theorem tyDenotes_unique {ρ : Env} {u1 u2 : Nat} {A : Tm} {T1 T2 : SemTy}
    (h1 : TyDenotes ρ u1 A T1) (h2 : TyDenotes ρ u2 A T2) : T1 = T2 := by
  unfold TyDenotes at h1 h2
  split at h1 <;> split at h2
  · next hu1 hu2 =>
      rcases h1 with ⟨v1, hd1, rfl⟩; rcases h2 with ⟨v2, hd2, rfl⟩
      have heq := denotes_unique A hd1 hd2
      have hsort : semSort u1 = semSort u2 := congrArg Sigma.fst heq
      have hu : u1 = u2 := semSort_inj hu1 hu2 hsort
      subst hu
      have hv := dyn_snd_eq heq; rw [hv]
  · next hu1 hu2 =>
      split at h2
      · rcases h1 with ⟨v1, hd1, _⟩
        rcases h2 with ⟨hA, _⟩
        rcases hA with rfl | rfl <;> (rcases hd1 with ⟨h3, _⟩; exact False.elim (by omega))
      · exact False.elim h2
  · next hu1 hu2 =>
      split at h1
      · rcases h2 with ⟨v2, hd2, _⟩
        rcases h1 with ⟨hA, _⟩
        rcases hA with rfl | rfl <;> (rcases hd2 with ⟨h3, _⟩; exact False.elim (by omega))
      · exact False.elim h1
  · split at h1 <;> split at h2
    · rw [h1.2, h2.2]
    · exact False.elim h2
    · exact False.elim h1
    · exact False.elim h1

theorem tyInterp_unique {ρ : Env} {A : Tm} {T1 T2 : SemTy}
    (h1 : TyInterp ρ A T1) (h2 : TyInterp ρ A T2) : T1 = T2 := by
  rcases h1 with ⟨u1, h1⟩; rcases h2 with ⟨u2, h2⟩
  exact tyDenotes_unique h1 h2

/-! ## 6. De Bruijn Shifting & Substitution Invariance (`denotes_shift`, `denotes_subst`) -/

theorem Tm.shift_zero : ∀ (t : Tm) (c : Nat), t.shift 0 c = t
  | .Var k, c => by simp only [Tm.shift]; split <;> simp
  | .Sort _ _, _ | .Empty, _ | .Unit, _ | .Tt, _ | .Bool, _ | .BFalse, _ | .BTrue, _
  | .Nat, _ | .Zero, _ | .Word64, _ | .W64Lit _, _ | .WordSlice, _ | .WordSliceLit _, _
  | .VmState, _ => rfl
  | .Pi _ _ A B, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero B]
  | .Lam _ _ A B b, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero B, Tm.shift_zero b]
  | .App _ _ A B f a, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero B, Tm.shift_zero f, Tm.shift_zero a]
  | .Sigma _ _ A B, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero B]
  | .Pair _ _ A B a b, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero B, Tm.shift_zero a, Tm.shift_zero b]
  | .Fst _ _ A B p, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero B, Tm.shift_zero p]
  | .Snd _ _ A B p, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero B, Tm.shift_zero p]
  | .Lift _ _ A, c => by simp only [Tm.shift, Tm.shift_zero A]
  | .LiftIntro _ _ A x, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero x]
  | .LiftLower _ _ A e, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero e]
  | .EmptyRec _ P e, c => by simp only [Tm.shift, Tm.shift_zero P, Tm.shift_zero e]
  | .BoolRec _ P bf bt b, c => by simp only [Tm.shift, Tm.shift_zero P, Tm.shift_zero bf, Tm.shift_zero bt, Tm.shift_zero b]
  | .Succ n, c => by simp only [Tm.shift, Tm.shift_zero n]
  | .NatRec _ P z st n, c => by simp only [Tm.shift, Tm.shift_zero P, Tm.shift_zero z, Tm.shift_zero st, Tm.shift_zero n]
  | .IW _ _ _ _ I A kf rf hi B ri idx, c => by
      simp only [Tm.shift, Tm.shift_zero I, Tm.shift_zero A, Tm.shift_zero kf, Tm.shift_zero rf,
        Tm.shift_zero hi, Tm.shift_zero B, Tm.shift_zero ri, Tm.shift_zero idx]
  | .IWIntro _ _ _ _ I A kf rf hi B ri idx a cf ci, c => by
      simp only [Tm.shift, Tm.shift_zero I, Tm.shift_zero A, Tm.shift_zero kf, Tm.shift_zero rf,
        Tm.shift_zero hi, Tm.shift_zero B, Tm.shift_zero ri, Tm.shift_zero idx,
        Tm.shift_zero a, Tm.shift_zero cf, Tm.shift_zero ci]
  | .IWRec _ _ _ _ _ I A kf rf hi B ri idx P st x, c => by
      simp only [Tm.shift, Tm.shift_zero I, Tm.shift_zero A, Tm.shift_zero kf, Tm.shift_zero rf,
        Tm.shift_zero hi, Tm.shift_zero B, Tm.shift_zero ri, Tm.shift_zero idx,
        Tm.shift_zero P, Tm.shift_zero st, Tm.shift_zero x]
  | .IdF _ A a b, c | .EqS _ A a b, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero a, Tm.shift_zero b]
  | .ReflF _ A a, c | .ReflS _ A a, c => by simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero a]
  | .Jf _ _ A a P d0 y p, c | .Js _ _ A a P d0 y p, c => by
      simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero a, Tm.shift_zero P, Tm.shift_zero d0, Tm.shift_zero y, Tm.shift_zero p]
  | .Ks _ _ A a P d0 e, c => by
      simp only [Tm.shift, Tm.shift_zero A, Tm.shift_zero a, Tm.shift_zero P, Tm.shift_zero d0, Tm.shift_zero e]
  | .MkVmState pc st regs mem, c => by
      simp only [Tm.shift, Tm.shift_zero pc, Tm.shift_zero st, Tm.shift_zero mem]
      congr 1; funext i; exact Tm.shift_zero (regs i) c
  | .VmPc s, c | .VmStatus s, c | .VmReg _ s, c | .VmMem s, c
  | .W64Alu1 _ s, c | .SliceLen s, c | .SliceZero s, c => by simp only [Tm.shift, Tm.shift_zero s]
  | .W64Alu2 _ a b, c | .SliceGet a b, c => by simp only [Tm.shift, Tm.shift_zero a, Tm.shift_zero b]
  | .W64Alu3 _ a b e, c | .SliceSet a b e, c | .SilVMStep a b e, c => by
      simp only [Tm.shift, Tm.shift_zero a, Tm.shift_zero b, Tm.shift_zero e]
  | .W64BinRec _ P b st g, c | .SilVMExec P b st g, c => by
      simp only [Tm.shift, Tm.shift_zero P, Tm.shift_zero b, Tm.shift_zero st, Tm.shift_zero g]
  | .Ax _ _ args, c => by simp only [Tm.shift]; congr 1; funext i; exact Tm.shift_zero (args i) c

theorem Tm.shift_add : ∀ (t : Tm) (d1 d2 c : Nat),
    (t.shift d1 c).shift d2 c = t.shift (d1 + d2) c
  | .Var k, d1, d2, c => by
      by_cases h : k < c
      · simp [Tm.shift, h]
      · have h2 : ¬ (k + d1 < c) := by omega
        simp [Tm.shift, h, h2, Nat.add_assoc]
  | .Sort _ _, _, _, _ | .Empty, _, _, _ | .Unit, _, _, _ | .Tt, _, _, _ | .Bool, _, _, _
  | .BFalse, _, _, _ | .BTrue, _, _, _ | .Nat, _, _, _ | .Zero, _, _, _ | .Word64, _, _, _
  | .W64Lit _, _, _, _ | .WordSlice, _, _, _ | .WordSliceLit _, _, _, _ | .VmState, _, _, _ => rfl
  | .Pi _ _ A B, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add B]
  | .Lam _ _ A B b, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add B, Tm.shift_add b]
  | .App _ _ A B f a, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add B, Tm.shift_add f, Tm.shift_add a]
  | .Sigma _ _ A B, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add B]
  | .Pair _ _ A B a b, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add B, Tm.shift_add a, Tm.shift_add b]
  | .Fst _ _ A B p, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add B, Tm.shift_add p]
  | .Snd _ _ A B p, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add B, Tm.shift_add p]
  | .Lift _ _ A, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A]
  | .LiftIntro _ _ A x, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add x]
  | .LiftLower _ _ A e, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add e]
  | .EmptyRec _ P e, d1, d2, c => by simp only [Tm.shift, Tm.shift_add P, Tm.shift_add e]
  | .BoolRec _ P bf bt b, d1, d2, c => by simp only [Tm.shift, Tm.shift_add P, Tm.shift_add bf, Tm.shift_add bt, Tm.shift_add b]
  | .Succ n, d1, d2, c => by simp only [Tm.shift, Tm.shift_add n]
  | .NatRec _ P z st n, d1, d2, c => by simp only [Tm.shift, Tm.shift_add P, Tm.shift_add z, Tm.shift_add st, Tm.shift_add n]
  | .IW _ _ _ _ I A kf rf hi B ri idx, d1, d2, c => by
      simp only [Tm.shift, Tm.shift_add I, Tm.shift_add A, Tm.shift_add kf, Tm.shift_add rf,
        Tm.shift_add hi, Tm.shift_add B, Tm.shift_add ri, Tm.shift_add idx]
  | .IWIntro _ _ _ _ I A kf rf hi B ri idx a cf ci, d1, d2, c => by
      simp only [Tm.shift, Tm.shift_add I, Tm.shift_add A, Tm.shift_add kf, Tm.shift_add rf,
        Tm.shift_add hi, Tm.shift_add B, Tm.shift_add ri, Tm.shift_add idx,
        Tm.shift_add a, Tm.shift_add cf, Tm.shift_add ci]
  | .IWRec _ _ _ _ _ I A kf rf hi B ri idx P st x, d1, d2, c => by
      simp only [Tm.shift, Tm.shift_add I, Tm.shift_add A, Tm.shift_add kf, Tm.shift_add rf,
        Tm.shift_add hi, Tm.shift_add B, Tm.shift_add ri, Tm.shift_add idx,
        Tm.shift_add P, Tm.shift_add st, Tm.shift_add x]
  | .IdF _ A a b, d1, d2, c | .EqS _ A a b, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add a, Tm.shift_add b]
  | .ReflF _ A a, d1, d2, c | .ReflS _ A a, d1, d2, c => by simp only [Tm.shift, Tm.shift_add A, Tm.shift_add a]
  | .Jf _ _ A a P d0 y p, d1, d2, c | .Js _ _ A a P d0 y p, d1, d2, c => by
      simp only [Tm.shift, Tm.shift_add A, Tm.shift_add a, Tm.shift_add P, Tm.shift_add d0, Tm.shift_add y, Tm.shift_add p]
  | .Ks _ _ A a P d0 e, d1, d2, c => by
      simp only [Tm.shift, Tm.shift_add A, Tm.shift_add a, Tm.shift_add P, Tm.shift_add d0, Tm.shift_add e]
  | .MkVmState pc st regs mem, d1, d2, c => by
      simp only [Tm.shift, Tm.shift_add pc, Tm.shift_add st, Tm.shift_add mem]
      congr 1; funext i; exact Tm.shift_add (regs i) d1 d2 c
  | .VmPc s, d1, d2, c | .VmStatus s, d1, d2, c | .VmReg _ s, d1, d2, c | .VmMem s, d1, d2, c
  | .W64Alu1 _ s, d1, d2, c | .SliceLen s, d1, d2, c | .SliceZero s, d1, d2, c => by simp only [Tm.shift, Tm.shift_add s]
  | .W64Alu2 _ a b, d1, d2, c | .SliceGet a b, d1, d2, c => by simp only [Tm.shift, Tm.shift_add a, Tm.shift_add b]
  | .W64Alu3 _ a b e, d1, d2, c | .SliceSet a b e, d1, d2, c | .SilVMStep a b e, d1, d2, c => by
      simp only [Tm.shift, Tm.shift_add a, Tm.shift_add b, Tm.shift_add e]
  | .W64BinRec _ P b st g, d1, d2, c | .SilVMExec P b st g, d1, d2, c => by
      simp only [Tm.shift, Tm.shift_add P, Tm.shift_add b, Tm.shift_add st, Tm.shift_add g]
  | .Ax _ _ args, d1, d2, c => by simp only [Tm.shift]; congr 1; funext i; exact Tm.shift_add (args i) d1 d2 c

private theorem list_getElem?_shift (ρ1 δ ρ2 : Env) (k : Nat) :
    (ρ1 ++ ρ2)[k]? = (ρ1 ++ δ ++ ρ2)[if k < ρ1.length then k else k + δ.length]? := by
  by_cases h : k < ρ1.length
  · simp only [h, ↓reduceIte, List.append_assoc, List.getElem?_append_left h]
  · simp only [h, ↓reduceIte, List.append_assoc]
    have hge : ρ1.length ≤ k := Nat.le_of_not_lt h
    rw [List.getElem?_append_right hge]
    have hge1 : ρ1.length ≤ k + δ.length := by omega
    rw [List.getElem?_append_right hge1]
    have hge2 : δ.length ≤ k + δ.length - ρ1.length := by omega
    rw [List.getElem?_append_right hge2]
    congr 1; omega

private theorem shift_eq_sort3_iff (t : Tm) (d c : Nat) (s : Stage) :
    t.shift d c = .Sort s 3 ↔ t = .Sort s 3 := by
  cases t with
  | Var k => simp only [Tm.shift]; split <;> simp
  | _ => simp [Tm.shift]

theorem denotes_shift : ∀ (t : Tm) (ρ1 δ ρ2 : Env) (d : Dyn),
    Denotes (ρ1 ++ ρ2) t d ↔ Denotes (ρ1 ++ δ ++ ρ2) (t.shift δ.length ρ1.length) d
  | .Var k, ρ1, δ, ρ2, d => by
      simp only [Tm.shift]
      by_cases h : k < ρ1.length
      · simp only [h, ↓reduceIte, Denotes]
        have := list_getElem?_shift ρ1 δ ρ2 k; simp only [h, ↓reduceIte] at this; rw [this]
      · simp only [h, ↓reduceIte, Denotes]
        have := list_getElem?_shift ρ1 δ ρ2 k; simp only [h, ↓reduceIte] at this; rw [this]
  | .Sort _ _, _, _, _, _ | .Empty, _, _, _, _ | .Unit, _, _, _, _ | .Tt, _, _, _, _
  | .Bool, _, _, _, _ | .BFalse, _, _, _, _ | .BTrue, _, _, _, _ | .Nat, _, _, _, _
  | .Zero, _, _, _, _ | .Word64, _, _, _, _ | .W64Lit _, _, _, _, _ | .WordSlice, _, _, _, _
  | .WordSliceLit _, _, _, _, _ | .VmState, _, _, _, _ => Iff.rfl
  | .Pi u1 u2 A B, ρ1, δ, ρ2, d => by
      simp only [Tm.shift, Denotes]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA => exists_congr fun TB => ?_
      refine and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr ?_ Iff.rfl)
      refine forall_congr' fun a => exists_congr fun vB => and_congr ?_ Iff.rfl
      exact denotes_shift B (⟨decodeTy u1 vA, a⟩ :: ρ1) δ ρ2 _
  | .Lam u1 u2 A B b, ρ1, δ, ρ2, d => by
      simp only [Tm.shift, Denotes]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA =>
        exists_congr fun TB => exists_congr fun hTB => exists_congr fun f => ?_
      refine and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr ?_ (and_congr ?_ Iff.rfl))
      · split
        · refine forall_congr' fun a => exists_congr fun vB => and_congr ?_ Iff.rfl
          exact denotes_shift B (⟨decodeTy u1 vA, a⟩ :: ρ1) δ ρ2 _
        · simp only [shift_eq_sort3_iff]
      · exact forall_congr' fun a => denotes_shift b (⟨decodeTy u1 vA, a⟩ :: ρ1) δ ρ2 _
  | .App u1 u2 A B f a, ρ1, δ, ρ2, d => by
      simp only [Tm.shift, Denotes]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA =>
        exists_congr fun TB => exists_congr fun hTB => exists_congr fun vf => exists_congr fun va => ?_
      refine and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr ?_ (and_congr (denotes_shift f ρ1 δ ρ2 _) (and_congr (denotes_shift a ρ1 δ ρ2 _) Iff.rfl)))
      split
      · refine forall_congr' fun x => exists_congr fun vB => and_congr ?_ Iff.rfl
        exact denotes_shift B (⟨decodeTy u1 vA, x⟩ :: ρ1) δ ρ2 _
      · simp only [shift_eq_sort3_iff]
  | .Sigma u1 u2 A B, ρ1, δ, ρ2, d => by
      simp only [Tm.shift, Denotes]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA => exists_congr fun TB => ?_
      refine and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr ?_ Iff.rfl)
      refine forall_congr' fun a => exists_congr fun vB => and_congr ?_ Iff.rfl
      exact denotes_shift B (⟨decodeTy u1 vA, a⟩ :: ρ1) δ ρ2 _
  | .Pair u1 u2 A B a b, ρ1, δ, ρ2, d => by
      simp only [Tm.shift, Denotes]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA =>
        exists_congr fun TB => exists_congr fun hTB => exists_congr fun va => exists_congr fun vb => ?_
      refine and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr ?_ (and_congr (denotes_shift a ρ1 δ ρ2 _) (and_congr (denotes_shift b ρ1 δ ρ2 _) Iff.rfl)))
      refine forall_congr' fun x => exists_congr fun vB => and_congr ?_ Iff.rfl
      exact denotes_shift B (⟨decodeTy u1 vA, x⟩ :: ρ1) δ ρ2 _
  | .Fst u1 u2 A B p, ρ1, δ, ρ2, d => by
      simp only [Tm.shift, Denotes]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA =>
        exists_congr fun TB => exists_congr fun vp => ?_
      refine and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr ?_ (and_congr (denotes_shift p ρ1 δ ρ2 _) Iff.rfl))
      refine forall_congr' fun x => exists_congr fun vB => and_congr ?_ Iff.rfl
      exact denotes_shift B (⟨decodeTy u1 vA, x⟩ :: ρ1) δ ρ2 _
  | .Snd u1 u2 A B p, ρ1, δ, ρ2, d => by
      simp only [Tm.shift, Denotes]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA =>
        exists_congr fun TB => exists_congr fun hTB => exists_congr fun vp => ?_
      refine and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr ?_ (and_congr (denotes_shift p ρ1 δ ρ2 _) Iff.rfl))
      refine forall_congr' fun x => exists_congr fun vB => and_congr ?_ Iff.rfl
      exact denotes_shift B (⟨decodeTy u1 vA, x⟩ :: ρ1) δ ρ2 _
  | .Lift _ _ A, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr (denotes_shift A ρ1 δ ρ2 _) Iff.rfl
  | .LiftIntro _ _ A x, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr (denotes_shift x ρ1 δ ρ2 _) Iff.rfl)
  | .LiftLower _ _ A e, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr (denotes_shift e ρ1 δ ρ2 _) Iff.rfl)
  | .EmptyRec _ P e, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift P ρ1 δ ρ2 _) (and_congr (denotes_shift e ρ1 δ ρ2 _) Iff.rfl)
  | .BoolRec _ P bf bt b, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift P ρ1 δ ρ2 _) (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
          and_congr (denotes_shift bf ρ1 δ ρ2 _) (and_congr (denotes_shift bt ρ1 δ ρ2 _) (and_congr (denotes_shift b ρ1 δ ρ2 _) Iff.rfl)))
  | .Succ n, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => and_congr (denotes_shift n ρ1 δ ρ2 _) Iff.rfl
  | .NatRec _ P z st n, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift P ρ1 δ ρ2 _) (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
          and_congr (denotes_shift z ρ1 δ ρ2 _) (and_congr (denotes_shift st ρ1 δ ρ2 _) (and_congr (denotes_shift n ρ1 δ ρ2 _) Iff.rfl)))
  | .IW _ _ _ _ I A kf rf hi B ri idx, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift I ρ1 δ ρ2 _) (and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr (denotes_shift kf ρ1 δ ρ2 _)
          (and_congr (denotes_shift rf ρ1 δ ρ2 _) (and_congr (denotes_shift hi ρ1 δ ρ2 _) (and_congr (denotes_shift B ρ1 δ ρ2 _)
            (and_congr (denotes_shift ri ρ1 δ ρ2 _) (and_congr Iff.rfl (and_congr (denotes_shift idx ρ1 δ ρ2 _) Iff.rfl))))))))
  | .IWIntro _ _ _ _ I A kf rf hi B ri idx a cf ci, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift I ρ1 δ ρ2 _) (and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr (denotes_shift kf ρ1 δ ρ2 _)
          (and_congr (denotes_shift rf ρ1 δ ρ2 _) (and_congr (denotes_shift hi ρ1 δ ρ2 _) (and_congr (denotes_shift B ρ1 δ ρ2 _)
            (and_congr (denotes_shift ri ρ1 δ ρ2 _) (and_congr Iff.rfl (and_congr (denotes_shift idx ρ1 δ ρ2 _)
              (and_congr (denotes_shift a ρ1 δ ρ2 _) (and_congr (denotes_shift cf ρ1 δ ρ2 _) (and_congr (denotes_shift ci ρ1 δ ρ2 _) Iff.rfl)))))))))))
  | .IWRec _ _ _ _ _ I A kf rf hi B ri idx P st x, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift I ρ1 δ ρ2 _) (and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr (denotes_shift kf ρ1 δ ρ2 _)
          (and_congr (denotes_shift rf ρ1 δ ρ2 _) (and_congr (denotes_shift hi ρ1 δ ρ2 _) (and_congr (denotes_shift B ρ1 δ ρ2 _)
            (and_congr (denotes_shift ri ρ1 δ ρ2 _) (and_congr Iff.rfl (and_congr (denotes_shift idx ρ1 δ ρ2 _)
              (and_congr (denotes_shift P ρ1 δ ρ2 _) (exists_congr fun _ => exists_congr fun _ =>
                and_congr (denotes_shift st ρ1 δ ρ2 _) (and_congr (denotes_shift x ρ1 δ ρ2 _) Iff.rfl)))))))))))
  | .IdF _ A a b, ρ1, δ, ρ2, _ | .EqS _ A a b, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr (denotes_shift a ρ1 δ ρ2 _) (and_congr (denotes_shift b ρ1 δ ρ2 _) Iff.rfl))
  | .ReflF _ A a, ρ1, δ, ρ2, _ | .ReflS _ A a, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr (denotes_shift a ρ1 δ ρ2 _) Iff.rfl)
  | .Jf _ _ A a P d0 y p, ρ1, δ, ρ2, _ | .Js _ _ A a P d0 y p, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr (denotes_shift a ρ1 δ ρ2 _) (and_congr (denotes_shift P ρ1 δ ρ2 _)
          (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
            and_congr (denotes_shift d0 ρ1 δ ρ2 _) (and_congr (denotes_shift y ρ1 δ ρ2 _) (and_congr (denotes_shift p ρ1 δ ρ2 _) Iff.rfl)))))
  | .Ks _ _ A a P d0 e, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift A ρ1 δ ρ2 _) (and_congr (denotes_shift a ρ1 δ ρ2 _) (and_congr (denotes_shift P ρ1 δ ρ2 _)
          (exists_congr fun _ => exists_congr fun _ =>
            and_congr (denotes_shift d0 ρ1 δ ρ2 _) (and_congr (denotes_shift e ρ1 δ ρ2 _) Iff.rfl))))
  | .MkVmState pc st regs mem, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift pc ρ1 δ ρ2 _) (and_congr (denotes_shift st ρ1 δ ρ2 _)
          (and_congr (forall_congr' fun k => denotes_shift (regs k) ρ1 δ ρ2 _) (and_congr (denotes_shift mem ρ1 δ ρ2 _) Iff.rfl)))
  | .VmPc s, ρ1, δ, ρ2, _ | .VmStatus s, ρ1, δ, ρ2, _ | .VmReg _ s, ρ1, δ, ρ2, _ | .VmMem s, ρ1, δ, ρ2, _
  | .W64Alu1 _ s, ρ1, δ, ρ2, _ | .SliceLen s, ρ1, δ, ρ2, _ | .SliceZero s, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => and_congr (denotes_shift s ρ1 δ ρ2 _) Iff.rfl
  | .W64Alu2 _ a b, ρ1, δ, ρ2, _ | .SliceGet a b, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift a ρ1 δ ρ2 _) (and_congr (denotes_shift b ρ1 δ ρ2 _) Iff.rfl)
  | .W64Alu3 _ a b c, ρ1, δ, ρ2, _ | .SliceSet a b c, ρ1, δ, ρ2, _ | .SilVMStep a b c, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift a ρ1 δ ρ2 _) (and_congr (denotes_shift b ρ1 δ ρ2 _) (and_congr (denotes_shift c ρ1 δ ρ2 _) Iff.rfl))
  | .W64BinRec _ P b st g, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift P ρ1 δ ρ2 _) (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
          and_congr (denotes_shift b ρ1 δ ρ2 _) (and_congr (denotes_shift st ρ1 δ ρ2 _) (and_congr (denotes_shift g ρ1 δ ρ2 _) Iff.rfl)))
  | .SilVMExec p i s g, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_shift p ρ1 δ ρ2 _) (and_congr (denotes_shift i ρ1 δ ρ2 _)
          (and_congr (denotes_shift s ρ1 δ ρ2 _) (and_congr (denotes_shift g ρ1 δ ρ2 _) Iff.rfl)))
  | .Ax _ _ args, ρ1, δ, ρ2, _ => by
      simp only [Tm.shift, Denotes]
      exact exists_congr fun _ => and_congr (forall_congr' fun i => denotes_shift (args i) ρ1 δ ρ2 _) Iff.rfl

theorem denotes_shift1 {ρ : Env} {t : Tm} {x d : Dyn} :
    Denotes ρ t d ↔ Denotes (x :: ρ) (t.shift 1 0) d :=
  denotes_shift t [] [x] ρ d

theorem tyDenotes_shift {ρ1 δ ρ2 : Env} {u : Nat} {A : Tm} {T : SemTy} :
    TyDenotes (ρ1 ++ ρ2) u A T ↔ TyDenotes (ρ1 ++ δ ++ ρ2) u (A.shift δ.length ρ1.length) T := by
  unfold TyDenotes
  split
  · exact exists_congr fun v => and_congr (denotes_shift A ρ1 δ ρ2 _) Iff.rfl
  · split
    · simp only [shift_eq_sort3_iff]
    · exact Iff.rfl

theorem tyInterp_shift {ρ1 δ ρ2 : Env} {A : Tm} {T : SemTy} :
    TyInterp (ρ1 ++ ρ2) A T ↔ TyInterp (ρ1 ++ δ ++ ρ2) (A.shift δ.length ρ1.length) T :=
  exists_congr fun _ => tyDenotes_shift

private theorem subst_eq_sort3_iff {ρ2 : Env} {s : Tm} {ds : Dyn} (hs : Denotes ρ2 s ds)
    (t : Tm) (n : Nat) (st : Stage) :
    t.subst (s.shift n 0) n = .Sort st 3 ↔ t = .Sort st 3 := by
  cases t with
  | Var j =>
      simp only [Tm.subst]
      by_cases h1 : j < n
      · simp [h1]
      · by_cases h2 : j = n
        · subst h2
          simp only [Nat.lt_irrefl, ↓reduceIte, shift_eq_sort3_iff]
          constructor
          · intro hEq; subst hEq; rcases hs with ⟨h3, _⟩; exact False.elim (by omega)
          · intro h; cases h
        · simp [h1, h2]
  | _ => simp [Tm.subst]

theorem denotes_subst : ∀ (t : Tm) (ρ1 ρ2 : Env) (s : Tm) (ds : Dyn),
    Denotes ρ2 s ds →
    ∀ (d : Dyn), Denotes (ρ1 ++ ds :: ρ2) t d ↔ Denotes (ρ1 ++ ρ2) (t.subst (s.shift ρ1.length 0) ρ1.length) d
  | .Var j, ρ1, ρ2, s, ds, hs, d => by
      simp only [Tm.subst]
      by_cases hlt : j < ρ1.length
      · simp only [hlt, ↓reduceIte, Denotes]
        rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · by_cases heq : j = ρ1.length
        · subst heq
          simp only [hlt, ↓reduceIte, Denotes]
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          simp only [List.getElem?_cons_zero]
          have hsh : Denotes ρ2 s d ↔ Denotes (ρ1 ++ ρ2) (s.shift ρ1.length 0) d :=
            denotes_shift s [] ρ1 ρ2 d
          rw [← hsh]
          constructor
          · intro h; cases Option.some.inj h; exact hs
          · intro hd; rw [denotes_unique s hs hd]
        · simp only [hlt, ↓reduceIte, heq, Denotes]
          have hge1 : ρ1.length ≤ j := by omega
          have hge2 : ρ1.length ≤ j - 1 := by omega
          rw [List.getElem?_append_right hge1, List.getElem?_append_right hge2]
          have hsub : j - ρ1.length = (j - 1 - ρ1.length) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
  | .Sort _ _, _, _, _, _, _, _ | .Empty, _, _, _, _, _, _ | .Unit, _, _, _, _, _, _ | .Tt, _, _, _, _, _, _
  | .Bool, _, _, _, _, _, _ | .BFalse, _, _, _, _, _, _ | .BTrue, _, _, _, _, _, _ | .Nat, _, _, _, _, _, _
  | .Zero, _, _, _, _, _, _ | .Word64, _, _, _, _, _, _ | .W64Lit _, _, _, _, _, _, _ | .WordSlice, _, _, _, _, _, _
  | .WordSliceLit _, _, _, _, _, _, _ | .VmState, _, _, _, _, _, _ => Iff.rfl
  | .Pi u1 u2 A B, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes, Tm.shift_add]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA => exists_congr fun TB => ?_
      refine and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr ?_ Iff.rfl)
      refine forall_congr' fun a => exists_congr fun vB => and_congr ?_ Iff.rfl
      exact denotes_subst B (⟨decodeTy u1 vA, a⟩ :: ρ1) ρ2 s ds hs _
  | .Lam u1 u2 A B b, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes, Tm.shift_add]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA =>
        exists_congr fun TB => exists_congr fun hTB => exists_congr fun f => ?_
      refine and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr ?_ (and_congr ?_ Iff.rfl))
      · split
        · refine forall_congr' fun a => exists_congr fun vB => and_congr ?_ Iff.rfl
          exact denotes_subst B (⟨decodeTy u1 vA, a⟩ :: ρ1) ρ2 s ds hs _
        · simp only [subst_eq_sort3_iff hs]
      · exact forall_congr' fun a => denotes_subst b (⟨decodeTy u1 vA, a⟩ :: ρ1) ρ2 s ds hs _
  | .App u1 u2 A B f a, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes, Tm.shift_add]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA =>
        exists_congr fun TB => exists_congr fun hTB => exists_congr fun vf => exists_congr fun va => ?_
      refine and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr ?_ (and_congr (denotes_subst f ρ1 ρ2 s ds hs _) (and_congr (denotes_subst a ρ1 ρ2 s ds hs _) Iff.rfl)))
      split
      · refine forall_congr' fun x => exists_congr fun vB => and_congr ?_ Iff.rfl
        exact denotes_subst B (⟨decodeTy u1 vA, x⟩ :: ρ1) ρ2 s ds hs _
      · simp only [subst_eq_sort3_iff hs]
  | .Sigma u1 u2 A B, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes, Tm.shift_add]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA => exists_congr fun TB => ?_
      refine and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr ?_ Iff.rfl)
      refine forall_congr' fun a => exists_congr fun vB => and_congr ?_ Iff.rfl
      exact denotes_subst B (⟨decodeTy u1 vA, a⟩ :: ρ1) ρ2 s ds hs _
  | .Pair u1 u2 A B a b, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes, Tm.shift_add]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA =>
        exists_congr fun TB => exists_congr fun hTB => exists_congr fun va => exists_congr fun vb => ?_
      refine and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr ?_ (and_congr (denotes_subst a ρ1 ρ2 s ds hs _) (and_congr (denotes_subst b ρ1 ρ2 s ds hs _) Iff.rfl)))
      refine forall_congr' fun x => exists_congr fun vB => and_congr ?_ Iff.rfl
      exact denotes_subst B (⟨decodeTy u1 vA, x⟩ :: ρ1) ρ2 s ds hs _
  | .Fst u1 u2 A B p, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes, Tm.shift_add]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA =>
        exists_congr fun TB => exists_congr fun vp => ?_
      refine and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr ?_ (and_congr (denotes_subst p ρ1 ρ2 s ds hs _) Iff.rfl))
      refine forall_congr' fun x => exists_congr fun vB => and_congr ?_ Iff.rfl
      exact denotes_subst B (⟨decodeTy u1 vA, x⟩ :: ρ1) ρ2 s ds hs _
  | .Snd u1 u2 A B p, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes, Tm.shift_add]
      refine exists_congr fun hu1 => exists_congr fun hu2 => exists_congr fun vA =>
        exists_congr fun TB => exists_congr fun hTB => exists_congr fun vp => ?_
      refine and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr ?_ (and_congr (denotes_subst p ρ1 ρ2 s ds hs _) Iff.rfl))
      refine forall_congr' fun x => exists_congr fun vB => and_congr ?_ Iff.rfl
      exact denotes_subst B (⟨decodeTy u1 vA, x⟩ :: ρ1) ρ2 s ds hs _
  | .Lift _ _ A, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst A ρ1 ρ2 s ds hs _) Iff.rfl
  | .LiftIntro _ _ A x, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr (denotes_subst x ρ1 ρ2 s ds hs _) Iff.rfl)
  | .LiftLower _ _ A e, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr (denotes_subst e ρ1 ρ2 s ds hs _) Iff.rfl)
  | .EmptyRec _ P e, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst P ρ1 ρ2 s ds hs _) (and_congr (denotes_subst e ρ1 ρ2 s ds hs _) Iff.rfl)
  | .BoolRec _ P bf bt b, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst P ρ1 ρ2 s ds hs _) (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
          and_congr (denotes_subst bf ρ1 ρ2 s ds hs _) (and_congr (denotes_subst bt ρ1 ρ2 s ds hs _) (and_congr (denotes_subst b ρ1 ρ2 s ds hs _) Iff.rfl)))
  | .Succ n, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => and_congr (denotes_subst n ρ1 ρ2 s ds hs _) Iff.rfl
  | .NatRec _ P z st n, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst P ρ1 ρ2 s ds hs _) (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
          and_congr (denotes_subst z ρ1 ρ2 s ds hs _) (and_congr (denotes_subst st ρ1 ρ2 s ds hs _) (and_congr (denotes_subst n ρ1 ρ2 s ds hs _) Iff.rfl)))
  | .IW _ _ _ _ I A kf rf hi B ri idx, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst I ρ1 ρ2 s ds hs _) (and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr (denotes_subst kf ρ1 ρ2 s ds hs _)
          (and_congr (denotes_subst rf ρ1 ρ2 s ds hs _) (and_congr (denotes_subst hi ρ1 ρ2 s ds hs _) (and_congr (denotes_subst B ρ1 ρ2 s ds hs _)
            (and_congr (denotes_subst ri ρ1 ρ2 s ds hs _) (and_congr Iff.rfl (and_congr (denotes_subst idx ρ1 ρ2 s ds hs _) Iff.rfl))))))))
  | .IWIntro _ _ _ _ I A kf rf hi B ri idx a cf ci, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst I ρ1 ρ2 s ds hs _) (and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr (denotes_subst kf ρ1 ρ2 s ds hs _)
          (and_congr (denotes_subst rf ρ1 ρ2 s ds hs _) (and_congr (denotes_subst hi ρ1 ρ2 s ds hs _) (and_congr (denotes_subst B ρ1 ρ2 s ds hs _)
            (and_congr (denotes_subst ri ρ1 ρ2 s ds hs _) (and_congr Iff.rfl (and_congr (denotes_subst idx ρ1 ρ2 s ds hs _)
              (and_congr (denotes_subst a ρ1 ρ2 s ds hs _) (and_congr (denotes_subst cf ρ1 ρ2 s ds hs _) (and_congr (denotes_subst ci ρ1 ρ2 s ds hs _) Iff.rfl)))))))))))
  | .IWRec _ _ _ _ _ I A kf rf hi B ri idx P st x, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst I ρ1 ρ2 s ds hs _) (and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr (denotes_subst kf ρ1 ρ2 s ds hs _)
          (and_congr (denotes_subst rf ρ1 ρ2 s ds hs _) (and_congr (denotes_subst hi ρ1 ρ2 s ds hs _) (and_congr (denotes_subst B ρ1 ρ2 s ds hs _)
            (and_congr (denotes_subst ri ρ1 ρ2 s ds hs _) (and_congr Iff.rfl (and_congr (denotes_subst idx ρ1 ρ2 s ds hs _)
              (and_congr (denotes_subst P ρ1 ρ2 s ds hs _) (exists_congr fun _ => exists_congr fun _ =>
                and_congr (denotes_subst st ρ1 ρ2 s ds hs _) (and_congr (denotes_subst x ρ1 ρ2 s ds hs _) Iff.rfl)))))))))))
  | .IdF _ A a b, ρ1, ρ2, s, ds, hs, _ | .EqS _ A a b, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr (denotes_subst a ρ1 ρ2 s ds hs _) (and_congr (denotes_subst b ρ1 ρ2 s ds hs _) Iff.rfl))
  | .ReflF _ A a, ρ1, ρ2, s, ds, hs, _ | .ReflS _ A a, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr (denotes_subst a ρ1 ρ2 s ds hs _) Iff.rfl)
  | .Jf _ _ A a P d0 y p, ρ1, ρ2, s, ds, hs, _ | .Js _ _ A a P d0 y p, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr (denotes_subst a ρ1 ρ2 s ds hs _) (and_congr (denotes_subst P ρ1 ρ2 s ds hs _)
          (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
            and_congr (denotes_subst d0 ρ1 ρ2 s ds hs _) (and_congr (denotes_subst y ρ1 ρ2 s ds hs _) (and_congr (denotes_subst p ρ1 ρ2 s ds hs _) Iff.rfl)))))
  | .Ks _ _ A a P d0 e, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst A ρ1 ρ2 s ds hs _) (and_congr (denotes_subst a ρ1 ρ2 s ds hs _) (and_congr (denotes_subst P ρ1 ρ2 s ds hs _)
          (exists_congr fun _ => exists_congr fun _ =>
            and_congr (denotes_subst d0 ρ1 ρ2 s ds hs _) (and_congr (denotes_subst e ρ1 ρ2 s ds hs _) Iff.rfl))))
  | .MkVmState pc st regs mem, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst pc ρ1 ρ2 s ds hs _) (and_congr (denotes_subst st ρ1 ρ2 s ds hs _)
          (and_congr (forall_congr' fun k => denotes_subst (regs k) ρ1 ρ2 s ds hs _) (and_congr (denotes_subst mem ρ1 ρ2 s ds hs _) Iff.rfl)))
  | .VmPc x, ρ1, ρ2, s, ds, hs, _ | .VmStatus x, ρ1, ρ2, s, ds, hs, _ | .VmReg _ x, ρ1, ρ2, s, ds, hs, _ | .VmMem x, ρ1, ρ2, s, ds, hs, _
  | .W64Alu1 _ x, ρ1, ρ2, s, ds, hs, _ | .SliceLen x, ρ1, ρ2, s, ds, hs, _ | .SliceZero x, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => and_congr (denotes_subst x ρ1 ρ2 s ds hs _) Iff.rfl
  | .W64Alu2 _ a b, ρ1, ρ2, s, ds, hs, _ | .SliceGet a b, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst a ρ1 ρ2 s ds hs _) (and_congr (denotes_subst b ρ1 ρ2 s ds hs _) Iff.rfl)
  | .W64Alu3 _ a b c, ρ1, ρ2, s, ds, hs, _ | .SliceSet a b c, ρ1, ρ2, s, ds, hs, _ | .SilVMStep a b c, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst a ρ1 ρ2 s ds hs _) (and_congr (denotes_subst b ρ1 ρ2 s ds hs _) (and_congr (denotes_subst c ρ1 ρ2 s ds hs _) Iff.rfl))
  | .W64BinRec _ P b st g, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst P ρ1 ρ2 s ds hs _) (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
          and_congr (denotes_subst b ρ1 ρ2 s ds hs _) (and_congr (denotes_subst st ρ1 ρ2 s ds hs _) (and_congr (denotes_subst g ρ1 ρ2 s ds hs _) Iff.rfl)))
  | .SilVMExec p i x g, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
        and_congr (denotes_subst p ρ1 ρ2 s ds hs _) (and_congr (denotes_subst i ρ1 ρ2 s ds hs _)
          (and_congr (denotes_subst x ρ1 ρ2 s ds hs _) (and_congr (denotes_subst g ρ1 ρ2 s ds hs _) Iff.rfl)))
  | .Ax _ _ args, ρ1, ρ2, s, ds, hs, _ => by
      simp only [Tm.subst, Denotes]
      exact exists_congr fun _ => and_congr (forall_congr' fun i => denotes_subst (args i) ρ1 ρ2 s ds hs _) Iff.rfl

theorem denotes_subst0 {ρ : Env} {t s : Tm} {ds d : Dyn} (hs : Denotes ρ s ds) :
    Denotes (ds :: ρ) t d ↔ Denotes ρ (t.subst0 s) d := by
  have h := denotes_subst t [] ρ s ds hs d
  simpa only [List.nil_append, List.length_nil, Tm.shift_zero] using h

theorem tyDenotes_subst0 {ρ : Env} {u : Nat} {A s : Tm} {ds : Dyn} {T : SemTy}
    (hs : Denotes ρ s ds) :
    TyDenotes (ds :: ρ) u A T ↔ TyDenotes ρ u (A.subst0 s) T := by
  unfold TyDenotes
  split
  · exact exists_congr fun v => and_congr (denotes_subst0 hs) Iff.rfl
  · split
    · have hF := subst_eq_sort3_iff hs A 0 .F
      have hS := subst_eq_sort3_iff hs A 0 .S
      simp only [Tm.shift_zero] at hF hS
      simp only [Tm.subst0, hF, hS]
    · exact Iff.rfl

theorem tyInterp_subst0 {ρ : Env} {A s : Tm} {ds : Dyn} {T : SemTy}
    (hs : Denotes ρ s ds) :
    TyInterp (ds :: ρ) A T ↔ TyInterp ρ (A.subst0 s) T :=
  exists_congr fun _ => tyDenotes_subst0 hs

end Silicon2LTT.Model
