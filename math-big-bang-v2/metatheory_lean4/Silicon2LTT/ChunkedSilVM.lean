import Silicon2LTT.SiliconAxioms

/-!
# `Silicon2LTT.ChunkedSilVM`: Multi-Chunk `SilVM-0` Snapshot Chaining & Composition

Constructive (`Init`-only, `0` `Classical.choice`, `0` `sorry`) soundness proof for splitting
arbitrarily long `SilVM-0` executions across bounded-size (`< 64 KB`) `.slab` chunks:

- `silvm_exec_add`: `silvm_exec prog inp (silvm_exec prog inp s0 g1) g2 = silvm_exec prog inp s0 (g1 + g2)`
  whenever `g1.toNat + g2.toNat < 2 ^ 64`.
- `ValidChunkChain`: inductive chaining predicate over a list of `(gas, outState)` chunks.
- `chunk_chain_exec_nat` & `chunk_chain_exec_word64`: any valid chunk chain equals a single
  monolithic `silvm_exec` for the total gas.
- `chunk_chain_halt_preserved`: once any chunk reaches a halted state (`status ≠ 0`), all
  subsequent chunks preserve the exact `VmState`.
- `chunk_chain_accept`: if the final chunk halts with `status = 1` and `reg0 = 1`, then the
  monolithic execution halts with `status = 1` and `reg0 = 1`.
-/

namespace Silicon2LTT.ChunkedSilVM

open Silicon2LTT.Silicon

/-- 64-bit addition without wraparound preserves `toNat` sum. -/
theorem word64_add_toNat_of_lt (a b : Word64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

/-- Exact additive composition of `silvm_exec` when `g1 + g2` does not overflow `Word64`. -/
theorem silvm_exec_add (prog inp : WordSlice) (s0 : VmState) (g1 g2 : Word64)
    (hno : g1.toNat + g2.toNat < 2 ^ 64) :
    silvm_exec prog inp (silvm_exec prog inp s0 g1) g2 =
      silvm_exec prog inp s0 (g1 + g2) := by
  unfold silvm_exec
  rw [word64_add_toNat_of_lt g1 g2 hno]
  exact (silvm_exec_nat_add prog inp g1.toNat g2.toNat s0).symm

/-- Two-chunk snapshot chaining theorem:
    if `silvm_exec prog inp s0 g1 = s1` and `silvm_exec prog inp s1 g2 = s2`,
    then `silvm_exec prog inp s0 (g1 + g2) = s2`. -/
theorem silvm_exec_chain2 (prog inp : WordSlice) (s0 s1 s2 : VmState) (g1 g2 : Word64)
    (hno : g1.toNat + g2.toNat < 2 ^ 64)
    (h1 : silvm_exec prog inp s0 g1 = s1)
    (h2 : silvm_exec prog inp s1 g2 = s2) :
    silvm_exec prog inp s0 (g1 + g2) = s2 := by
  rw [← silvm_exec_add prog inp s0 g1 g2 hno, h1, h2]

/-- A single `SilVM-0` execution chunk: gas budget and committed output `VmState` snapshot. -/
structure SilVMChunk : Type where
  gas : Word64
  outState : VmState

/-- Total gas across a list of `SilVM-0` chunks as an exact `Nat`. -/
def totalChunkGas : List SilVMChunk → Nat
  | [] => 0
  | c :: rest => c.gas.toNat + totalChunkGas rest

theorem totalChunkGas_append (xs ys : List SilVMChunk) :
    totalChunkGas (xs ++ ys) = totalChunkGas xs + totalChunkGas ys := by
  induction xs with
  | nil => simp [totalChunkGas]
  | cons c rest ih =>
    simp only [List.cons_append, totalChunkGas, ih, Nat.add_assoc]

/-- Inductive validity of a chained sequence of `SilVM-0` execution chunks. -/
def ValidChunkChain (prog inp : WordSlice) : VmState → List SilVMChunk → VmState → Prop
  | s0, [], sf => s0 = sf
  | s0, c :: rest, sf =>
      silvm_exec prog inp s0 c.gas = c.outState ∧
      ValidChunkChain prog inp c.outState rest sf

/-- Concatenating two valid chunk chains yields a valid chunk chain. -/
theorem chunk_chain_append (prog inp : WordSlice) (s0 s1 s2 : VmState)
    (xs ys : List SilVMChunk)
    (hx : ValidChunkChain prog inp s0 xs s1)
    (hy : ValidChunkChain prog inp s1 ys s2) :
    ValidChunkChain prog inp s0 (xs ++ ys) s2 := by
  induction xs generalizing s0 with
  | nil =>
    simp only [ValidChunkChain] at hx
    subst hx
    exact hy
  | cons c rest ih =>
    simp only [List.cons_append, ValidChunkChain] at hx ⊢
    exact ⟨hx.1, ih c.outState hx.2⟩

/-- **Multi-Chunk Soundness (`Nat` gas):** any valid chunk chain composes to a single
    `silvm_exec_nat` with gas equal to `totalChunkGas chunks`. -/
theorem chunk_chain_exec_nat (prog inp : WordSlice) (s0 sf : VmState)
    (chunks : List SilVMChunk)
    (h : ValidChunkChain prog inp s0 chunks sf) :
    silvm_exec_nat prog inp s0 (totalChunkGas chunks) = sf := by
  induction chunks generalizing s0 with
  | nil =>
    simp only [ValidChunkChain] at h
    simpa [totalChunkGas, silvm_exec_nat] using h
  | cons c rest ih =>
    simp only [ValidChunkChain] at h
    simp only [totalChunkGas]
    rw [silvm_exec_nat_add]
    have hstep : silvm_exec_nat prog inp s0 c.gas.toNat = c.outState := h.1
    rw [hstep]
    exact ih c.outState h.2

/-- **Multi-Chunk Soundness (`Word64` gas):** when total gas fits in 64 bits, any valid
    chunk chain equals a single `silvm_exec` call. -/
theorem chunk_chain_exec_word64 (prog inp : WordSlice) (s0 sf : VmState)
    (chunks : List SilVMChunk)
    (h : ValidChunkChain prog inp s0 chunks sf)
    (hfit : totalChunkGas chunks < 2 ^ 64) :
    silvm_exec prog inp s0 (BitVec.ofNat 64 (totalChunkGas chunks)) = sf := by
  unfold silvm_exec
  have hto : (BitVec.ofNat 64 (totalChunkGas chunks)).toNat = totalChunkGas chunks := by
    simp [Nat.mod_eq_of_lt hfit]
  rw [hto]
  exact chunk_chain_exec_nat prog inp s0 sf chunks h

/-- **Early-Halt Preservation:** once a `VmState` has `status ≠ 0`, any subsequent valid
    chunk chain leaves the state completely unchanged. -/
theorem chunk_chain_halt_preserved (prog inp : WordSlice) (s0 sf : VmState)
    (chunks : List SilVMChunk)
    (hhalt : s0.status ≠ 0)
    (h : ValidChunkChain prog inp s0 chunks sf) :
    sf = s0 := by
  have heq := chunk_chain_exec_nat prog inp s0 sf chunks h
  have hidle := silvm_exec_nat_idle prog inp s0 hhalt (totalChunkGas chunks)
  rw [hidle] at heq
  exact heq.symm

/-- **Acceptance Composition:** if a valid chunk chain reaches a final state with
    `status = 1` and `reg0 = 1` within `< 2^64` total gas, then monolithic `silvm_exec`
    achieves the exact same `status = 1` and `reg0 = 1` acceptance receipt. -/
theorem chunk_chain_accept (prog inp : WordSlice) (s0 sf : VmState)
    (chunks : List SilVMChunk)
    (h : ValidChunkChain prog inp s0 chunks sf)
    (hfit : totalChunkGas chunks < 2 ^ 64)
    (hst : vm_status sf = 1)
    (hr0 : vm_reg ⟨0, by decide⟩ sf = 1) :
    let res := silvm_exec prog inp s0 (BitVec.ofNat 64 (totalChunkGas chunks))
    vm_status res = 1 ∧ vm_reg ⟨0, by decide⟩ res = 1 := by
  dsimp only
  rw [chunk_chain_exec_word64 prog inp s0 sf chunks h hfit]
  exact ⟨hst, hr0⟩

end Silicon2LTT.ChunkedSilVM
