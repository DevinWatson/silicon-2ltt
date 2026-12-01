import Silicon2LTT.Syntax
import Silicon2LTT.SiliconAxioms
import Silicon2LTT.Typing
import Silicon2LTT.Semantics
import Silicon2LTT.Model
import Silicon2LTT.Denote
import Silicon2LTT.DenoteMacros
import Silicon2LTT.Soundness
import Silicon2LTT.ClassicalModel
import Silicon2LTT.ExportedCerts
import Silicon2LTT.ExportedSilVMCerts
import Silicon2LTT.ChunkedSilVM
import Silicon2LTT.TournamentInducibility
import Silicon2LTT.FlagFiniteBridge
import Silicon2LTT.AlgebraicInducibility

/-!
# `Silicon2LTT`: Mechanized Metatheory of `2LTT-SILICON-A` (Module A) in Pure Lean 4.36.0

Root umbrella module exporting:
- `Silicon2LTT.Syntax`: Exact `2LTT-SILICON-A` syntax (`0x01`–`0x70`), stages, bounded universes, `IWDesc`, and all 30 `AxOp`s.
- `Silicon2LTT.SiliconAxioms`: Constructive models of `Word64`, `WordSlice`, `VmState`, `SilVM-0`, and machine-checked proofs of ALL 30 primitive silicon axioms (`0x53`–`0x70`) with ZERO `Classical.choice`.
- `Silicon2LTT.Typing`: Exact `HasType` & `Conv` judgments + negative metatheorems (`not_sub_S_F`, `not_cumulativity`).
- `Silicon2LTT.Semantics` & `Silicon2LTT.Model`: Universe-stratified constructive semantic model with inverse-limit Large-Index Hybrid `IW`.
- `Silicon2LTT.Denote` & `Silicon2LTT.DenoteMacros`: Constructive denotation semantics, functionality, shifting/substitution, and syntactic macro lemmas.
- `Silicon2LTT.Soundness`: 100% constructive soundness (`soundness_typing`, `soundness_conv`, `soundness_ax`) and relative consistency (`silicon_2ltt_a_consistent`, ZERO `Classical.choice`).
- `Silicon2LTT.ClassicalModel`: Soundness and relative consistency of Module-A `LEM_Prop` & `LEM_hProp` (`silicon_2ltt_a_classical_consistent`, transparently using `Classical.choice`).
-/
