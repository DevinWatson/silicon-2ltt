/-!
# `Silicon2LTT.Syntax`: Exact Church-Style AST & Opcodes for `2LTT-SILICON-A` (Module A)

Faithful Lean 4.36.0 representation of the Module-A calculus specified in
`spec/2LTT-SILICON-A.md` (§2–§8, opcodes `0x01`–`0x70`), in explicitly-typed
(Church-style / elaborated) form matching the bidirectionally synthesized types
and universe levels maintained by `check/siv3_check.c` and `crates/siv3-kernel/src/infer.rs`:
- Stages `Stage := F | S` (`F` = fibrant/homotopical, `S` = strict/exo)
- Bounded universe levels (`Nat`, with `MAX_UNIV_SPEC = 65534` and semantic model tower `0..3`)
- Full core 2LTT syntax: `Sort`, `Pi`/`Lam`/`App`, `Sigma`/`Pair`/`Fst`/`Snd`,
  `Lift`/`LiftIntro`/`LiftLower`, `Empty`/`Unit`/`Bool`/`Nat` and eliminators,
  Large-Index Hybrid `IW`/`IWIntro`/`IWRec`, stratified equality `IdF`/`ReflF`/`Jf`
  vs. strict `EqS`/`ReflS`/`Js`/`Ks`
- Primitive `SilVM-0` silicon layer: `Word64`, `WordSlice`, `VmState`, all 18 ALU ops,
  `W64BinRec`, all 4 `WordSlice` ops, `SilVMStep`, `SilVMExec`
- Exact enumeration of all 30 primitive silicon axioms `AxOp` (`0x53`–`0x70`)
- Capture-avoiding De Bruijn `shift` and `subst`
- Canonical `UnitAt`, `ttAt`, `ChildrenFin`, `ChildrenInf`, `IHFin`, `IHInf` encodings
-/

namespace Silicon2LTT

/-- Two-level stage tag (`0 = F` fibrant/homotopical, `1 = S` strict/exo). -/
inductive Stage : Type where
  | F : Stage
  | S : Stage
  deriving DecidableEq, Repr, BEq

namespace Stage

/-- Stage join `s1 | s2` used in `R-PI` and `R-SIGMA`: `F` iff both are `F`. -/
def join : Stage → Stage → Stage
  | .F, .F => .F
  | _, _ => .S

/-- Wire byte encoding (`0 = F`, `1 = S`). -/
def toByte : Stage → UInt8
  | .F => 0
  | .S => 1

end Stage

/-- Maximum universe level in the wire spec (`spec/2LTT-SILICON-A.md` §2.1). -/
def LEVEL_MAX_SPEC : Nat := 65534

/-- Maximum `WordSlice` length in words (`2^21 = 2,097,152`). -/
def SLICE_CAP : Nat := 2097152

/-- Unary `Word64` ALU opcode (`0x42`). -/
inductive AluOp1 : Type where
  | clz : AluOp1
  deriving DecidableEq, Repr, BEq

/-- Binary `Word64` ALU opcodes (`0x3E`–`0x47`, `0x49`–`0x4B`). -/
inductive AluOp2 : Type where
  | mulLo : AluOp2
  | mulHi : AluOp2
  | clmulLo : AluOp2
  | clmulHi : AluOp2
  | shl : AluOp2
  | shr : AluOp2
  | and : AluOp2
  | or : AluOp2
  | xor : AluOp2
  | eq : AluOp2
  | lt : AluOp2
  | bit : AluOp2
  deriving DecidableEq, Repr, BEq

namespace AluOp2

/-- Whether the binary ALU operation returns `Bool` (`0x49..0x4B`) instead of `Word64`. -/
def returnsBool : AluOp2 → Bool
  | .eq | .lt | .bit => true
  | _ => false

/-- Exact wire opcode byte (`spec/2LTT-SILICON-A.md` §3). -/
def opcode : AluOp2 → Nat
  | .mulLo => 0x3E
  | .mulHi => 0x3F
  | .clmulLo => 0x40
  | .clmulHi => 0x41
  | .shl => 0x43
  | .shr => 0x44
  | .and => 0x45
  | .or => 0x46
  | .xor => 0x47
  | .eq => 0x49
  | .lt => 0x4A
  | .bit => 0x4B

end AluOp2

/-- Ternary `Word64` ALU opcodes (`0x3A`–`0x3D`, `0x48`). -/
inductive AluOp3 : Type where
  | addLo : AluOp3
  | addCout : AluOp3
  | subLo : AluOp3
  | subBout : AluOp3
  | cmov : AluOp3
  deriving DecidableEq, Repr, BEq

namespace AluOp3

/-- Exact wire opcode byte (`spec/2LTT-SILICON-A.md` §3). -/
def opcode : AluOp3 → Nat
  | .addLo => 0x3A
  | .addCout => 0x3B
  | .subLo => 0x3C
  | .subBout => 0x3D
  | .cmov => 0x48

end AluOp3

/-- Exact enumeration of all 30 primitive silicon axioms (`0x53`–`0x70`, `axiom_mask = 0x0000`). -/
inductive AxOp : Type where
  | OP_AX_W64_BIN_REC_STEP_F : AxOp  -- 0x53 (5 args: P, base, step, g, nz)
  | OP_AX_W64_BIN_REC_STEP_S : AxOp  -- 0x54 (5 args: P, base, step, g, nz)
  | OP_AX_SILVM_EXEC_STEP    : AxOp  -- 0x55 (5 args: prog, inp, st, g, nz)
  | OP_AX_VM_STATE_ETA       : AxOp  -- 0x56 (1 arg:  s)
  | OP_AX_W64_EXT            : AxOp  -- 0x57 (3 args: a, b, h)
  | OP_AX_SLICE_LEN_SET      : AxOp  -- 0x58 (3 args: s, i, v)
  | OP_AX_SLICE_GET_SET_EQ   : AxOp  -- 0x59 (4 args: s, i, v, h_lt)
  | OP_AX_SLICE_GET_SET_NE   : AxOp  -- 0x5A (5 args: s, i, j, v, h_ne)
  | OP_AX_SLICE_GET_OOB      : AxOp  -- 0x5B (3 args: s, i, h_oob)
  | OP_AX_SLICE_SET_OOB      : AxOp  -- 0x5C (4 args: s, i, v, h_oob)
  | OP_AX_SLICE_LEN_ZERO     : AxOp  -- 0x5D (1 arg:  n)
  | OP_AX_SLICE_GET_ZERO     : AxOp  -- 0x5E (2 args: n, i)
  | OP_AX_W64_AND_BIT        : AxOp  -- 0x5F (3 args: a, b, k)
  | OP_AX_W64_OR_BIT         : AxOp  -- 0x60 (3 args: a, b, k)
  | OP_AX_W64_XOR_BIT        : AxOp  -- 0x61 (3 args: a, b, k)
  | OP_AX_W64_SHL_BIT        : AxOp  -- 0x62 (3 args: a, s, k)
  | OP_AX_W64_SHR_BIT        : AxOp  -- 0x63 (3 args: a, s, k)
  | OP_AX_W64_CMOV_SPEC      : AxOp  -- 0x64 (3 args: cond, if_nz, if_z)
  | OP_AX_W64_EQ_REFL        : AxOp  -- 0x65 (1 arg:  a)
  | OP_AX_W64_EQ_SOUND       : AxOp  -- 0x66 (3 args: a, b, h_eq)
  | OP_AX_W64_LT_SPEC        : AxOp  -- 0x67 (2 args: a, b)
  | OP_AX_W64_CLZ_SPEC       : AxOp  -- 0x68 (1 arg:  a)
  | OP_AX_W64_ADD_LO_SPEC    : AxOp  -- 0x69 (3 args: a, b, cin)
  | OP_AX_W64_ADD_COUT_SPEC  : AxOp  -- 0x6A (3 args: a, b, cin)
  | OP_AX_W64_SUB_LO_SPEC    : AxOp  -- 0x6B (3 args: a, b, bin)
  | OP_AX_W64_SUB_BOUT_SPEC  : AxOp  -- 0x6C (3 args: a, b, bin)
  | OP_AX_W64_MUL_LO_SPEC    : AxOp  -- 0x6D (2 args: a, b)
  | OP_AX_W64_MUL_HI_SPEC    : AxOp  -- 0x6E (2 args: a, b)
  | OP_AX_W64_CLMUL_LO_SPEC  : AxOp  -- 0x6F (2 args: a, b)
  | OP_AX_W64_CLMUL_HI_SPEC  : AxOp  -- 0x70 (2 args: a, b)
  deriving DecidableEq, Repr, BEq

namespace AxOp

/-- Exact wire opcode byte (`0x53`–`0x70`) matching `check/siv3_check.c` and `crates/siv3-kernel/src/ax.rs`. -/
def opcode : AxOp → Nat
  | .OP_AX_W64_BIN_REC_STEP_F => 0x53
  | .OP_AX_W64_BIN_REC_STEP_S => 0x54
  | .OP_AX_SILVM_EXEC_STEP    => 0x55
  | .OP_AX_VM_STATE_ETA       => 0x56
  | .OP_AX_W64_EXT            => 0x57
  | .OP_AX_SLICE_LEN_SET      => 0x58
  | .OP_AX_SLICE_GET_SET_EQ   => 0x59
  | .OP_AX_SLICE_GET_SET_NE   => 0x5A
  | .OP_AX_SLICE_GET_OOB      => 0x5B
  | .OP_AX_SLICE_SET_OOB      => 0x5C
  | .OP_AX_SLICE_LEN_ZERO     => 0x5D
  | .OP_AX_SLICE_GET_ZERO     => 0x5E
  | .OP_AX_W64_AND_BIT        => 0x5F
  | .OP_AX_W64_OR_BIT         => 0x60
  | .OP_AX_W64_XOR_BIT        => 0x61
  | .OP_AX_W64_SHL_BIT        => 0x62
  | .OP_AX_W64_SHR_BIT        => 0x63
  | .OP_AX_W64_CMOV_SPEC      => 0x64
  | .OP_AX_W64_EQ_REFL        => 0x65
  | .OP_AX_W64_EQ_SOUND       => 0x66
  | .OP_AX_W64_LT_SPEC        => 0x67
  | .OP_AX_W64_CLZ_SPEC       => 0x68
  | .OP_AX_W64_ADD_LO_SPEC    => 0x69
  | .OP_AX_W64_ADD_COUT_SPEC  => 0x6A
  | .OP_AX_W64_SUB_LO_SPEC    => 0x6B
  | .OP_AX_W64_SUB_BOUT_SPEC  => 0x6C
  | .OP_AX_W64_MUL_LO_SPEC    => 0x6D
  | .OP_AX_W64_MUL_HI_SPEC    => 0x6E
  | .OP_AX_W64_CLMUL_LO_SPEC  => 0x6F
  | .OP_AX_W64_CLMUL_HI_SPEC  => 0x70

/-- Exact child count matching `OP_ARITY[0x53..0x70]` in `check/siv3_check.c`. -/
abbrev arity : AxOp → Nat
  | .OP_AX_W64_BIN_REC_STEP_F => 5
  | .OP_AX_W64_BIN_REC_STEP_S => 5
  | .OP_AX_SILVM_EXEC_STEP    => 5
  | .OP_AX_VM_STATE_ETA       => 1
  | .OP_AX_W64_EXT            => 3
  | .OP_AX_SLICE_LEN_SET      => 3
  | .OP_AX_SLICE_GET_SET_EQ   => 4
  | .OP_AX_SLICE_GET_SET_NE   => 5
  | .OP_AX_SLICE_GET_OOB      => 3
  | .OP_AX_SLICE_SET_OOB      => 4
  | .OP_AX_SLICE_LEN_ZERO     => 1
  | .OP_AX_SLICE_GET_ZERO     => 2
  | .OP_AX_W64_AND_BIT        => 3
  | .OP_AX_W64_OR_BIT         => 3
  | .OP_AX_W64_XOR_BIT        => 3
  | .OP_AX_W64_SHL_BIT        => 3
  | .OP_AX_W64_SHR_BIT        => 3
  | .OP_AX_W64_CMOV_SPEC      => 3
  | .OP_AX_W64_EQ_REFL        => 1
  | .OP_AX_W64_EQ_SOUND       => 3
  | .OP_AX_W64_LT_SPEC        => 2
  | .OP_AX_W64_CLZ_SPEC       => 1
  | .OP_AX_W64_ADD_LO_SPEC    => 3
  | .OP_AX_W64_ADD_COUT_SPEC  => 3
  | .OP_AX_W64_SUB_LO_SPEC    => 3
  | .OP_AX_W64_SUB_BOUT_SPEC  => 3
  | .OP_AX_W64_MUL_LO_SPEC    => 2
  | .OP_AX_W64_MUL_HI_SPEC    => 2
  | .OP_AX_W64_CLMUL_LO_SPEC  => 2
  | .OP_AX_W64_CLMUL_HI_SPEC  => 2

/-- Complete list of all 30 primitive silicon axioms in opcode order `0x53`–`0x70`. -/
def all : List AxOp :=
  [ .OP_AX_W64_BIN_REC_STEP_F, .OP_AX_W64_BIN_REC_STEP_S, .OP_AX_SILVM_EXEC_STEP,
    .OP_AX_VM_STATE_ETA, .OP_AX_W64_EXT, .OP_AX_SLICE_LEN_SET, .OP_AX_SLICE_GET_SET_EQ,
    .OP_AX_SLICE_GET_SET_NE, .OP_AX_SLICE_GET_OOB, .OP_AX_SLICE_SET_OOB,
    .OP_AX_SLICE_LEN_ZERO, .OP_AX_SLICE_GET_ZERO, .OP_AX_W64_AND_BIT, .OP_AX_W64_OR_BIT,
    .OP_AX_W64_XOR_BIT, .OP_AX_W64_SHL_BIT, .OP_AX_W64_SHR_BIT, .OP_AX_W64_CMOV_SPEC,
    .OP_AX_W64_EQ_REFL, .OP_AX_W64_EQ_SOUND, .OP_AX_W64_LT_SPEC, .OP_AX_W64_CLZ_SPEC,
    .OP_AX_W64_ADD_LO_SPEC, .OP_AX_W64_ADD_COUT_SPEC, .OP_AX_W64_SUB_LO_SPEC,
    .OP_AX_W64_SUB_BOUT_SPEC, .OP_AX_W64_MUL_LO_SPEC, .OP_AX_W64_MUL_HI_SPEC,
    .OP_AX_W64_CLMUL_LO_SPEC, .OP_AX_W64_CLMUL_HI_SPEC ]

theorem all_length : all.length = 30 := rfl

theorem opcode_range (op : AxOp) : 0x53 ≤ op.opcode ∧ op.opcode ≤ 0x70 := by
  cases op <;> decide

end AxOp

/-- Church-style (explicitly universe- and type-annotated) terms and types of `2LTT-SILICON-A`
    (Module A, opcodes `0x01`–`0x70`). Every binder-taking codomain `B` (in `Pi`, `Lam`, `App`,
    `Sigma`, `Pair`, `Fst`, `Snd`) and body `b` (in `Lam`) binds 1 De Bruijn variable (`Var 0`). -/
inductive Tm : Type where
  -- Core lambda / dependent types (`0x01`, `0x03`–`0x0D`)
  | Var       : Nat → Tm
  | Sort      : Stage → Nat → Tm
  | Pi        : Nat → Nat → Tm → Tm → Tm                       -- Pi u1 u2 A B
  | Lam       : Nat → Nat → Tm → Tm → Tm → Tm                  -- Lam u1 u2 A B b
  | App       : Nat → Nat → Tm → Tm → Tm → Tm → Tm             -- App u1 u2 A B f a
  | Sigma     : Nat → Nat → Tm → Tm → Tm                       -- Sigma u1 u2 A B
  | Pair      : Nat → Nat → Tm → Tm → Tm → Tm → Tm             -- Pair u1 u2 A B a b
  | Fst       : Nat → Nat → Tm → Tm → Tm → Tm                  -- Fst u1 u2 A B p
  | Snd       : Nat → Nat → Tm → Tm → Tm → Tm                  -- Snd u1 u2 A B p
  | Lift      : Nat → Nat → Tm → Tm                            -- Lift u v A
  | LiftIntro : Nat → Nat → Tm → Tm → Tm                       -- LiftIntro u v A x
  | LiftLower : Nat → Nat → Tm → Tm → Tm                       -- LiftLower u v A e
  -- Discrete fibrant bases (`0x11`–`0x1C`)
  | Empty     : Tm
  | EmptyRec  : Nat → Tm → Tm → Tm                             -- EmptyRec w P e
  | Unit      : Tm
  | Tt        : Tm
  | Bool      : Tm
  | BFalse    : Tm
  | BTrue     : Tm
  | BoolRec   : Nat → Tm → Tm → Tm → Tm → Tm                   -- BoolRec w P bf bt b
  | Nat       : Tm
  | Zero      : Tm
  | Succ      : Tm → Tm
  | NatRec    : Nat → Tm → Tm → Tm → Tm → Tm                   -- NatRec w P z st n
  -- Large-Index Hybrid IW (`0x20`–`0x22`): W carries (stage, uI, uA, uB, I, A, kf, rf, hi, B, ri)
  | IW        : Stage → Nat → Nat → Nat → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
  | IWIntro   : Stage → Nat → Nat → Nat → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
  | IWRec     : Stage → Nat → Nat → Nat → Nat → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
  -- Stratified equality: fibrant IdF (`0x28`–`0x2A`) vs. strict EqS + Ks (`0x2B`–`0x2E`)
  | IdF       : Nat → Tm → Tm → Tm → Tm                        -- IdF u A a b
  | ReflF     : Nat → Tm → Tm → Tm                             -- ReflF u A a
  | Jf        : Nat → Nat → Tm → Tm → Tm → Tm → Tm → Tm → Tm   -- Jf u w A a P d y p
  | EqS       : Nat → Tm → Tm → Tm → Tm                        -- EqS u A a b
  | ReflS     : Nat → Tm → Tm → Tm                             -- ReflS u A a
  | Js        : Nat → Nat → Tm → Tm → Tm → Tm → Tm → Tm → Tm   -- Js u w A a P d y p
  | Ks        : Nat → Nat → Tm → Tm → Tm → Tm → Tm → Tm        -- Ks u w A a P d e
  -- Primitive silicon layer (`0x30`–`0x52`)
  | Word64       : Tm
  | W64Lit       : BitVec 64 → Tm
  | WordSlice    : Tm
  | WordSliceLit : List (BitVec 64) → Tm
  | VmState      : Tm
  | MkVmState    : Tm → Tm → (Fin 16 → Tm) → Tm → Tm
  | VmPc         : Tm → Tm
  | VmStatus     : Tm → Tm
  | VmReg        : Fin 16 → Tm → Tm
  | VmMem        : Tm → Tm
  | W64Alu1      : AluOp1 → Tm → Tm
  | W64Alu2      : AluOp2 → Tm → Tm → Tm
  | W64Alu3      : AluOp3 → Tm → Tm → Tm → Tm
  | W64BinRec    : Nat → Tm → Tm → Tm → Tm → Tm                -- W64BinRec w P base step g
  | SliceLen     : Tm → Tm
  | SliceGet     : Tm → Tm → Tm
  | SliceSet     : Tm → Tm → Tm → Tm
  | SliceZero    : Tm → Tm
  | SilVMStep    : Tm → Tm → Tm → Tm
  | SilVMExec    : Tm → Tm → Tm → Tm → Tm
  -- All 30 primitive silicon axioms (`0x53`–`0x70`; `w` is motive level for `0x53`/`0x54`, `0` otherwise)
  | Ax           : Nat → (op : AxOp) → (Fin op.arity → Tm) → Tm

/-- Local typing context (head = De Bruijn index 0). -/
abbrev Ctx := List Tm

/-- Shift free De Bruijn variables `≥ c` up by `d`. -/
def Tm.shift (d c : _root_.Nat) : Tm → Tm
  | .Var k => if k < c then .Var k else .Var (k + d)
  | .Sort s u => .Sort s u
  | .Pi u1 u2 A B => .Pi u1 u2 (A.shift d c) (B.shift d (c + 1))
  | .Lam u1 u2 A B b => .Lam u1 u2 (A.shift d c) (B.shift d (c + 1)) (b.shift d (c + 1))
  | .App u1 u2 A B f a => .App u1 u2 (A.shift d c) (B.shift d (c + 1)) (f.shift d c) (a.shift d c)
  | .Sigma u1 u2 A B => .Sigma u1 u2 (A.shift d c) (B.shift d (c + 1))
  | .Pair u1 u2 A B a b => .Pair u1 u2 (A.shift d c) (B.shift d (c + 1)) (a.shift d c) (b.shift d c)
  | .Fst u1 u2 A B p => .Fst u1 u2 (A.shift d c) (B.shift d (c + 1)) (p.shift d c)
  | .Snd u1 u2 A B p => .Snd u1 u2 (A.shift d c) (B.shift d (c + 1)) (p.shift d c)
  | .Lift u v A => .Lift u v (A.shift d c)
  | .LiftIntro u v A x => .LiftIntro u v (A.shift d c) (x.shift d c)
  | .LiftLower u v A e => .LiftLower u v (A.shift d c) (e.shift d c)
  | .Empty => .Empty
  | .EmptyRec w P e => .EmptyRec w (P.shift d c) (e.shift d c)
  | .Unit => .Unit
  | .Tt => .Tt
  | .Bool => .Bool
  | .BFalse => .BFalse
  | .BTrue => .BTrue
  | .BoolRec w P bf bt b => .BoolRec w (P.shift d c) (bf.shift d c) (bt.shift d c) (b.shift d c)
  | .Nat => .Nat
  | .Zero => .Zero
  | .Succ n => .Succ (n.shift d c)
  | .NatRec w P z s n => .NatRec w (P.shift d c) (z.shift d c) (s.shift d c) (n.shift d c)
  | .IW s uI uA uB I A kf rf hi B ri idx =>
      .IW s uI uA uB (I.shift d c) (A.shift d c) (kf.shift d c) (rf.shift d c)
            (hi.shift d c) (B.shift d c) (ri.shift d c) (idx.shift d c)
  | .IWIntro s uI uA uB I A kf rf hi B ri idx a cf ci =>
      .IWIntro s uI uA uB (I.shift d c) (A.shift d c) (kf.shift d c) (rf.shift d c)
            (hi.shift d c) (B.shift d c) (ri.shift d c) (idx.shift d c)
            (a.shift d c) (cf.shift d c) (ci.shift d c)
  | .IWRec s uI uA uB w I A kf rf hi B ri idx P st x =>
      .IWRec s uI uA uB w (I.shift d c) (A.shift d c) (kf.shift d c) (rf.shift d c)
            (hi.shift d c) (B.shift d c) (ri.shift d c) (idx.shift d c)
            (P.shift d c) (st.shift d c) (x.shift d c)
  | .IdF u A a b => .IdF u (A.shift d c) (a.shift d c) (b.shift d c)
  | .ReflF u A a => .ReflF u (A.shift d c) (a.shift d c)
  | .Jf u w A a P d0 y p =>
      .Jf u w (A.shift d c) (a.shift d c) (P.shift d c) (d0.shift d c) (y.shift d c) (p.shift d c)
  | .EqS u A a b => .EqS u (A.shift d c) (a.shift d c) (b.shift d c)
  | .ReflS u A a => .ReflS u (A.shift d c) (a.shift d c)
  | .Js u w A a P d0 y p =>
      .Js u w (A.shift d c) (a.shift d c) (P.shift d c) (d0.shift d c) (y.shift d c) (p.shift d c)
  | .Ks u w A a P d0 e =>
      .Ks u w (A.shift d c) (a.shift d c) (P.shift d c) (d0.shift d c) (e.shift d c)
  | .Word64 => .Word64
  | .W64Lit v => .W64Lit v
  | .WordSlice => .WordSlice
  | .WordSliceLit ws => .WordSliceLit ws
  | .VmState => .VmState
  | .MkVmState pc st regs mem =>
      .MkVmState (pc.shift d c) (st.shift d c) (fun i => (regs i).shift d c) (mem.shift d c)
  | .VmPc s => .VmPc (s.shift d c)
  | .VmStatus s => .VmStatus (s.shift d c)
  | .VmReg k s => .VmReg k (s.shift d c)
  | .VmMem s => .VmMem (s.shift d c)
  | .W64Alu1 op a => .W64Alu1 op (a.shift d c)
  | .W64Alu2 op a b => .W64Alu2 op (a.shift d c) (b.shift d c)
  | .W64Alu3 op a b e => .W64Alu3 op (a.shift d c) (b.shift d c) (e.shift d c)
  | .W64BinRec w P base step g =>
      .W64BinRec w (P.shift d c) (base.shift d c) (step.shift d c) (g.shift d c)
  | .SliceLen s => .SliceLen (s.shift d c)
  | .SliceGet s i => .SliceGet (s.shift d c) (i.shift d c)
  | .SliceSet s i v => .SliceSet (s.shift d c) (i.shift d c) (v.shift d c)
  | .SliceZero n => .SliceZero (n.shift d c)
  | .SilVMStep p i s => .SilVMStep (p.shift d c) (i.shift d c) (s.shift d c)
  | .SilVMExec p i s g => .SilVMExec (p.shift d c) (i.shift d c) (s.shift d c) (g.shift d c)
  | .Ax w op args => .Ax w op (fun i => (args i).shift d c)

/-- Capture-avoiding single substitution of `s` for De Bruijn index `k` (lowering indices `> k`). -/
def Tm.subst (t s : Tm) (k : _root_.Nat) : Tm :=
  match t with
  | .Var j =>
      if j < k then .Var j
      else if j = k then s
      else .Var (j - 1)
  | .Sort st u => .Sort st u
  | .Pi u1 u2 A B => .Pi u1 u2 (A.subst s k) (B.subst (s.shift 1 0) (k + 1))
  | .Lam u1 u2 A B b =>
      .Lam u1 u2 (A.subst s k) (B.subst (s.shift 1 0) (k + 1)) (b.subst (s.shift 1 0) (k + 1))
  | .App u1 u2 A B f a =>
      .App u1 u2 (A.subst s k) (B.subst (s.shift 1 0) (k + 1)) (f.subst s k) (a.subst s k)
  | .Sigma u1 u2 A B => .Sigma u1 u2 (A.subst s k) (B.subst (s.shift 1 0) (k + 1))
  | .Pair u1 u2 A B a b =>
      .Pair u1 u2 (A.subst s k) (B.subst (s.shift 1 0) (k + 1)) (a.subst s k) (b.subst s k)
  | .Fst u1 u2 A B p =>
      .Fst u1 u2 (A.subst s k) (B.subst (s.shift 1 0) (k + 1)) (p.subst s k)
  | .Snd u1 u2 A B p =>
      .Snd u1 u2 (A.subst s k) (B.subst (s.shift 1 0) (k + 1)) (p.subst s k)
  | .Lift u v A => .Lift u v (A.subst s k)
  | .LiftIntro u v A x => .LiftIntro u v (A.subst s k) (x.subst s k)
  | .LiftLower u v A e => .LiftLower u v (A.subst s k) (e.subst s k)
  | .Empty => .Empty
  | .EmptyRec w P e => .EmptyRec w (P.subst s k) (e.subst s k)
  | .Unit => .Unit
  | .Tt => .Tt
  | .Bool => .Bool
  | .BFalse => .BFalse
  | .BTrue => .BTrue
  | .BoolRec w P bf bt b => .BoolRec w (P.subst s k) (bf.subst s k) (bt.subst s k) (b.subst s k)
  | .Nat => .Nat
  | .Zero => .Zero
  | .Succ n => .Succ (n.subst s k)
  | .NatRec w P z st n => .NatRec w (P.subst s k) (z.subst s k) (st.subst s k) (n.subst s k)
  | .IW st uI uA uB I A kf rf hi B ri idx =>
      .IW st uI uA uB (I.subst s k) (A.subst s k) (kf.subst s k) (rf.subst s k)
             (hi.subst s k) (B.subst s k) (ri.subst s k) (idx.subst s k)
  | .IWIntro st uI uA uB I A kf rf hi B ri idx a cf ci =>
      .IWIntro st uI uA uB (I.subst s k) (A.subst s k) (kf.subst s k) (rf.subst s k)
             (hi.subst s k) (B.subst s k) (ri.subst s k) (idx.subst s k)
             (a.subst s k) (cf.subst s k) (ci.subst s k)
  | .IWRec st uI uA uB w I A kf rf hi B ri idx P stp x =>
      .IWRec st uI uA uB w (I.subst s k) (A.subst s k) (kf.subst s k) (rf.subst s k)
             (hi.subst s k) (B.subst s k) (ri.subst s k) (idx.subst s k)
             (P.subst s k) (stp.subst s k) (x.subst s k)
  | .IdF u A a b => .IdF u (A.subst s k) (a.subst s k) (b.subst s k)
  | .ReflF u A a => .ReflF u (A.subst s k) (a.subst s k)
  | .Jf u w A a P d0 y p =>
      .Jf u w (A.subst s k) (a.subst s k) (P.subst s k) (d0.subst s k) (y.subst s k) (p.subst s k)
  | .EqS u A a b => .EqS u (A.subst s k) (a.subst s k) (b.subst s k)
  | .ReflS u A a => .ReflS u (A.subst s k) (a.subst s k)
  | .Js u w A a P d0 y p =>
      .Js u w (A.subst s k) (a.subst s k) (P.subst s k) (d0.subst s k) (y.subst s k) (p.subst s k)
  | .Ks u w A a P d0 e =>
      .Ks u w (A.subst s k) (a.subst s k) (P.subst s k) (d0.subst s k) (e.subst s k)
  | .Word64 => .Word64
  | .W64Lit v => .W64Lit v
  | .WordSlice => .WordSlice
  | .WordSliceLit ws => .WordSliceLit ws
  | .VmState => .VmState
  | .MkVmState pc st regs mem =>
      .MkVmState (pc.subst s k) (st.subst s k) (fun i => (regs i).subst s k) (mem.subst s k)
  | .VmPc x => .VmPc (x.subst s k)
  | .VmStatus x => .VmStatus (x.subst s k)
  | .VmReg r x => .VmReg r (x.subst s k)
  | .VmMem x => .VmMem (x.subst s k)
  | .W64Alu1 op a => .W64Alu1 op (a.subst s k)
  | .W64Alu2 op a b => .W64Alu2 op (a.subst s k) (b.subst s k)
  | .W64Alu3 op a b e => .W64Alu3 op (a.subst s k) (b.subst s k) (e.subst s k)
  | .W64BinRec w P base step g =>
      .W64BinRec w (P.subst s k) (base.subst s k) (step.subst s k) (g.subst s k)
  | .SliceLen x => .SliceLen (x.subst s k)
  | .SliceGet x i => .SliceGet (x.subst s k) (i.subst s k)
  | .SliceSet x i v => .SliceSet (x.subst s k) (i.subst s k) (v.subst s k)
  | .SliceZero n => .SliceZero (n.subst s k)
  | .SilVMStep p i x => .SilVMStep (p.subst s k) (i.subst s k) (x.subst s k)
  | .SilVMExec p i x g => .SilVMExec (p.subst s k) (i.subst s k) (x.subst s k) (g.subst s k)
  | .Ax w op args => .Ax w op (fun i => (args i).subst s k)

/-- Substitute `s` for the top bound variable (`Var 0`) inside `t`. -/
abbrev Tm.subst0 (t s : Tm) : Tm := t.subst s 0

/-- Non-dependent function arrow `A → B` at explicit universe levels `u1, u2`. -/
abbrev Tm.arr (u1 u2 : _root_.Nat) (A B : Tm) : Tm := .Pi u1 u2 A (B.shift 1 0)

/-- Non-dependent function application `f a` for `f : A → B` at levels `u1, u2`. -/
abbrev Tm.appArr (u1 u2 : _root_.Nat) (A B f a : Tm) : Tm := .App u1 u2 A (B.shift 1 0) f a

/-- Non-dependent product `A × B` at explicit universe levels `u1, u2`. -/
abbrev Tm.prod (u1 u2 : _root_.Nat) (A B : Tm) : Tm := .Sigma u1 u2 A (B.shift 1 0)

/-- Non-dependent `Bool.rec` (`if b then bt else bf`, matching `(P, bf, bt, b)`). -/
abbrev Tm.boolIte (s : Stage) (w : _root_.Nat) (ty bf bt b : Tm) : Tm :=
  .BoolRec w (.Lam 0 (w + 1) .Bool (.Sort s w) (ty.shift 1 0)) bf bt b

/-- Level-0 fibrant `Bool.rec` shorthand used by the primitive silicon axioms. -/
abbrev Tm.boolIte0 (ty bf bt b : Tm) : Tm := Tm.boolIte .F 0 ty bf bt b

/-- Canonical `bool_to_w64(b) := Bool.rec (λ _. Word64) 0 1 b` (`2LTT-SILICON-A.md` §8.4). -/
abbrev Tm.boolToW64 (b : Tm) : Tm :=
  Tm.boolIte0 .Word64 (.W64Lit 0) (.W64Lit 1) b

/-- Named ALU constructors matching opcodes `0x3A`–`0x4B`. -/
abbrev Tm.w64AddLo (a b c : Tm) : Tm := .W64Alu3 .addLo a b c
abbrev Tm.w64AddCout (a b c : Tm) : Tm := .W64Alu3 .addCout a b c
abbrev Tm.w64SubLo (a b c : Tm) : Tm := .W64Alu3 .subLo a b c
abbrev Tm.w64SubBout (a b c : Tm) : Tm := .W64Alu3 .subBout a b c
abbrev Tm.w64MulLo (a b : Tm) : Tm := .W64Alu2 .mulLo a b
abbrev Tm.w64MulHi (a b : Tm) : Tm := .W64Alu2 .mulHi a b
abbrev Tm.w64ClmulLo (a b : Tm) : Tm := .W64Alu2 .clmulLo a b
abbrev Tm.w64ClmulHi (a b : Tm) : Tm := .W64Alu2 .clmulHi a b
abbrev Tm.w64Clz (a : Tm) : Tm := .W64Alu1 .clz a
abbrev Tm.w64Shl (a s : Tm) : Tm := .W64Alu2 .shl a s
abbrev Tm.w64Shr (a s : Tm) : Tm := .W64Alu2 .shr a s
abbrev Tm.w64And (a b : Tm) : Tm := .W64Alu2 .and a b
abbrev Tm.w64Or (a b : Tm) : Tm := .W64Alu2 .or a b
abbrev Tm.w64Xor (a b : Tm) : Tm := .W64Alu2 .xor a b
abbrev Tm.w64Cmov (c x y : Tm) : Tm := .W64Alu3 .cmov c x y
abbrev Tm.w64Eq (a b : Tm) : Tm := .W64Alu2 .eq a b
abbrev Tm.w64Lt (a b : Tm) : Tm := .W64Alu2 .lt a b
abbrev Tm.w64Bit (a k : Tm) : Tm := .W64Alu2 .bit a k

/-- Canonical stage-safe universe-polymorphic `UnitAt(s, u)` (`2LTT-SILICON-A.md` §6.2). -/
def Tm.UnitAt : Stage → _root_.Nat → Tm
  | .F, u => .Lift 0 u .Unit
  | .S, u => .Lift 0 u (.EqS 0 .Unit .Tt .Tt)

/-- Canonical inhabitant `ttAt(s, u) : UnitAt(s, u)` (`2LTT-SILICON-A.md` §6.2). -/
def Tm.ttAt : Stage → _root_.Nat → Tm
  | .F, u => .LiftIntro 0 u .Unit .Tt
  | .S, u => .LiftIntro 0 u (.EqS 0 .Unit .Tt .Tt) (.ReflS 0 .Unit .Tt)

/-- Helper: `IW` family descriptor (`W = (s, uI, uA, uB, I, A, k_fin, r_fin, has_inf, B, r_inf)`). -/
structure IWDesc : Type where
  stage   : Stage
  uI      : Nat
  uA      : Nat
  uB      : Nat
  I       : Tm
  A       : Tm
  k_fin   : Tm
  r_fin   : Tm
  has_inf : Tm
  B       : Tm
  r_inf   : Tm

namespace IWDesc

abbrev uW (W : IWDesc) : Nat := max W.uA W.uB

def shift (d c : Nat) (W : IWDesc) : IWDesc :=
  { stage   := W.stage
    uI      := W.uI
    uA      := W.uA
    uB      := W.uB
    I       := W.I.shift d c
    A       := W.A.shift d c
    k_fin   := W.k_fin.shift d c
    r_fin   := W.r_fin.shift d c
    has_inf := W.has_inf.shift d c
    B       := W.B.shift d c
    r_inf   := W.r_inf.shift d c }

def subst (s : Tm) (k : Nat) (W : IWDesc) : IWDesc :=
  { stage   := W.stage
    uI      := W.uI
    uA      := W.uA
    uB      := W.uB
    I       := W.I.subst s k
    A       := W.A.subst s k
    k_fin   := W.k_fin.subst s k
    r_fin   := W.r_fin.subst s k
    has_inf := W.has_inf.subst s k
    B       := W.B.subst s k
    r_inf   := W.r_inf.subst s k }

def apply (W : IWDesc) (idx : Tm) : Tm :=
  .IW W.stage W.uI W.uA W.uB W.I W.A W.k_fin W.r_fin W.has_inf W.B W.r_inf idx

def intro (W : IWDesc) (idx a cf ci : Tm) : Tm :=
  .IWIntro W.stage W.uI W.uA W.uB W.I W.A W.k_fin W.r_fin W.has_inf W.B W.r_inf idx a cf ci

def recTm (W : IWDesc) (w : Nat) (idx P step x : Tm) : Tm :=
  .IWRec W.stage W.uI W.uA W.uB w W.I W.A W.k_fin W.r_fin W.has_inf W.B W.r_inf idx P step x

/-- Application helpers for the 6 descriptor functions of `W`. -/
abbrev appA (W : IWDesc) (sA : Stage) (i : Tm) : Tm :=
  Tm.appArr W.uI (W.uA + 1) W.I (.Sort sA W.uA) W.A i

abbrev appKFin (W : IWDesc) (sA : Stage) (i a : Tm) : Tm :=
  let a1 := (W.shift 1 0).appA sA (.Var 0)
  let kf1 := .App W.uI W.uA W.I (Tm.arr W.uA 0 a1 .Nat) W.k_fin i
  Tm.appArr W.uA 0 (W.appA sA i) .Nat kf1 a

abbrev appRFinFn (W : IWDesc) (sA : Stage) (i a : Tm) : Tm :=
  let a1 := (W.shift 1 0).appA sA (.Var 0)
  let rf1 := .App W.uI (max W.uA W.uI) W.I (Tm.arr W.uA W.uI a1 (Tm.arr 0 W.uI .Nat (W.I.shift 1 0))) W.r_fin i
  Tm.appArr W.uA W.uI (W.appA sA i) (Tm.arr 0 W.uI .Nat W.I) rf1 a

abbrev appHasInf (W : IWDesc) (sA : Stage) (i a : Tm) : Tm :=
  let a1 := (W.shift 1 0).appA sA (.Var 0)
  let hi1 := .App W.uI W.uA W.I (Tm.arr W.uA 0 a1 .Bool) W.has_inf i
  Tm.appArr W.uA 0 (W.appA sA i) .Bool hi1 a

abbrev appB (W : IWDesc) (sA sB : Stage) (i a : Tm) : Tm :=
  let a1 := (W.shift 1 0).appA sA (.Var 0)
  let b1 := .App W.uI (max W.uA (W.uB + 1)) W.I (Tm.arr W.uA (W.uB + 1) a1 (.Sort sB W.uB)) W.B i
  Tm.appArr W.uA (W.uB + 1) (W.appA sA i) (.Sort sB W.uB) b1 a

abbrev appRInf (W : IWDesc) (sA sB : Stage) (i a b : Tm) : Tm :=
  let a1 := (W.shift 1 0).appA sA (.Var 0)
  let b2 := (W.shift 2 0).appB sA sB (.Var 1) (.Var 0)
  let ri1 := .App W.uI (max W.uA (max W.uB W.uI)) W.I
    (.Pi W.uA (max W.uB W.uI) a1 (Tm.arr W.uB W.uI b2 (W.I.shift 2 0))) W.r_inf i
  let b1 := (W.shift 1 0).appB sA sB (i.shift 1 0) (.Var 0)
  let ri2 := .App W.uA (max W.uB W.uI) (W.appA sA i) (Tm.arr W.uB W.uI b1 (W.I.shift 1 0)) ri1 a
  Tm.appArr W.uB W.uI (W.appB sA sB i a) W.I ri2 b

/-- `ChildrenFin_at(W, r, n)` (`2LTT-SILICON-A.md` §6.2 `R-IW-CHFIN`). -/
def childrenFinAt (W : IWDesc) (r n : Tm) : Tm :=
  let uW := W.uW
  let motive := .Lam 0 (uW + 2) .Nat (.Sort W.stage (uW + 1)) (.Sort W.stage uW)
  let base   := Tm.UnitAt W.stage uW
  let step   :=
    .Lam 0 (uW + 1) .Nat (Tm.arr (uW + 1) (uW + 1) (.Sort W.stage uW) (.Sort W.stage uW))
      (.Lam (uW + 1) (uW + 1) (.Sort W.stage uW) (.Sort W.stage uW)
        (Tm.prod uW uW
          ((W.shift 2 0).apply (Tm.appArr 0 W.uI .Nat (W.I.shift 2 0) (r.shift 2 0) (.Var 1)))
          (.Var 0)))
  .NatRec (uW + 1) motive base step n

/-- `ChildrenFin(W, sA, i, a)` (`R-IW-CHFIN`). -/
def childrenFin (W : IWDesc) (sA : Stage) (i a : Tm) : Tm :=
  W.childrenFinAt (W.appRFinFn sA i a) (W.appKFin sA i a)

/-- `ChildrenInf_motive(W, sA, sB, i, a, b0)` (`R-IW-CHINF`). -/
def childrenInfMotive (W : IWDesc) (sA sB : Stage) (i a b0 : Tm) : Tm :=
  let uW := W.uW
  let infTy :=
    .Pi W.uB uW (W.appB sA sB i a)
      ((W.shift 1 0).apply ((W.shift 1 0).appRInf sA sB (i.shift 1 0) (a.shift 1 0) (.Var 0)))
  Tm.boolIte W.stage (uW + 1) (.Sort W.stage uW) (Tm.UnitAt W.stage uW) infTy b0

/-- `ChildrenInf(W, sA, sB, i, a)` (`R-IW-CHINF`). -/
def childrenInf (W : IWDesc) (sA sB : Stage) (i a : Tm) : Tm :=
  W.childrenInfMotive sA sB i a (W.appHasInf sA i a)

/-- Motive application `P i x` for `P : Π i : W.I, W.apply i → Sort W.stage w`. -/
abbrev appP (W : IWDesc) (w : Nat) (P i x : Tm) : Tm :=
  let p1 := .App W.uI (max W.uW (w + 1)) W.I
    (Tm.arr W.uW (w + 1) ((W.shift 1 0).apply (.Var 0)) (.Sort W.stage w)) P i
  Tm.appArr W.uW (w + 1) (W.apply i) (.Sort W.stage w) p1 x

/-- `IHFin_at(W, P, w, r, n, c)` (`R-IW-IHFIN`). -/
def ihFinAt (W : IWDesc) (P : Tm) (w : Nat) (r n c : Tm) : Tm :=
  let uW := W.uW
  let uM := max uW (w + 1)
  let ch1 := (W.shift 1 0).childrenFinAt (r.shift 1 0) (.Var 0)
  let motive := .Lam 0 (uM + 1) .Nat (.Sort W.stage uM) (Tm.arr uW (w + 1) ch1 (.Sort W.stage w))
  let base := .Lam uW (w + 1) (Tm.UnitAt W.stage uW) (.Sort W.stage w) (Tm.UnitAt W.stage w)
  let chS := (W.shift 2 0).childrenFinAt (r.shift 2 0) (.Succ (.Var 1))
  let ch0 := (W.shift 3 0).childrenFinAt (r.shift 3 0) (.Var 2)
  let wHead := (W.shift 3 0).apply (Tm.appArr 0 W.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2))
  let step :=
    .Lam 0 uM .Nat (Tm.arr uM uM (Tm.arr uW (w + 1) ch1 (.Sort W.stage w))
                                 (Tm.arr uW (w + 1) ((W.shift 1 0).childrenFinAt (r.shift 1 0) (.Succ (.Var 0))) (.Sort W.stage w)))
      (.Lam uM uM (Tm.arr uW (w + 1) ch1 (.Sort W.stage w))
                  (Tm.arr uW (w + 1) chS (.Sort W.stage w))
        (.Lam uW (w + 1) chS (.Sort W.stage w)
          (Tm.prod w w
            ((W.shift 3 0).appP w (P.shift 3 0)
              (Tm.appArr 0 W.uI .Nat (W.I.shift 3 0) (r.shift 3 0) (.Var 2))
              (.Fst uW uW wHead (ch0.shift 1 0) (.Var 0)))
            (Tm.appArr uW (w + 1) ch0 (.Sort W.stage w) (.Var 1)
              (.Snd uW uW wHead (ch0.shift 1 0) (.Var 0))))))
  Tm.appArr uW (w + 1) (W.childrenFinAt r n) (.Sort W.stage w) (.NatRec uM motive base step n) c

/-- `IHInf(W, sA, sB, P, w, i, a, c_inf)` (`R-IW-IHINF`). -/
def ihInf (W : IWDesc) (sA sB : Stage) (P : Tm) (w : Nat) (i a ci : Tm) : Tm :=
  let uW := W.uW
  let wInf := max W.uB w
  let uM := max uW (wInf + 1)
  let chM1 := (W.shift 1 0).childrenInfMotive sA sB (i.shift 1 0) (a.shift 1 0) (.Var 0)
  let motive := .Lam 0 (uM + 1) .Bool (.Sort W.stage uM) (Tm.arr uW (wInf + 1) chM1 (.Sort W.stage wInf))
  let baseFalse := .Lam uW (wInf + 1) (Tm.UnitAt W.stage uW) (.Sort W.stage wInf) (Tm.UnitAt W.stage wInf)
  let infDom :=
    .Pi W.uB uW (W.appB sA sB i a)
      ((W.shift 1 0).apply ((W.shift 1 0).appRInf sA sB (i.shift 1 0) (a.shift 1 0) (.Var 0)))
  let b1 := (W.shift 1 0).appB sA sB (i.shift 1 0) (a.shift 1 0)
  let rinf2 := (W.shift 2 0).appRInf sA sB (i.shift 2 0) (a.shift 2 0) (.Var 0)
  let baseTrue :=
    .Lam uW (wInf + 1) infDom (.Sort W.stage wInf)
      (.Pi W.uB w b1
        ((W.shift 2 0).appP w (P.shift 2 0) rinf2
          (.App W.uB uW (b1.shift 1 0) ((W.shift 3 0).apply ((W.shift 3 0).appRInf sA sB (i.shift 3 0) (a.shift 3 0) (.Var 0)))
            (.Var 1) (.Var 0))))
  Tm.appArr uW (wInf + 1) (W.childrenInf sA sB i a) (.Sort W.stage wInf)
    (.BoolRec uM motive baseFalse baseTrue (W.appHasInf sA i a)) ci

/-- Full step type of `IW.rec` (`2LTT-SILICON-A.md` §6.2 `R-IW-REC`). -/
def recStepTy (W : IWDesc) (sA sB : Stage) (P : Tm) (w : Nat) : Tm :=
  let uW := W.uW
  let wInf := max W.uB w
  let u5 := max wInf w
  let u4 := max w u5
  let u3 := max uW u4
  let u2 := max uW u3
  let u1 := max W.uA u2
  .Pi W.uI u1 W.I
    (.Pi W.uA u2 ((W.shift 1 0).appA sA (.Var 0))
      (.Pi uW u3 ((W.shift 2 0).childrenFin sA (.Var 1) (.Var 0))
        (.Pi uW u4 ((W.shift 3 0).childrenInf sA sB (.Var 2) (.Var 1))
          (Tm.arr w u5
            ((W.shift 4 0).ihFinAt (P.shift 4 0) w
              ((W.shift 4 0).appRFinFn sA (.Var 3) (.Var 2))
              ((W.shift 4 0).appKFin sA (.Var 3) (.Var 2))
              (.Var 1))
            (Tm.arr wInf w
              ((W.shift 4 0).ihInf sA sB (P.shift 4 0) w (.Var 3) (.Var 2) (.Var 0))
              ((W.shift 4 0).appP w (P.shift 4 0) (.Var 3)
                ((W.shift 4 0).intro (.Var 3) (.Var 2) (.Var 1) (.Var 0))))))))

end IWDesc

/-- Step type for `w64_bin_rec` (`Π x : Word64, IdF Bool (w64_eq x 0) false → P (w64_shr x 1) → P x`). -/
def Tm.w64BinStepTy (s : Stage) (w : _root_.Nat) (P : Tm) : Tm :=
  let pApp (arg : Tm) := Tm.appArr 0 (w + 1) .Word64 (.Sort s w) (P.shift 1 0) arg
  .Pi 0 w .Word64
    (Tm.arr 0 w (.IdF 0 .Bool (Tm.w64Eq (.Var 0) (.W64Lit 0)) .BFalse)
      (Tm.arr w w (pApp (Tm.w64Shr (.Var 0) (.W64Lit 1))) (pApp (.Var 0))))

/-- Premise type `h` of `OP_AX_W64_EXT(a, b, h)`. -/
def Tm.w64ExtHypTy (a b : Tm) : Tm :=
  .Pi 0 0 .Word64
    (Tm.arr 0 0 (.IdF 0 .Bool (Tm.w64Lt (.Var 0) (.W64Lit 64)) .BTrue)
      (.IdF 0 .Bool (Tm.w64Bit (a.shift 1 0) (.Var 0)) (Tm.w64Bit (b.shift 1 0) (.Var 0))))

/-- `Nat.rec` step type `Π k : Nat, P k → P (succ k)`. -/
def Tm.natStepTy (s : Stage) (w : _root_.Nat) (P : Tm) : Tm :=
  let pApp (arg : Tm) := Tm.appArr 0 (w + 1) .Nat (.Sort s w) (P.shift 1 0) arg
  .Pi 0 w .Nat (Tm.arr w w (pApp (.Var 0)) (pApp (.Succ (.Var 0))))

/-- Result type of all 30 primitive silicon axioms `OP_AX_*` (`2LTT-SILICON-A.md` §8.5). -/
def Tm.axResultTy (w : _root_.Nat) : (op : AxOp) → (Fin op.arity → Tm) → Tm
  | .OP_AX_W64_BIN_REC_STEP_F, args =>
      let P := args 0; let base := args 1; let step := args 2; let g := args 3; let nz := args 4
      let pG := Tm.appArr 0 (w + 1) .Word64 (.Sort .F w) P g
      let pH := Tm.appArr 0 (w + 1) .Word64 (.Sort .F w) P (Tm.w64Shr g (.W64Lit 1))
      let s1 := .App 0 w .Word64
        (Tm.arr 0 w (.IdF 0 .Bool (Tm.w64Eq (.Var 0) (.W64Lit 0)) .BFalse)
          (Tm.arr w w (Tm.appArr 0 (w + 1) .Word64 (.Sort .F w) (P.shift 1 0) (Tm.w64Shr (.Var 0) (.W64Lit 1)))
                      (Tm.appArr 0 (w + 1) .Word64 (.Sort .F w) (P.shift 1 0) (.Var 0))))
        step g
      let s2 := Tm.appArr 0 w (.IdF 0 .Bool (Tm.w64Eq g (.W64Lit 0)) .BFalse) (Tm.arr w w pH pG) s1 nz
      let rhs := Tm.appArr w w pH pG s2 (.W64BinRec w P base step (Tm.w64Shr g (.W64Lit 1)))
      .IdF w pG (.W64BinRec w P base step g) rhs
  | .OP_AX_W64_BIN_REC_STEP_S, args =>
      let P := args 0; let base := args 1; let step := args 2; let g := args 3; let nz := args 4
      let pG := Tm.appArr 0 (w + 1) .Word64 (.Sort .S w) P g
      let pH := Tm.appArr 0 (w + 1) .Word64 (.Sort .S w) P (Tm.w64Shr g (.W64Lit 1))
      let s1 := .App 0 w .Word64
        (Tm.arr 0 w (.IdF 0 .Bool (Tm.w64Eq (.Var 0) (.W64Lit 0)) .BFalse)
          (Tm.arr w w (Tm.appArr 0 (w + 1) .Word64 (.Sort .S w) (P.shift 1 0) (Tm.w64Shr (.Var 0) (.W64Lit 1)))
                      (Tm.appArr 0 (w + 1) .Word64 (.Sort .S w) (P.shift 1 0) (.Var 0))))
        step g
      let s2 := Tm.appArr 0 w (.IdF 0 .Bool (Tm.w64Eq g (.W64Lit 0)) .BFalse) (Tm.arr w w pH pG) s1 nz
      let rhs := Tm.appArr w w pH pG s2 (.W64BinRec w P base step (Tm.w64Shr g (.W64Lit 1)))
      .EqS w pG (.W64BinRec w P base step g) rhs
  | .OP_AX_SILVM_EXEC_STEP, args =>
      let prog := args 0; let inp := args 1; let st := args 2; let g := args 3
      let h := Tm.w64Shr g (.W64Lit 1)
      let s2 := .SilVMExec prog inp (.SilVMExec prog inp st h) h
      .IdF 0 .VmState
        (.SilVMExec prog inp st g)
        (Tm.boolIte0 .VmState s2 (.SilVMStep prog inp s2) (Tm.w64Bit g (.W64Lit 0)))
  | .OP_AX_VM_STATE_ETA, args =>
      let s := args 0
      .IdF 0 .VmState (.MkVmState (.VmPc s) (.VmStatus s) (fun k => .VmReg k s) (.VmMem s)) s
  | .OP_AX_W64_EXT, args =>
      .IdF 0 .Word64 (args 0) (args 1)
  | .OP_AX_SLICE_LEN_SET, args =>
      let s := args 0; let i := args 1; let v := args 2
      .IdF 0 .Word64 (.SliceLen (.SliceSet s i v)) (.SliceLen s)
  | .OP_AX_SLICE_GET_SET_EQ, args =>
      let s := args 0; let i := args 1; let v := args 2
      .IdF 0 .Word64 (.SliceGet (.SliceSet s i v) i) v
  | .OP_AX_SLICE_GET_SET_NE, args =>
      let s := args 0; let i := args 1; let j := args 2; let v := args 3
      .IdF 0 .Word64 (.SliceGet (.SliceSet s i v) j) (.SliceGet s j)
  | .OP_AX_SLICE_GET_OOB, args =>
      let s := args 0; let i := args 1
      .IdF 0 .Word64 (.SliceGet s i) (.W64Lit 0)
  | .OP_AX_SLICE_SET_OOB, args =>
      let s := args 0; let i := args 1; let v := args 2
      .IdF 0 .WordSlice (.SliceSet s i v) s
  | .OP_AX_SLICE_LEN_ZERO, args =>
      let n := args 0
      let cap := .W64Lit (BitVec.ofNat 64 SLICE_CAP)
      .IdF 0 .Word64 (.SliceLen (.SliceZero n)) (Tm.boolIte0 .Word64 cap n (Tm.w64Lt n cap))
  | .OP_AX_SLICE_GET_ZERO, args =>
      let n := args 0; let i := args 1
      .IdF 0 .Word64 (.SliceGet (.SliceZero n) i) (.W64Lit 0)
  | .OP_AX_W64_AND_BIT, args =>
      let a := args 0; let b := args 1; let k := args 2
      .IdF 0 .Bool (Tm.w64Bit (Tm.w64And a b) k)
        (Tm.boolIte0 .Bool .BFalse (Tm.w64Bit b k) (Tm.w64Bit a k))
  | .OP_AX_W64_OR_BIT, args =>
      let a := args 0; let b := args 1; let k := args 2
      .IdF 0 .Bool (Tm.w64Bit (Tm.w64Or a b) k)
        (Tm.boolIte0 .Bool (Tm.w64Bit b k) .BTrue (Tm.w64Bit a k))
  | .OP_AX_W64_XOR_BIT, args =>
      let a := args 0; let b := args 1; let k := args 2
      let bb := Tm.w64Bit b k
      .IdF 0 .Bool (Tm.w64Bit (Tm.w64Xor a b) k)
        (Tm.boolIte0 .Bool bb (Tm.boolIte0 .Bool .BTrue .BFalse bb) (Tm.w64Bit a k))
  | .OP_AX_W64_SHL_BIT, args =>
      let a := args 0; let s := args 1; let k := args 2
      .IdF 0 .Bool (Tm.w64Bit (Tm.w64Shl a s) k)
        (Tm.boolIte0 .Bool .BFalse
          (Tm.boolIte0 .Bool (Tm.w64Bit a (Tm.w64SubLo k s (.W64Lit 0))) .BFalse (Tm.w64Lt k s))
          (Tm.w64Lt k (.W64Lit 64)))
  | .OP_AX_W64_SHR_BIT, args =>
      let a := args 0; let s := args 1; let k := args 2
      .IdF 0 .Bool (Tm.w64Bit (Tm.w64Shr a s) k)
        (Tm.boolIte0 .Bool .BFalse
          (Tm.boolIte0 .Bool .BFalse (Tm.w64Bit a (Tm.w64AddLo k s (.W64Lit 0))) (Tm.w64Lt s (.W64Lit 64)))
          (Tm.w64Lt k (.W64Lit 64)))
  | .OP_AX_W64_CMOV_SPEC, args =>
      let cond := args 0; let nz := args 1; let z := args 2
      .IdF 0 .Word64 (Tm.w64Cmov cond nz z) (Tm.boolIte0 .Word64 nz z (Tm.w64Eq cond (.W64Lit 0)))
  | .OP_AX_W64_EQ_REFL, args =>
      let a := args 0
      .IdF 0 .Bool (Tm.w64Eq a a) .BTrue
  | .OP_AX_W64_EQ_SOUND, args =>
      .IdF 0 .Word64 (args 0) (args 1)
  | .OP_AX_W64_LT_SPEC, args =>
      let a := args 0; let b := args 1
      let sa := Tm.w64Shr a (.W64Lit 1); let sb := Tm.w64Shr b (.W64Lit 1)
      .IdF 0 .Bool (Tm.w64Lt a b)
        (Tm.boolIte0 .Bool
          (Tm.boolIte0 .Bool .BFalse
            (Tm.boolIte0 .Bool (Tm.w64Bit b (.W64Lit 0)) .BFalse (Tm.w64Bit a (.W64Lit 0)))
            (Tm.w64Eq sa sb))
          .BTrue
          (Tm.w64Lt sa sb))
  | .OP_AX_W64_CLZ_SPEC, args =>
      let a := args 0
      .IdF 0 .Word64 (Tm.w64Clz a)
        (Tm.boolIte0 .Word64
          (Tm.w64SubLo (Tm.w64Clz (Tm.w64Shr a (.W64Lit 1))) (.W64Lit 1) (.W64Lit 0))
          (.W64Lit 64)
          (Tm.w64Eq a (.W64Lit 0)))
  | .OP_AX_W64_ADD_LO_SPEC, args =>
      let a := args 0; let b := args 1; let cin := args 2
      let a0 := Tm.w64And a (.W64Lit 1); let b0 := Tm.w64And b (.W64Lit 1)
      let c0 := Tm.w64And cin (.W64Lit 1)
      let xab := Tm.w64Xor a0 b0
      let s0 := Tm.w64Xor xab c0
      let c1 := Tm.w64Or (Tm.w64And a0 b0) (Tm.w64And c0 xab)
      let S := Tm.w64AddLo (Tm.w64Shr a (.W64Lit 1)) (Tm.w64Shr b (.W64Lit 1)) c1
      .IdF 0 .Word64 (Tm.w64AddLo a b cin) (Tm.w64Or (Tm.w64Shl S (.W64Lit 1)) s0)
  | .OP_AX_W64_ADD_COUT_SPEC, args =>
      let a := args 0; let b := args 1; let cin := args 2
      let a0 := Tm.w64And a (.W64Lit 1); let b0 := Tm.w64And b (.W64Lit 1)
      let c0 := Tm.w64And cin (.W64Lit 1)
      let xab := Tm.w64Xor a0 b0
      let c1 := Tm.w64Or (Tm.w64And a0 b0) (Tm.w64And c0 xab)
      let S := Tm.w64AddLo (Tm.w64Shr a (.W64Lit 1)) (Tm.w64Shr b (.W64Lit 1)) c1
      .IdF 0 .Word64 (Tm.w64AddCout a b cin) (Tm.w64Shr S (.W64Lit 63))
  | .OP_AX_W64_SUB_LO_SPEC, args =>
      let a := args 0; let b := args 1; let bin := args 2
      let nb := Tm.w64Xor b (.W64Lit (BitVec.allOnes 64))
      let nc := Tm.w64Xor (Tm.w64And bin (.W64Lit 1)) (.W64Lit 1)
      .IdF 0 .Word64 (Tm.w64SubLo a b bin) (Tm.w64AddLo a nb nc)
  | .OP_AX_W64_SUB_BOUT_SPEC, args =>
      let a := args 0; let b := args 1; let bin := args 2
      let nb := Tm.w64Xor b (.W64Lit (BitVec.allOnes 64))
      let nc := Tm.w64Xor (Tm.w64And bin (.W64Lit 1)) (.W64Lit 1)
      .IdF 0 .Word64 (Tm.w64SubBout a b bin) (Tm.w64Xor (Tm.w64AddCout a nb nc) (.W64Lit 1))
  | .OP_AX_W64_MUL_LO_SPEC, args =>
      let a := args 0; let b := args 1
      let plo := Tm.w64MulLo (Tm.w64Shr a (.W64Lit 1)) b
      let tm := Tm.w64Cmov (Tm.w64And a (.W64Lit 1)) b (.W64Lit 0)
      .IdF 0 .Word64 (Tm.w64MulLo a b)
        (Tm.boolIte0 .Word64 (Tm.w64AddLo (Tm.w64Shl plo (.W64Lit 1)) tm (.W64Lit 0)) (.W64Lit 0)
          (Tm.w64Eq a (.W64Lit 0)))
  | .OP_AX_W64_MUL_HI_SPEC, args =>
      let a := args 0; let b := args 1
      let ha := Tm.w64Shr a (.W64Lit 1)
      let plo := Tm.w64MulLo ha b
      let phi := Tm.w64MulHi ha b
      let sh := Tm.w64Shl plo (.W64Lit 1)
      let tm := Tm.w64Cmov (Tm.w64And a (.W64Lit 1)) b (.W64Lit 0)
      let hi := Tm.w64Or (Tm.w64Shl phi (.W64Lit 1)) (Tm.w64Shr plo (.W64Lit 63))
      .IdF 0 .Word64 (Tm.w64MulHi a b)
        (Tm.boolIte0 .Word64 (Tm.w64AddLo hi (Tm.w64AddCout sh tm (.W64Lit 0)) (.W64Lit 0)) (.W64Lit 0)
          (Tm.w64Eq a (.W64Lit 0)))
  | .OP_AX_W64_CLMUL_LO_SPEC, args =>
      let a := args 0; let b := args 1
      let plo := Tm.w64ClmulLo (Tm.w64Shr a (.W64Lit 1)) b
      let tm := Tm.w64Cmov (Tm.w64And a (.W64Lit 1)) b (.W64Lit 0)
      .IdF 0 .Word64 (Tm.w64ClmulLo a b)
        (Tm.boolIte0 .Word64 (Tm.w64Xor (Tm.w64Shl plo (.W64Lit 1)) tm) (.W64Lit 0)
          (Tm.w64Eq a (.W64Lit 0)))
  | .OP_AX_W64_CLMUL_HI_SPEC, args =>
      let a := args 0; let b := args 1
      let ha := Tm.w64Shr a (.W64Lit 1)
      let plo := Tm.w64ClmulLo ha b
      let phi := Tm.w64ClmulHi ha b
      let hi := Tm.w64Or (Tm.w64Shl phi (.W64Lit 1)) (Tm.w64Shr plo (.W64Lit 63))
      .IdF 0 .Word64 (Tm.w64ClmulHi a b)
        (Tm.boolIte0 .Word64 hi (.W64Lit 0) (Tm.w64Eq a (.W64Lit 0)))

end Silicon2LTT
