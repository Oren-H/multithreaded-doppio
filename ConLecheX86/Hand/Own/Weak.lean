module

public import ConLecheX86.Check.StatementTwoStep
public import ConLecheX86.Hand.Own.Claim
public import ConLecheX86.Isa.FirstReturnV2

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Hand.Own.Weak

open ConLecheX86.Check ConLecheX86.Hand.Own.Claim
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-- The address of the text's pin data (the label `pn_data__bytes`). -/
abbrev pnA [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! "pn_data__bytes").toBitVec

/-- **The call's registers at a text that holds its pin data `P`**: `CallIn` with `a.pins = pnA` and
`a.pb = P` in the place of `rdx = a.pins` and `rcx = a.pb.size`, and `a.pb.size < 2 ^ 64` in the place of
`SliceOk a.pins a.pb.size`. -/
def CallInW [Kraken.Labels] (P : ByteArray) (a : CallArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.inp ∧ t.regs.rsi.toNat = a.b.size ∧
  a.pins = pnA ∧ a.pb = P ∧
  t.regs.r8.toBitVec = a.work ∧ t.regs.r9.toNat = a.wlen ∧
  SliceOk a.inp a.b.size ∧ a.pb.size < 2 ^ 64 ∧ SliceOk a.work a.wlen ∧
  STACK_ROOM ≤ t.regs.rsp.toNat

/-- `V2.ParseStepAt` with the call predicate `CI` in the place of `CallIn`. -/
def ParseStepAtW [Host] (CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop) (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop)
    (code ro : Program) (k0 k1 : Nat) : Prop :=
  ∀ (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData),
    Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ R)) ra t → CI a t →
    V2.CodeApart code k0 a t →
    Concl k0 k1 a R ra t

/-- `V2.FoldStepAt` with the call predicate `CI` in the place of `CallIn`. -/
def FoldStepAtW [Host] (CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop) (Q : CallArgs → List (BitVec 8) → Prop)
    (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop) (code ro : Program) (k0 k1 : Nat) :
    Prop :=
  ∀ (a : CallArgs) (w : List (BitVec 8)) (R : SepProp) (ra : Int64) (t : MachineData),
    Q a w → w.length = a.wlen →
    Call STACK_ROOM (Satisfies (V2.callPreFold code ro k0 k1 a w ∗ R)) ra t → CI a t →
    V2.CodeApart code k0 a t →
    Concl k0 k1 a R ra t

/-- `V2.TwoStepG` with the call predicate `CI` in the place of `CallIn`. -/
def TwoStepGW (CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop) (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∃ Q : CallArgs → List (BitVec 8) → Prop,
      ParseStepAtW CI (V2.ParseConcl Q code ro) code ro k0 k1 ∧
      FoldStepAtW CI Q (V2.FoldConcl Claim code ro) code ro k0 k1

/-- `V2.ParseConcl` with every step made in the text. -/
def ParseConclIn (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (V2.FirstReturn.StepIn code k0 (V2.callStep code ro k0 k1 a t)) (V2.ReturnedParse P code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! V2.PARSE_ENTRY⟩

/-- `V2.FoldConcl` with every step made in the text. -/
def FoldConclIn (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (V2.FirstReturn.StepIn code k0 (V2.foldStep code ro k0 k1 a t)) (V2.ReturnedFold Claim code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! V2.FOLD_ENTRY⟩

/-- `TwoStepGW` with every step made in the text: what the proofs about the routines give. -/
def TwoStepGWIn (CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop) (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∃ Q : CallArgs → List (BitVec 8) → Prop,
      ParseStepAtW CI (ParseConclIn Q code ro) code ro k0 k1 ∧
      FoldStepAtW CI Q (FoldConclIn Claim code ro) code ro k0 k1

/-- `V2.TwoStepGFirst` with the call predicate `CI` in the place of `CallIn`. -/
def TwoStepGFirstW (CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop) (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∃ Q : CallArgs → List (BitVec 8) → Prop,
      ParseStepAtW CI (V2.ParseConclFirst Q code ro) code ro k0 k1 ∧
      FoldStepAtW CI Q (V2.FoldConclFirst Claim code ro) code ro k0 k1

/-- **The two-call form with the claim `ClaimOwn` at the call predicate `CI`**: the text is closed, it has the labels
`cl_parse` and `cl_fold`, and the two steps hold in the "eventually" form and in the first-return form. -/
def TwoStepOwnW (CI : ∀ [Kraken.Labels], CallArgs → MachineData → Prop) (code ro : Program) : Prop :=
  V2.ClosedText code ro ∧
  V2.PARSE_ENTRY ∈ Kraken.Program.labels code ∧
  V2.FOLD_ENTRY ∈ Kraken.Program.labels code ∧
  TwoStepGW CI ClaimOwn code ro ∧
  TwoStepGFirstW CI ClaimOwn code ro

end ConLecheX86.Hand.Own.Weak
