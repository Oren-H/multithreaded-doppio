module

public import ConLecheX86.Check.Statement2

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Check.V2

open ConLecheX86.Check
open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-- **The memory handed back at the first call's return**: `callPost` with the work region's bytes named (`w`). -/
def callPostParse [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  pointsToBytesRO a.pins (bytesOf a.pb) ∗
  pointsToBytes a.work w ∗
  textImage code ro k0 k1

/-- **The memory handed over at the second call**: the pin data readable, the work region owned with the bytes `w`, the
text's read-only image. NO input cells. -/
def callPreFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytesRO a.pins (bytesOf a.pb) ∗
  pointsToBytes a.work w ∗
  textImage code ro k0 k1

/-- **The memory handed back at the second call's return**: the pin data and the image unchanged, the work region with any
bytes. -/
def callPostFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  pointsToBytesRO a.pins (bytesOf a.pb) ∗
  memRegion a.work a.wlen ∗
  textImage code ro k0 k1

/-- **Readable at the second call**: the writable part, the pin data, the text's image. NOT the input. -/
def ReadSetFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  WriteSet a t x ∨ InBlock a.pins a.pb.size x ∨ ImageSet code ro k0 k1 x

/-- The run of the second call, its accesses checked. -/
abbrev foldStep [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    MachineState → (MachineState → Prop) → Prop :=
  step1P (ReadSetFold code ro k0 k1 a t) (WriteSet a t) (ExecIn code k0) Host.exe

/-- **A state of the first run that has returned**: the work region's bytes named `w`, of the region's length; an answer
from 1 to 4, never ACCEPT; and `P a w` when the answer is PARSED. -/
def ReturnedParse [Host] (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) (k0 k1 : Nat)
    (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  (∃ w : List (BitVec 8), w.length = a.wlen ∧
    Ret STACK_ROOM (Satisfies (callPostParse code ro k0 k1 a w ∗ R)) ra t st.data ∧
    (st.data.regs.rax.toBitVec = PARSED → P a w)) ∧
  V2.KeptAtReturn t st.data ∧
  1 ≤ st.data.regs.rax.toNat ∧ st.data.regs.rax.toNat ≤ 4

/-- **A state of the second run that has returned with the claim `Claim`.** -/
def ReturnedFold [Host] (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (callPostFold code ro k0 k1 a ∗ R)) ra t st.data ∧
  V2.KeptAtReturn t st.data ∧
  st.data.regs.rax.toNat < 4 ∧ Claim a st.data.regs.rax.toBitVec

/-- **The first call's conclusion.** -/
def ParseConcl (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (callStep code ro k0 k1 a t) (ReturnedParse P code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! PARSE_ENTRY⟩

/-- **The first call's conclusion at the FIRST return.** -/
def ParseConclFirst (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat)
    (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (callStep code ro k0 k1 a t) (BackAt ra t) (ReturnedParse P code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! PARSE_ENTRY⟩

/-- **The second call's conclusion.** -/
def FoldConcl (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (foldStep code ro k0 k1 a t) (ReturnedFold Claim code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! FOLD_ENTRY⟩

/-- **The second call's conclusion at the FIRST return.** -/
def FoldConclFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (foldStep code ro k0 k1 a t) (BackAt ra t) (ReturnedFold Claim code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! FOLD_ENTRY⟩

/-- **Step one at a placement**: every call admitted by the premises has the conclusion `Concl`. -/
def ParseStepAt [Host] (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop)
    (code ro : Program) (k0 k1 : Nat) : Prop :=
  ∀ (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData),
    Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ R)) ra t → ConLecheX86.Check.CallIn a t →
    CodeApart code k0 a t →
    Concl k0 k1 a R ra t

end ConLecheX86.Check.V2
