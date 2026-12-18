module

public import Leap.Statement.TwoCalls
public import Leap.Statement.OwnAnd

/-!
# The strong statement: a text that holds con-leche's prelude and pin list; an ACCEPT means con-leche's own
# verdict with the `And` pin test

DEFINITIONS ONLY. The base form (`ConLecheX86.Check.V2.AcceptStatementOf` in `OneCall.lean`,
`ConLecheX86.Check.V2.TwoStepStatementOf` in `TwoCalls.lean`) is about a text whose caller hands over the pin data: a pin buffer
`pb` at `pins`, in `rdx` and `rcx`, readable and given back unchanged. Its claim of an ACCEPT is `PureAccepts a.b`:
con-leche's pure checker accepts the input at SOME pin list and SOME prelude.

This module states, beside it and without changing it, the statement of a text that holds its pin data in its own
read-only data, as it already holds its prelude: the caller hands over the input and the work region only, and an
ACCEPT means `PureAcceptsOwnAnd a.b` (con-leche's pure checker, with con-leche's `And` pin test, accepts the input
at con-leche's own built-in prelude and its own pin list). Every piece is the base form's, by name,
except the pieces that name the pin buffer; each of those has a twin here with the pin buffer left out:

* `CallArgs`: the input `b` at `inp`, the work region of `wlen` bytes at `work`; no `pins`, no `pb`.
* `CallIn`: `rdi, rsi` the input, `r8, r9` the work region, as in the base form; `rdx` and `rcx` are not named (any
  value); no buffer wraps past the top of the address space; the stack room as in the base form.
* `callPre`, `callPost`, `callPostParse`, `callPreFold`, `callPostFold`: the base form's memory without the pin
  data's read-only cells.
* `WriteSet` (the base form's, on the new `CallArgs`), `ReadSet` and `ReadSetFold` (the base form's without the pin
  data), `CodeApart`, `callStep`, `foldStep`: the base form's on the new `CallArgs`.
* The returns, the conclusions, the premises, the two-step clauses and the forms: the base form's, word for word, on
  these pieces.
* `ClaimAcc a c := c = ACCEPT → PureAcceptsOwnAnd a.b`: the claim; any other answer claims nothing.

The pin data the text holds are part of its read-only image (`textImage`, the base form's), like its prelude: the
statement says nothing more about them; that they are con-leche's pin list is what an ACCEPT's claim needs, and
a proof of a text has to show it.
-/

@[expose] public section

namespace ConLecheX86.Check.Strong

open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-! ## 1. What the caller hands over, and the claim -/

/-- **What the caller hands over**: the input `b` at `inp`, the work region of `wlen` bytes at `work`. No pin data:
the text holds them. -/
structure CallArgs where
  inp : BitVec 64
  b : ByteArray
  work : BitVec 64
  wlen : Nat

/-- **What a return code claims**: an ACCEPT, that con-leche's pure checker with the `And` pin test accepts the
input at con-leche's own prelude and its own pin list (`PureAcceptsOwnAnd a.b`); any other code, nothing. -/
def ClaimAcc (a : CallArgs) (c : BitVec 64) : Prop :=
  c = ACCEPT → PureAcceptsOwnAnd a.b

/-! ## 2. The call and its memory -/

/-- **The call's registers**: `rdi, rsi` the input and its length, `r8, r9` the work region and its length (the
base form's places); `rdx` and `rcx` are not named; no buffer wraps past the top of the address space; the stack room
does not wrap below 0. -/
def CallIn (a : CallArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.inp ∧ t.regs.rsi.toNat = a.b.size ∧
  t.regs.r8.toBitVec = a.work ∧ t.regs.r9.toNat = a.wlen ∧
  SliceOk a.inp a.b.size ∧ SliceOk a.work a.wlen ∧
  STACK_ROOM ≤ t.regs.rsp.toNat

/-- **The memory handed over at the call** besides the return cell and the stack room: the input readable with the
bytes `b` (read-only cells: the return gives them back with the same bytes); the work region owned and holding zero
bytes; the text's read-only image. -/
def callPre [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  pointsToBytes a.work (List.replicate a.wlen 0#8) ∗
  textImage code ro k0 k1

/-- **The memory handed back at the return**: the input with its bytes unchanged, the work region (any contents
now), the image unchanged. -/
def callPost [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  memRegion a.work a.wlen ∗
  textImage code ro k0 k1

/-! ## 3. The checked step -/

/-- **Writable**: the work region and the stack room with the return cell (the base form's `V2.WriteSet`). -/
def WriteSet (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  V2.InBlock a.work a.wlen x ∨
  V2.InBlock (t.regs.rsp.toBitVec - BitVec.ofNat 64 STACK_ROOM) (STACK_ROOM + 8) x

/-- **Readable**: the writable part, the input, the text's image. -/
def ReadSet [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  WriteSet a t x ∨ V2.InBlock a.inp a.b.size x ∨ V2.ImageSet code ro k0 k1 x

/-- **The writable part and the text's instruction bytes are apart** (the base form's `V2.CodeApart`). -/
def CodeApart [Host] (code : Program) (k0 : Nat) (a : CallArgs) (t : MachineData) : Prop :=
  ∀ x : Nat, WriteSet a t x → ¬ V2.CodeSet code k0 x

/-- The run of a call, its accesses checked against what the call hands over (the base form's `V2.callStep`). -/
abbrev callStep [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    MachineState → (MachineState → Prop) → Prop :=
  V2.step1P (ReadSet code ro k0 k1 a t) (WriteSet a t) (V2.ExecIn code k0) Host.exe

/-! ## 4. One call (the base form's `V2.AcceptStatementOf`) -/

/-- **A state of the run that has returned with the claim `Claim`** (the base form's `V2.ReturnedWith`). -/
def ReturnedWith [Host] (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (callPost code ro k0 k1 a ∗ R)) ra t st.data ∧
  V2.KeptAtReturn t st.data ∧
  st.data.regs.rax.toNat < 4 ∧ Claim a st.data.regs.rax.toBitVec

/-- **The premises of a call** (the base form's `V2.CheckBody`): for every placement of the text, every call
arguments `a`, frame `R`, return address `ra` and entry state `t` that Kraken's System V call admits with the memory
`callPre ∗ R`, the registers `CallIn` and the writable part apart from the code, satisfy `Concl`. -/
def CheckBody (Concl : ∀ [Host], Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop)
    (code ro : Program) : Prop :=
  ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∀ (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ R)) ra t → CallIn a t →
      CodeApart code k0 a t →
      Concl k0 k1 a R ra t

/-- **The conclusion at one call** (the base form's `V2.CheckConcl`). -/
def CheckConcl (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (callStep code ro k0 k1 a t) (ReturnedWith Claim code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! ENTRY⟩

/-- **The statement form** (the base form's `V2.CheckStatementG`). -/
def CheckStatementG (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → CheckBody (CheckConcl Claim code ro) code ro

/-- **The conclusion at one call, at the FIRST return** (the base form's `V2.CheckConclFirst`). -/
def CheckConclFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (callStep code ro k0 k1 a t) (BackAt ra t) (ReturnedWith Claim code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! ENTRY⟩

/-- **The statement form at the FIRST return** (the base form's `V2.CheckStatementGFirst`). -/
def CheckStatementGFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → CheckBody (CheckConclFirst Claim code ro) code ro

/-- **The one-call form at the claim `Claim`** (the base form's `V2.AcceptStatementOf` with `Claim` in the place of
its claim). -/
def AcceptStatementWith (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  V2.ClosedText code ro ∧
  CheckStatementG Claim code ro ∧
  CheckStatementGFirst Claim code ro

/-- **THE STRONG STATEMENT, ONE CALL**: the text is closed; every call of `cl_check` that hands over the input and
the work region returns on every path as the base form says, and an ACCEPT means `PureAcceptsOwnAnd` of the input;
the same at the FIRST return. -/
def AcceptStatementOf (code ro : Program) : Prop :=
  AcceptStatementWith ClaimAcc code ro

/-! ## 5. Two steps (the base form's `V2.TwoStepStatementOf`) -/

/-- **The memory handed back at the first call's return** (the base form's `V2.callPostParse` without the pin data). -/
def callPostParse [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  pointsToBytes a.work w ∗
  textImage code ro k0 k1

/-- **The memory handed over at the second call**: the work region owned with the bytes `w`, the text's read-only
image. NO input cells. -/
def callPreFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytes a.work w ∗
  textImage code ro k0 k1

/-- **The memory handed back at the second call's return**: the image unchanged, the work region with any
bytes. -/
def callPostFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  memRegion a.work a.wlen ∗
  textImage code ro k0 k1

/-- **Readable at the second call**: the writable part and the text's image (no input). -/
def ReadSetFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  WriteSet a t x ∨ V2.ImageSet code ro k0 k1 x

/-- The run of the second call, its accesses checked (the base form's `V2.foldStep`). -/
abbrev foldStep [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    MachineState → (MachineState → Prop) → Prop :=
  V2.step1P (ReadSetFold code ro k0 k1 a t) (WriteSet a t) (V2.ExecIn code k0) Host.exe

/-- **A state of the first run that has returned** (the base form's `V2.ReturnedParse`). -/
def ReturnedParse [Host] (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) (k0 k1 : Nat)
    (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  (∃ w : List (BitVec 8), w.length = a.wlen ∧
    Ret STACK_ROOM (Satisfies (callPostParse code ro k0 k1 a w ∗ R)) ra t st.data ∧
    (st.data.regs.rax.toBitVec = V2.PARSED → P a w)) ∧
  V2.KeptAtReturn t st.data ∧
  1 ≤ st.data.regs.rax.toNat ∧ st.data.regs.rax.toNat ≤ 4

/-- **A state of the second run that has returned with the claim `Claim`** (the base form's `V2.ReturnedFold`). -/
def ReturnedFold [Host] (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (callPostFold code ro k0 k1 a ∗ R)) ra t st.data ∧
  V2.KeptAtReturn t st.data ∧
  st.data.regs.rax.toNat < 4 ∧ Claim a st.data.regs.rax.toBitVec

/-- **The first call's conclusion** (the base form's `V2.ParseConcl`). -/
def ParseConcl (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (callStep code ro k0 k1 a t) (ReturnedParse P code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! V2.PARSE_ENTRY⟩

/-- **The first call's conclusion at the FIRST return** (the base form's `V2.ParseConclFirst`). -/
def ParseConclFirst (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat)
    (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (callStep code ro k0 k1 a t) (BackAt ra t) (ReturnedParse P code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! V2.PARSE_ENTRY⟩

/-- **The second call's conclusion** (the base form's `V2.FoldConcl`). -/
def FoldConcl (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (foldStep code ro k0 k1 a t) (ReturnedFold Claim code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! V2.FOLD_ENTRY⟩

/-- **The second call's conclusion at the FIRST return** (the base form's `V2.FoldConclFirst`). -/
def FoldConclFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (foldStep code ro k0 k1 a t) (BackAt ra t) (ReturnedFold Claim code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! V2.FOLD_ENTRY⟩

/-- **Step one at a placement** (the base form's `V2.ParseStepAt`). -/
def ParseStepAt [Host] (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop)
    (code ro : Program) (k0 k1 : Nat) : Prop :=
  ∀ (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData),
    Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ R)) ra t → CallIn a t →
    CodeApart code k0 a t →
    Concl k0 k1 a R ra t

/-- **Step two at a placement** (the base form's `V2.FoldStepAt`): every call with arguments `a` and a work region
whose bytes `w`, of the region's length, satisfy `P a w`, admitted with the memory `callPreFold a w ∗ R` (no input
cells), the registers `CallIn a t` and the writable part apart from the code, has the conclusion `Concl`. -/
def FoldStepAt [Host] (P : CallArgs → List (BitVec 8) → Prop)
    (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop) (code ro : Program) (k0 k1 : Nat) :
    Prop :=
  ∀ (a : CallArgs) (w : List (BitVec 8)) (R : SepProp) (ra : Int64) (t : MachineData),
    P a w → w.length = a.wlen →
    Call STACK_ROOM (Satisfies (callPreFold code ro k0 k1 a w ∗ R)) ra t → CallIn a t →
    CodeApart code k0 a t →
    Concl k0 k1 a R ra t

/-- **The two steps, "eventually" form** (the base form's `V2.TwoStepG`). -/
def TwoStepG (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∃ P : CallArgs → List (BitVec 8) → Prop,
      ParseStepAt (ParseConcl P code ro) code ro k0 k1 ∧
      FoldStepAt P (FoldConcl Claim code ro) code ro k0 k1

/-- **The two steps, first-return form** (the base form's `V2.TwoStepGFirst`). -/
def TwoStepGFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∃ P : CallArgs → List (BitVec 8) → Prop,
      ParseStepAt (ParseConclFirst P code ro) code ro k0 k1 ∧
      FoldStepAt P (FoldConclFirst Claim code ro) code ro k0 k1

/-- **The two-step form at the claim `Claim`** (the base form's `V2.TwoStepStatementOf` with `Claim` in the place of
its claim). -/
def TwoStepStatementWith (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  V2.ClosedText code ro ∧
  V2.PARSE_ENTRY ∈ Kraken.Program.labels code ∧
  V2.FOLD_ENTRY ∈ Kraken.Program.labels code ∧
  TwoStepG Claim code ro ∧
  TwoStepGFirst Claim code ro

/-- **THE STRONG STATEMENT, TWO STEPS**: the text is closed and has the labels `cl_parse` and `cl_fold`; at every
placement some `P` makes step one (`cl_parse`, the input and the work region handed over) and step two (`cl_fold`
on the same arguments and a region satisfying `P`, no input cells) hold, and an ACCEPT of the second call means
`PureAcceptsOwnAnd` of the input of the first; the same at the FIRST return. -/
def TwoStepStatementOf (code ro : Program) : Prop :=
  TwoStepStatementWith ClaimAcc code ro

end ConLecheX86.Check.Strong
