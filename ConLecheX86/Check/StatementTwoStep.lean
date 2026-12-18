module

public import ConLecheX86.Check.Statement2
public import ConLecheX86Text.F2

/-!
# The two-step statement: `cl_parse`, then `cl_fold` (the two-call entries)

DEFINITIONS ONLY. Every piece of the one-call statement is used BY NAME from
`ConLecheX86/Check/Statement2.lean`: `CallArgs`, `bytesOf`, `ClaimAcc`, `NO_CLAIM`, `STACK_ROOM`,
`Code`, `textImage`, `ReturnOutside`,
`FirstReach`, `BackAt`, `callPre`, `CallIn`, `V2.ClosedText`,
`V2.CodeApart`, `V2.WriteSet`, `V2.InBlock`,
`V2.ImageSet`, `V2.ExecIn`, `V2.step1P`, `V2.callStep`, `V2.KeptAtReturn`; Kraken's `SysV.Call`, `SysV.Ret`,
`Eventually`; the heap layer's `pointsToBytes`, `pointsToBytesRO`, `memRegion`.

**What it says, in words.** The text is closed (`V2.ClosedText`, which also requires the label `cl_check`) and has
the labels `cl_parse` and `cl_fold`; on a 64-bit platform, at every placement of the text, there is a property `P`
of (the call's arguments, the bytes of the work region) such that
1. (step one) every call of `cl_parse` that the one-call statement admits for `cl_check` (the same premises: the
   input and the pin data readable, the work region zero, the text's data image, System V, the
   writable part apart from the code; no processor premise) returns on every path with every
   access checked as in the one-call statement, the callee-saved registers, `rsp`, the direction flag and the
   mapped addresses kept, the input, the pin data and the image unchanged, `rax` in 1 to 4 (never ACCEPT), and the
   work region holding bytes `w` of its length with `P a w` when `rax` is 4 (PARSED);
2. (step two) every call of `cl_fold` with the SAME arguments `a` and a work region whose bytes `w` (of its
   length) satisfy `P a w`, with the pin data readable with the same bytes and the text's data image, but with NO
   input cells handed over and the input NOT in the readable set, returns on every path in the same sense, with the
   pin data and the image unchanged, `rax` one of the four codes, and an ACCEPT means `PureAccepts a.b`: the input
   of the FIRST call;
and the same two at the FIRST return, for every call whose return address is outside the written `.text`.

**Two forms.** `TwoStepStatementOf` gives the "eventually" form and the first-return form each its own `∃ P`, in
the shape of the one-call statement's `AcceptStatementOf` (closed text ∧ the form "eventually" ∧ the form "first
return"); the theorem `ConLecheX86.Check.Final.f2_two_step` is this form at the checker's text (`TwoStepF2`).
`TwoStepSharedOf` uses ONE `P` for all four clauses; it implies the first form at once.

**A further clause** `TwoStepGuardsOf` (not part of `TwoStepStatementOf`; soundness does not need
it) says what `cl_fold` does on a region that fails one of its seven guards: NO_CLAIM, with the work region's bytes
unchanged. It names the layout of the seven words (`FoldGuardsPass`). `TwoStepGuardsZeroOf` is a layout-free
special case: `cl_fold` on an all-zero region (no parse before it) answers NO_CLAIM and writes nothing.
-/

@[expose] public section

namespace ConLecheX86.Check.V2

open ConLecheX86.Check
open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-! ## 1. The two entries and the new answer -/

/-- The first entry's label (`cl_parse`). -/
def PARSE_ENTRY : Kraken.Label := "cl_parse"

/-- The second entry's label (`cl_fold`). -/
def FOLD_ENTRY : Kraken.Label := "cl_fold"

/-- `cl_parse`'s answer "the region now holds a finished parse" (the layout table's `ANS_PARSED`). Not a verdict. -/
def PARSED : BitVec 64 := 4#64

/-! ## 2. The memory of the two calls -/

/-- **The memory handed back at the first call's return**: the one-call statement's `callPost` with the work
region's bytes named (`w`), so that the second call can be handed exactly these bytes. -/
def callPostParse [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  pointsToBytesRO a.pins (bytesOf a.pb) ∗
  pointsToBytes a.work w ∗
  textImage code ro k0 k1

/-- **The memory handed over at the second call**: the pin data readable with the bytes `pb`, the work region owned
with the bytes `w`, the text's read-only image. NO input cells. -/
def callPreFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytesRO a.pins (bytesOf a.pb) ∗
  pointsToBytes a.work w ∗
  textImage code ro k0 k1

/-- **The memory handed back at the second call's return**: the pin data and the image unchanged, the work region
with any bytes. -/
def callPostFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  pointsToBytesRO a.pins (bytesOf a.pb) ∗
  memRegion a.work a.wlen ∗
  textImage code ro k0 k1

/-! ## 3. The checked step of the second call -/

/-- **Readable at the second call**: the one-call statement's `ReadSet` without the input: the writable part, the
pin data, the text's image. -/
def ReadSetFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  WriteSet a t x ∨ InBlock a.pins a.pb.size x ∨ ImageSet code ro k0 k1 x

/-- The run of the second call, its accesses checked: the one-call statement's `callStep` with `ReadSetFold` in
place of `ReadSet` (the same write set, the same execute set). -/
abbrev foldStep [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    MachineState → (MachineState → Prop) → Prop :=
  step1P (ReadSetFold code ro k0 k1 a t) (WriteSet a t) (ExecIn code k0) Host.exe

/-! ## 4. The returns -/

/-- **A state of the first run that has returned** (the one-call statement's `V2.ReturnedWith` with: the work
region's bytes named `w`, of the region's length; `rax` in 1 to 4, so never ACCEPT; no claim of a verdict; and
`P a w` when `rax` is PARSED). -/
def ReturnedParse [Host] (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) (k0 k1 : Nat)
    (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  (∃ w : List (BitVec 8), w.length = a.wlen ∧
    Ret STACK_ROOM (Satisfies (callPostParse code ro k0 k1 a w ∗ R)) ra t st.data ∧
    (st.data.regs.rax.toBitVec = PARSED → P a w)) ∧
  V2.KeptAtReturn t st.data ∧
  1 ≤ st.data.regs.rax.toNat ∧ st.data.regs.rax.toNat ≤ 4

/-- **A state of the second run that has returned with the claim `Claim`** (the one-call statement's
`V2.ReturnedWith` with `callPostFold`, which has no input cells, in place of `callPost`). -/
def ReturnedFold [Host] (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (callPostFold code ro k0 k1 a ∗ R)) ra t st.data ∧
  V2.KeptAtReturn t st.data ∧
  st.data.regs.rax.toNat < 4 ∧ Claim a st.data.regs.rax.toBitVec

/-! ## 5. The conclusions at one call -/

/-- **The first call's conclusion** (the one-call statement's `V2.CheckConcl` from `cl_parse`, with
`ReturnedParse`). -/
def ParseConcl (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (callStep code ro k0 k1 a t) (ReturnedParse P code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! PARSE_ENTRY⟩

/-- **The first call's conclusion at the FIRST return** (the one-call statement's `V2.CheckConclFirst` from
`cl_parse`). -/
def ParseConclFirst (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat)
    (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (callStep code ro k0 k1 a t) (BackAt ra t) (ReturnedParse P code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! PARSE_ENTRY⟩

/-- **The second call's conclusion** (the one-call statement's `V2.CheckConcl` from `cl_fold`, the input not
readable, with `ReturnedFold`). -/
def FoldConcl (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (foldStep code ro k0 k1 a t) (ReturnedFold Claim code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! FOLD_ENTRY⟩

/-- **The second call's conclusion at the FIRST return** (the one-call statement's `V2.CheckConclFirst` from
`cl_fold`). -/
def FoldConclFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (foldStep code ro k0 k1 a t) (BackAt ra t) (ReturnedFold Claim code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! FOLD_ENTRY⟩

/-! ## 6. The two steps at one placement -/

/-- **Step one at a placement**: every call admitted by the one-call statement's premises (`Call` with
`callPre ∗ R`, `CallIn`, `V2.CodeApart`: the premise line of `V2.CheckBody`, each piece by name) has the
conclusion `Concl`. -/
def ParseStepAt [Host] (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop)
    (code ro : Program) (k0 k1 : Nat) : Prop :=
  ∀ (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData),
    Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ R)) ra t → ConLecheX86.Check.CallIn a t →
    CodeApart code k0 a t →
    Concl k0 k1 a R ra t

/-- **Step two at a placement**: every call with arguments `a` and a work region whose bytes `w`, of the region's
length, satisfy `P a w`, admitted with the memory `callPreFold a w ∗ R` (no input cells), `CallIn a t` (the
same six arguments) and `V2.CodeApart`, has the conclusion `Concl`. -/
def FoldStepAt [Host] (P : CallArgs → List (BitVec 8) → Prop)
    (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop) (code ro : Program) (k0 k1 : Nat) :
    Prop :=
  ∀ (a : CallArgs) (w : List (BitVec 8)) (R : SepProp) (ra : Int64) (t : MachineData),
    P a w → w.length = a.wlen →
    Call STACK_ROOM (Satisfies (callPreFold code ro k0 k1 a w ∗ R)) ra t → ConLecheX86.Check.CallIn a t →
    CodeApart code k0 a t →
    Concl k0 k1 a R ra t

/-! ## 7. The statement (two forms) -/

/-- **The two steps, "eventually" form**: on a 64-bit platform, at every placement, some `P` makes step one with
`ParseConcl P` and step two with `FoldConcl Claim` hold. -/
def TwoStepG (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∃ P : CallArgs → List (BitVec 8) → Prop,
      ParseStepAt (ParseConcl P code ro) code ro k0 k1 ∧
      FoldStepAt P (FoldConcl Claim code ro) code ro k0 k1

/-- **The two steps, first-return form**: the same with `ParseConclFirst P` and `FoldConclFirst Claim`. -/
def TwoStepGFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∃ P : CallArgs → List (BitVec 8) → Prop,
      ParseStepAt (ParseConclFirst P code ro) code ro k0 k1 ∧
      FoldStepAt P (FoldConclFirst Claim code ro) code ro k0 k1

/-- **The two-step statement, form 1 (the one-call statement's shape)**: the text is closed (`V2.ClosedText`), it
has the labels `cl_parse` and `cl_fold`, and the two steps hold in the "eventually" form and in the first-return
form, each with its own `P`, with the claim `ClaimAcc` (an ACCEPT of the second call: `PureAccepts` of the input
of the first). -/
def TwoStepStatementOf (code ro : Program) : Prop :=
  V2.ClosedText code ro ∧
  PARSE_ENTRY ∈ Kraken.Program.labels code ∧
  FOLD_ENTRY ∈ Kraken.Program.labels code ∧
  TwoStepG ClaimAcc code ro ∧
  TwoStepGFirst ClaimAcc code ro

/-- **The two-step statement, form 2 (one `P`)**: as form 1, with ONE `P` for the four clauses. -/
def TwoStepSharedOf (code ro : Program) : Prop :=
  V2.ClosedText code ro ∧
  PARSE_ENTRY ∈ Kraken.Program.labels code ∧
  FOLD_ENTRY ∈ Kraken.Program.labels code ∧
  (System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∃ P : CallArgs → List (BitVec 8) → Prop,
      ParseStepAt (ParseConcl P code ro) code ro k0 k1 ∧
      FoldStepAt P (FoldConcl ClaimAcc code ro) code ro k0 k1 ∧
      ParseStepAt (ParseConclFirst P code ro) code ro k0 k1 ∧
      FoldStepAt P (FoldConclFirst ClaimAcc code ro) code ro k0 k1)

/-! ## 8. A further clause: the seven guards of `cl_fold` (not part of the two-step statement) -/

/-- The eight bytes of `w` from index `i` are the little-endian bytes of `v` (Kraken's `Int.toBytes`, as
`dirImage` writes a data word of the text). -/
def WordAt (w : List (BitVec 8)) (i : Nat) (v : BitVec 64) : Prop :=
  (w.drop i).take 8 = (Int.toBytes 8 v.toInt).map (·.toBitVec)

/-- **`cl_fold`'s boot check and its seven guards pass** on the arguments `a` and the region's bytes `w` (the
start of `cl_fold`'s body). `pad` is `(-work) mod 2 MiB` and `S = work + pad` (the state block; the layout table's
`W_S` is 0). The region holds at least `pad + 2 MiB` bytes, and the 64-bit words of `S` at offsets 4088
(`S_PARSE_DONE`), 512 (`S_WBASE`), 1208 (`S_WORK_LEN`), 1416 (`S_PINS`), 1424 (`S_PINS_LEN`), 1408 (`S_IN`) and
520 (`S_IN_LEN`) are `S`, `S`, `wlen - pad`, `pins`, `pins_len`, `in`, `in_len` (each modulo 2^64; the third is
the text's test "`S_WORK_LEN + pad = wlen`"). -/
def FoldGuardsPass (a : CallArgs) (w : List (BitVec 8)) : Prop :=
  (-a.work).toNat % 2 ^ 21 + 2 ^ 21 ≤ a.wlen ∧
  WordAt w ((-a.work).toNat % 2 ^ 21 + 4088) (a.work + BitVec.ofNat 64 ((-a.work).toNat % 2 ^ 21)) ∧
  WordAt w ((-a.work).toNat % 2 ^ 21 + 512) (a.work + BitVec.ofNat 64 ((-a.work).toNat % 2 ^ 21)) ∧
  WordAt w ((-a.work).toNat % 2 ^ 21 + 1208)
    (BitVec.ofNat 64 a.wlen - BitVec.ofNat 64 ((-a.work).toNat % 2 ^ 21)) ∧
  WordAt w ((-a.work).toNat % 2 ^ 21 + 1416) a.pins ∧
  WordAt w ((-a.work).toNat % 2 ^ 21 + 1424) (BitVec.ofNat 64 a.pb.size) ∧
  WordAt w ((-a.work).toNat % 2 ^ 21 + 1408) a.inp ∧
  WordAt w ((-a.work).toNat % 2 ^ 21 + 520) (BitVec.ofNat 64 a.b.size)

/-- **A state of the second run that gave up with nothing written**: `pc` is the return address; Kraken's System V
return with the memory `callPreFold a w ∗ R` (the work region holding exactly the bytes it was handed); the kept
state; `rax` is NO_CLAIM. -/
def ReturnedGuard [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (w : List (BitVec 8)) (R : SepProp)
    (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (callPreFold code ro k0 k1 a w ∗ R)) ra t st.data ∧
  V2.KeptAtReturn t st.data ∧
  st.data.regs.rax.toBitVec = NO_CLAIM

/-- **The further clause, explicit form**: on a 64-bit platform, at every placement, every call of `cl_fold`
admitted as in step two but on ANY region bytes `w` of the region's length that fail the boot check or a guard
(`¬ FoldGuardsPass a w`) returns on every path with NO_CLAIM and the region unchanged. -/
def TwoStepGuardsOf (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∀ (a : CallArgs) (w : List (BitVec 8)) (R : SepProp) (ra : Int64) (t : MachineData),
      w.length = a.wlen → ¬ FoldGuardsPass a w →
      Call STACK_ROOM (Satisfies (callPreFold code ro k0 k1 a w ∗ R)) ra t → ConLecheX86.Check.CallIn a t →
      CodeApart code k0 a t →
      Eventually (foldStep code ro k0 k1 a t) (ReturnedGuard code ro k0 k1 a w R ra t)
        ⟨t, Kraken.Labels.label! FOLD_ENTRY⟩

/-- **The further clause, layout-free special case**: every call of `cl_fold` on an all-zero work region
(no parse before it), admitted as in step two, returns on every path with NO_CLAIM and the region still zero. -/
def TwoStepGuardsZeroOf (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∀ (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      Call STACK_ROOM (Satisfies (callPreFold code ro k0 k1 a (List.replicate a.wlen 0#8) ∗ R)) ra t →
      ConLecheX86.Check.CallIn a t → CodeApart code k0 a t →
      Eventually (foldStep code ro k0 k1 a t) (ReturnedGuard code ro k0 k1 a (List.replicate a.wlen 0#8) R ra t)
        ⟨t, Kraken.Labels.label! FOLD_ENTRY⟩

/-! ## 9. The instance at the checker's text -/

/-- **The two-step statement at the checker's text**: form 1 (`TwoStepStatementOf`) of the text
`ConLecheX86.Text.F2` (the reader's reading of `text/e358ed43/`), its `.text` `code` and its `.rodata`
`rodata`. -/
def TwoStepF2 : Prop :=
  TwoStepStatementOf ConLecheX86.Text.F2.code ConLecheX86.Text.F2.rodata

end ConLecheX86.Check.V2
