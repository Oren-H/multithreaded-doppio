module

public import Leap.Statement.OneCall
public import Leap.Statement.OwnAnd

/-!
# The statements: one call, and two calls

Definitions only. `AcceptStatementOf` is the statement of the one-call entry `cl_check`, `TwoStepStatementOf` the
statement of the two entries `cl_parse` and `cl_fold`; `Leap/Statement/AtAsm.lean` states both at the checker's
assembly. The pieces are in `Leap/Statement/OneCall.lean` (the text, its closure, its image, the checked step, the
processor) and `Leap/Statement/OwnAnd.lean` (what an ACCEPT means). The namespace `Strong` and the namespace `V2`
of some pieces are names kept from earlier forms of the statement: the export of the proofs names them.

The text holds con-leche's prelude and its pin data in its own read-only data, so the caller hands over the input
and the work region only (`CallArgs`).

## One call (`AcceptStatementOf`)

* the text is CLOSED (`V2.ClosedText`): its labels are its own, its `.rodata` holds no instruction, and it has no
  form that needs a processor feature beyond x86-64 itself;
* the call (`CheckBody`): at every placement of the text, Kraken's System V call (`SysV.Call`: the return cell at
  `rsp`, `rsp + 8` a multiple of 16, the direction flag clear) with the stack room `STACK_ROOM` (0) and the memory
  `callPre ∗ R` (the input readable with its bytes, the work region owned and zero, the read-only image of the
  text's data, any frame `R`), the arguments in `rdi, rsi, r8, r9` (`CallIn`; `rdx` and `rcx` are not named), and
  the writable part apart from the text's instruction bytes (`CodeApart`);
* the run (`callStep`): every access checked. Writes go only into the work region and the return cell
  (`WriteSet`); reads only there, into the input and into the text's image (`ReadSet`); execution stays in the
  written `.text`;
* the return (`ReturnedWith`): the run reaches the return address with Kraken's System V return (`SysV.Ret`: `rsp`
  back up by 8, the direction flag clear, `rbx rbp r12 r13 r14 r15` as at the call, the memory `callPost ∗ R`: the
  input and the image with the same bytes, the work region with any bytes, the frame `R` untouched), the set of
  mapped data addresses kept, `rax` one of the four codes and the claim of `rax` (`ClaimAcc`: an ACCEPT means
  `PureAcceptsOwnAnd` of the input); on every path (`Eventually`: every choice the semantics leaves open is
  quantified). The statement has no branch in which a run stops anywhere else: every run returns;
* the first-return form (`CheckStatementGFirst`): the same at the FIRST time the run is back at the return address
  with `rsp` as after a `ret`, for every call whose return address is outside the written `.text`
  (`ReturnOutside`);
* the premise that Lean is a 64-bit build (`System.Platform.numBits = 64`).

## Two calls (`TwoStepStatementOf`)

The text is closed and has the labels `cl_parse` and `cl_fold`; on a 64-bit platform, at every placement of the
text, there is a property `P` of (the call's arguments, the bytes of the work region) such that
1. (step one) every call of `cl_parse` under the premises of the one-call statement returns on every path, with
   every access checked, the callee-saved registers, `rsp`, the direction flag and the mapped addresses kept, the
   input and the image unchanged, `rax` in 1 to 4 (never ACCEPT), and the work region holding bytes `w` of its
   length with `P a w` when `rax` is 4 (PARSED);
2. (step two) every call of `cl_fold` with the SAME arguments `a` and a work region whose bytes `w` (of its
   length) satisfy `P a w`, with the text's data image, but with NO input cells handed over and the input NOT in
   the readable set, returns on every path in the same sense, with the image unchanged, `rax` one of the four
   codes, and an ACCEPT means `PureAcceptsOwnAnd a.b`: the input of the FIRST call;

and the same two at the FIRST return, for every call whose return address is outside the written `.text`. The
"eventually" form and the first-return form each have their own `∃ P`.

The pin data the text holds are part of its read-only image (`textImage`), like its prelude: the statement says
nothing more about them; that they are con-leche's pin list is what an ACCEPT's claim needs, and a proof of a text
has to show it.

The forms take the claim as a parameter (`AcceptStatementWith`, `TwoStepStatementWith`), so that a statement can be
read at another claim that follows from `ClaimAcc` (`Leap/Sound.lean`: no proof of `False` in the file).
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

/-- **The call's registers**: `rdi, rsi` the input and its length, `r8, r9` the work region and its length; `rdx`
and `rcx` are not named; no buffer wraps past the top of the address space; the stack room does not wrap below
0. -/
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

/-- **Writable**: the work region and the stack room with the return cell. -/
def WriteSet (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  V2.InBlock a.work a.wlen x ∨
  V2.InBlock (t.regs.rsp.toBitVec - BitVec.ofNat 64 STACK_ROOM) (STACK_ROOM + 8) x

/-- **Readable**: the writable part, the input, the text's image. -/
def ReadSet [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  WriteSet a t x ∨ V2.InBlock a.inp a.b.size x ∨ V2.ImageSet code ro k0 k1 x

/-- **The writable part and the text's instruction bytes are apart**: no address of `WriteSet` is an address of
`V2.CodeSet`. Kraken fetches every instruction from the directive list, never from the data memory, so a write
over the text's bytes would change what the processor runs and nothing that Kraken runs. Both sets are taken
modulo 2^64, so no overlap hides behind a wrap. The text's DATA image needs no such premise: its cells are in
`callPre`, apart from the work region by the separating conjunction and from the return cell by Kraken's `Call`. A
READ of the text's bytes needs none: where a read-only block of `callPre` holds a byte, the processor reads that
byte. -/
def CodeApart [Host] (code : Program) (k0 : Nat) (a : CallArgs) (t : MachineData) : Prop :=
  ∀ x : Nat, WriteSet a t x → ¬ V2.CodeSet code k0 x

/-- The run of a call: Kraken's step, its accesses checked against what the call hands over (`V2.step1P`). -/
abbrev callStep [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    MachineState → (MachineState → Prop) → Prop :=
  V2.step1P (ReadSet code ro k0 k1 a t) (WriteSet a t) (V2.ExecIn code k0) Host.exe

/-! ## 4. One call -/

/-- **A state of the run that has returned with the claim `Claim`**: `pc` is the return address `ra`; Kraken's
System V return holds (`rsp` up by 8, the direction flag clear, `rbx rbp r12..r15` kept, and the memory: the return
cell and the stack room owned, `callPost` and the untouched frame `R`); the set of mapped data addresses is kept
(`V2.KeptAtReturn`); `rax` is one of the four codes and `Claim a` holds of it. -/
def ReturnedWith [Host] (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (callPost code ro k0 k1 a ∗ R)) ra t st.data ∧
  V2.KeptAtReturn t st.data ∧
  st.data.regs.rax.toNat < 4 ∧ Claim a st.data.regs.rax.toBitVec

/-- **The premises of a call**: for every placement of the text (every host program with the `.text` fragment at
`k0` and the `.rodata` fragment at `k1`, every well-formed layout of it), every call arguments `a`, frame `R`,
return address `ra` and entry state `t` that Kraken's System V call admits with the memory `callPre ∗ R`, the
registers `CallIn` and the writable part apart from the code, satisfy `Concl`. -/
def CheckBody (Concl : ∀ [Host], Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop)
    (code ro : Program) : Prop :=
  ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∀ (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ R)) ra t → CallIn a t →
      CodeApart code k0 a t →
      Concl k0 k1 a R ra t

/-- **The conclusion at one call**: every run from the entry `cl_check` reaches a state that has returned with the
claim (`Eventually`: on every path, every value the semantics leaves open). -/
def CheckConcl (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (callStep code ro k0 k1 a t) (ReturnedWith Claim code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! ENTRY⟩

/-- **The statement form**: on a 64-bit platform, every call has the conclusion. -/
def CheckStatementG (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → CheckBody (CheckConcl Claim code ro) code ro

/-- **The conclusion at one call, at the FIRST return**: for a return address outside the written `.text`, the
first state that is back at the return address has returned with the claim. -/
def CheckConclFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (callStep code ro k0 k1 a t) (BackAt ra t) (ReturnedWith Claim code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! ENTRY⟩

/-- **The statement form at the FIRST return.** -/
def CheckStatementGFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → CheckBody (CheckConclFirst Claim code ro) code ro

/-- **The one-call form at the claim `Claim`**: the text is closed, and the statement form holds at it both ways
("eventually", and at the first return). -/
def AcceptStatementWith (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  V2.ClosedText code ro ∧
  CheckStatementG Claim code ro ∧
  CheckStatementGFirst Claim code ro

/-- **THE STATEMENT, ONE CALL**: the text is closed (`V2.ClosedText`); on a 64-bit platform, at every placement,
every call of `cl_check` that hands over the input and the work region as Kraken's System V call, `callPre`,
`CallIn` and `CodeApart` say returns on every path, with every access of the run checked, keeps `rbx rbp r12..r15`,
`rsp`, the direction flag and the mapped addresses, gives back the input and the image unchanged, the work region
with any bytes and every other byte untouched, answers one of the four codes, and an ACCEPT means
`PureAcceptsOwnAnd` of the input; the same at the FIRST return, for every call whose return address is outside the
written `.text`. -/
def AcceptStatementOf (code ro : Program) : Prop :=
  AcceptStatementWith ClaimAcc code ro

/-! ## 5. Two calls -/

/-- **The memory handed back at the first call's return**: `callPost` with the work region's bytes named (`w`), so
that the second call can be handed exactly these bytes. -/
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

/-- The run of the second call: Kraken's step, its accesses checked; the input is not readable. -/
abbrev foldStep [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    MachineState → (MachineState → Prop) → Prop :=
  V2.step1P (ReadSetFold code ro k0 k1 a t) (WriteSet a t) (V2.ExecIn code k0) Host.exe

/-- **A state of the first run that has returned**: as `ReturnedWith`, with the work region holding bytes `w` of
its length, `P a w` when the answer is PARSED, and `rax` in 1 to 4 (never ACCEPT). -/
def ReturnedParse [Host] (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) (k0 k1 : Nat)
    (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  (∃ w : List (BitVec 8), w.length = a.wlen ∧
    Ret STACK_ROOM (Satisfies (callPostParse code ro k0 k1 a w ∗ R)) ra t st.data ∧
    (st.data.regs.rax.toBitVec = V2.PARSED → P a w)) ∧
  V2.KeptAtReturn t st.data ∧
  1 ≤ st.data.regs.rax.toNat ∧ st.data.regs.rax.toNat ≤ 4

/-- **A state of the second run that has returned with the claim `Claim`**: as `ReturnedWith`, with the memory
`callPostFold` (no input cells). -/
def ReturnedFold [Host] (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (callPostFold code ro k0 k1 a ∗ R)) ra t st.data ∧
  V2.KeptAtReturn t st.data ∧
  st.data.regs.rax.toNat < 4 ∧ Claim a st.data.regs.rax.toBitVec

/-- **The first call's conclusion**: every run from the entry `cl_parse` reaches a state that has returned. -/
def ParseConcl (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (callStep code ro k0 k1 a t) (ReturnedParse P code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! V2.PARSE_ENTRY⟩

/-- **The first call's conclusion at the FIRST return.** -/
def ParseConclFirst (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat)
    (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (callStep code ro k0 k1 a t) (BackAt ra t) (ReturnedParse P code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! V2.PARSE_ENTRY⟩

/-- **The second call's conclusion**: every run from the entry `cl_fold` reaches a state that has returned with the
claim. -/
def FoldConcl (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (foldStep code ro k0 k1 a t) (ReturnedFold Claim code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! V2.FOLD_ENTRY⟩

/-- **The second call's conclusion at the FIRST return.** -/
def FoldConclFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (foldStep code ro k0 k1 a t) (BackAt ra t) (ReturnedFold Claim code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! V2.FOLD_ENTRY⟩

/-- **Step one at a placement**: every call under the premises of the one-call statement has the conclusion
`Concl`. -/
def ParseStepAt [Host] (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop)
    (code ro : Program) (k0 k1 : Nat) : Prop :=
  ∀ (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData),
    Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ R)) ra t → CallIn a t →
    CodeApart code k0 a t →
    Concl k0 k1 a R ra t

/-- **Step two at a placement**: every call with arguments `a` and a work region whose bytes `w`, of the region's
length, satisfy `P a w`, admitted with the memory `callPreFold a w ∗ R` (no input cells), the registers `CallIn a t`
and the writable part apart from the code, has the conclusion `Concl`. -/
def FoldStepAt [Host] (P : CallArgs → List (BitVec 8) → Prop)
    (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop) (code ro : Program) (k0 k1 : Nat) :
    Prop :=
  ∀ (a : CallArgs) (w : List (BitVec 8)) (R : SepProp) (ra : Int64) (t : MachineData),
    P a w → w.length = a.wlen →
    Call STACK_ROOM (Satisfies (callPreFold code ro k0 k1 a w ∗ R)) ra t → CallIn a t →
    CodeApart code k0 a t →
    Concl k0 k1 a R ra t

/-- **The two steps, "eventually" form**: on a 64-bit platform, at every placement, some `P` joins step one and
step two. -/
def TwoStepG (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∃ P : CallArgs → List (BitVec 8) → Prop,
      ParseStepAt (ParseConcl P code ro) code ro k0 k1 ∧
      FoldStepAt P (FoldConcl Claim code ro) code ro k0 k1

/-- **The two steps, first-return form**, with a `P` of its own. -/
def TwoStepGFirst (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  System.Platform.numBits = 64 → ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∃ P : CallArgs → List (BitVec 8) → Prop,
      ParseStepAt (ParseConclFirst P code ro) code ro k0 k1 ∧
      FoldStepAt P (FoldConclFirst Claim code ro) code ro k0 k1

/-- **The two-call form at the claim `Claim`**: the text is closed, has the labels `cl_parse` and `cl_fold`, and the
two steps hold at it both ways. -/
def TwoStepStatementWith (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  V2.ClosedText code ro ∧
  V2.PARSE_ENTRY ∈ Kraken.Program.labels code ∧
  V2.FOLD_ENTRY ∈ Kraken.Program.labels code ∧
  TwoStepG Claim code ro ∧
  TwoStepGFirst Claim code ro

/-- **THE STATEMENT, TWO CALLS**: the text is closed and has the labels `cl_parse` and `cl_fold`; at every
placement some `P` makes step one (`cl_parse`, the input and the work region handed over) and step two (`cl_fold`
on the same arguments and a region satisfying `P`, no input cells) hold, and an ACCEPT of the second call means
`PureAcceptsOwnAnd` of the input of the first; the same at the FIRST return. -/
def TwoStepStatementOf (code ro : Program) : Prop :=
  TwoStepStatementWith ClaimAcc code ro

end ConLecheX86.Check.Strong
