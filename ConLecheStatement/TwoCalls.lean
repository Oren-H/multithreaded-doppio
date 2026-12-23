module

public import Kraken.X64.SysV
public import ConLecheStatement.Text

open Kraken.X64

/-!
# The two calls `cl_parse` and `cl_fold` of a written text

DEFINITIONS ONLY. `Strong.TwoStepStatementWith Claim code ro` says of a text with the `.text` directives `code` and the
`.rodata` directives `ro`:

* the text is closed (`V2.ClosedText`) and has the labels `cl_parse` and `cl_fold`;
* on a 64-bit platform, at every placement of the text there is a property `P` of (the call's arguments, the bytes of
  the work region) such that
  1. every call of `cl_parse` that hands over the input (read-only) and the work region (zero) returns on every path,
     with every access of the run inside what was handed over, the callee-saved registers, the stack pointer, the
     input and the text's data unchanged, an answer from 1 to 4 (never ACCEPT), and a work region whose bytes satisfy
     `P` when the answer is 4 (PARSED);
  2. every call of `cl_fold` with the SAME arguments and a work region whose bytes satisfy `P` returns on every path
     in the same sense, with NO input handed over and none read, an answer from 0 to 3, and the claim `Claim` of that
     answer: a claim about the input of the FIRST call;
* and the same two steps at the FIRST time the run is back at the return address, for every call whose return address
  is outside the text.

`Claim` is a parameter: this module names no function of con-leche. What an ACCEPT claims is said where con-leche's
functions are named. The input may be unmapped between the two calls: the second call hands over no cell of it.
-/

@[expose] public section

namespace ConLecheX86.Check

open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-! ## 1. The answers, the bytes, the first return -/

/-- The answer codes of `cl_fold` (con-leche's exit codes): accept, reject, decline, no claim. -/
def ACCEPT : BitVec 64 := 0#64
def REJECT : BitVec 64 := 1#64
def DECLINE : BitVec 64 := 2#64
def NO_CLAIM : BitVec 64 := 3#64

/-- The bytes of a `ByteArray` as the memory predicates' bytes. -/
def bytesOf (b : ByteArray) : List (BitVec 8) := b.data.toList.map (·.toBitVec)

/-- A buffer that does not wrap past the top of the address space. -/
def SliceOk (p : BitVec 64) (n : Nat) : Prop := p.toNat + n ≤ 2 ^ 64

/-- The stack room of the interface: none. The entries keep their saved registers and their stack inside the work
region; of the caller's stack they use the return cell only. -/
def STACK_ROOM : Nat := 0

/-- **The run reaches `post` at the first state that meets `stop`** (Kraken's `Eventually` with a stop: on every
path, every value the semantics leaves open, the run reaches a state that meets `stop`, no earlier state meets
`stop`, and that first state meets `post`). -/
inductive FirstReach (trans : MachineState → (MachineState → Prop) → Prop) (stop post : MachineState → Prop) :
    MachineState → Prop
  | done (s : MachineState) : stop s → post s → FirstReach trans stop post s
  | step (s : MachineState) (mid : MachineState → Prop) : ¬ stop s → trans s mid →
      (∀ m, mid m → FirstReach trans stop post m) → FirstReach trans stop post s

/-- **Back at the return address**: `pc` is `ra` and `rsp` is as after a `ret` of the call made at `t`. -/
def BackAt (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8

end ConLecheX86.Check

namespace ConLecheX86.Check.V2

open ConLecheX86.Check
open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-! ## 2. The checked step -/

/-- Every address of the access span `r` (Kraken's `Std.Rco Kraken.AddressBound`, bounds in `[0, 2^64]`) lies in
`S`. -/
def SpanIn (S : Nat → Prop) (r : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ x : Nat, r.lower.val ≤ x → x < r.upper.val → S x

/-- **Kraken's `Effects.All` with every access request checked**: as `Kraken.Effects.All`, except that a read request
needs its span in `Rd`, a write request its span in `Wr`, an execute request its span `Ex`. Every fault, an access
outside the data memory included, is `False`; a value the semantics leaves open is quantified. -/
def AllP (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop) (post : MachineState → Prop) : Effects → Prop
  | .done a => post a
  | .unimplemented _ => False
  | .gp_unaligned .. => False
  | .divide_error => False
  | .unaligned_sp .. => False
  | .nonmem_load .. => False
  | .nonmem_store .. => False
  | .nonmem_rmw .. => False
  | @Kraken.Effects.undefined _ α _ cont => ∀ v : α, AllP Rd Wr Ex post (cont v)
  | .require_read_access r cont => SpanIn Rd r ∧ AllP Rd Wr Ex post (cont ())
  | .require_write_access r cont => SpanIn Wr r ∧ AllP Rd Wr Ex post (cont ())
  | .require_exec_access p cont => Ex p ∧ AllP Rd Wr Ex post (cont ())

/-- **The checked step**: Kraken's step (`Executable.step`), its access requests checked. -/
def step1P (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop) (e : Executable) (s : MachineState)
    (post : MachineState → Prop) : Prop :=
  AllP Rd Wr Ex post (Executable.step e s .done)

/-- **The machine state a return keeps** beyond the calling convention: the set of mapped data addresses. No byte
became mapped or unmapped. -/
def KeptAtReturn (t s : MachineData) : Prop :=
  ∀ x : BitVec 64, x ∈ s.dmem ↔ x ∈ t.dmem

/-! ## 3. The two entries and the answer between them -/

/-- The first entry's label. -/
def PARSE_ENTRY : Kraken.Label := "cl_parse"

/-- The second entry's label. -/
def FOLD_ENTRY : Kraken.Label := "cl_fold"

/-- `cl_parse`'s answer "the work region now holds a finished parse". Not a verdict. -/
def PARSED : BitVec 64 := 4#64

end ConLecheX86.Check.V2

namespace ConLecheX86.Check.Strong

open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-! ## 4. What the caller hands over -/

/-- **What the caller hands over**: the input `b` at `inp`, the work region of `wlen` bytes at `work`. The prelude and
the pin list are the text's own data. -/
structure CallArgs where
  inp : BitVec 64
  b : ByteArray
  work : BitVec 64
  wlen : Nat

/-- **The registers of a call**: `rdi, rsi` the input and its length, `r8, r9` the work region and its length; `rdx`
and `rcx` are not named (any value); no buffer wraps past the top of the address space; the stack room does not wrap
below 0. -/
def CallIn (a : CallArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.inp ∧ t.regs.rsi.toNat = a.b.size ∧
  t.regs.r8.toBitVec = a.work ∧ t.regs.r9.toNat = a.wlen ∧
  SliceOk a.inp a.b.size ∧ SliceOk a.work a.wlen ∧
  STACK_ROOM ≤ t.regs.rsp.toNat

/-- **The memory handed over at the first call** besides the return cell and the stack room: the input readable with
the bytes `b` (read-only cells: the return gives them back with the same bytes); the work region owned and holding
zero bytes; the text's read-only image. -/
def callPre [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  pointsToBytes a.work (List.replicate a.wlen 0#8) ∗
  textImage code ro k0 k1

/-- **The memory handed back at the first call's return**: the input and the image unchanged, the work region's bytes
named (`w`), so that the second call can be handed exactly these bytes. -/
def callPostParse [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  pointsToBytes a.work w ∗
  textImage code ro k0 k1

/-- **The memory handed over at the second call**: the work region owned with the bytes `w`, the text's read-only
image. NO input cells. -/
def callPreFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytes a.work w ∗
  textImage code ro k0 k1

/-- **The memory handed back at the second call's return**: the image unchanged, the work region with any bytes. -/
def callPostFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  memRegion a.work a.wlen ∗
  textImage code ro k0 k1

/-! ## 5. What a run may touch -/

/-- **Writable**: the work region and the stack room with the return cell. -/
def WriteSet (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  V2.InBlock a.work a.wlen x ∨
  V2.InBlock (t.regs.rsp.toBitVec - BitVec.ofNat 64 STACK_ROOM) (STACK_ROOM + 8) x

/-- **Readable at the first call**: the writable part, the input, the text's image. -/
def ReadSet [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  WriteSet a t x ∨ V2.InBlock a.inp a.b.size x ∨ V2.ImageSet code ro k0 k1 x

/-- **Readable at the second call**: the writable part and the text's image. NOT the input. -/
def ReadSetFold [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  WriteSet a t x ∨ V2.ImageSet code ro k0 k1 x

/-- **The writable part and the text's instruction bytes are apart**: no address of `WriteSet` is an address of
`V2.CodeSet`. Kraken fetches every instruction from the directive list, never from the data memory, so a write over
the text's bytes would change what the processor runs and nothing that Kraken runs. -/
def CodeApart [Host] (code : Program) (k0 : Nat) (a : CallArgs) (t : MachineData) : Prop :=
  ∀ x : Nat, WriteSet a t x → ¬ V2.CodeSet code k0 x

/-- The run of the first call, its accesses checked against what the call hands over. -/
abbrev callStep [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    MachineState → (MachineState → Prop) → Prop :=
  V2.step1P (ReadSet code ro k0 k1 a t) (WriteSet a t) (V2.ExecIn code k0) Host.exe

/-- The run of the second call, its accesses checked: the same writable and executable parts, the input not
readable. -/
abbrev foldStep [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    MachineState → (MachineState → Prop) → Prop :=
  V2.step1P (ReadSetFold code ro k0 k1 a t) (WriteSet a t) (V2.ExecIn code k0) Host.exe

/-! ## 6. The returns -/

/-- **A state of the first run that has returned**: `pc` is the return address `ra`; Kraken's System V return holds
(`rsp` up by 8, the direction flag clear, `rbx rbp r12 r13 r14 r15` as at the call) with the memory `callPostParse`
at some bytes `w` of the work region's length and the untouched frame `R`; the mapped addresses are kept; the answer
is from 1 to 4, never ACCEPT; and `P a w` holds when it is PARSED. -/
def ReturnedParse [Host] (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) (k0 k1 : Nat)
    (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  (∃ w : List (BitVec 8), w.length = a.wlen ∧
    Ret STACK_ROOM (Satisfies (callPostParse code ro k0 k1 a w ∗ R)) ra t st.data ∧
    (st.data.regs.rax.toBitVec = V2.PARSED → P a w)) ∧
  V2.KeptAtReturn t st.data ∧
  1 ≤ st.data.regs.rax.toNat ∧ st.data.regs.rax.toNat ≤ 4

/-- **A state of the second run that has returned with the claim `Claim`**: as `ReturnedParse`, with the memory
`callPostFold` (the work region with any bytes), an answer from 0 to 3, and `Claim a` of that answer. -/
def ReturnedFold [Host] (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (callPostFold code ro k0 k1 a ∗ R)) ra t st.data ∧
  V2.KeptAtReturn t st.data ∧
  st.data.regs.rax.toNat < 4 ∧ Claim a st.data.regs.rax.toBitVec

/-! ## 7. The conclusions at one call -/

/-- **The first call's conclusion**: every run from `cl_parse` reaches a state that has returned (`Eventually`: on
every path, for every value the semantics leaves open). -/
def ParseConcl (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat) (a : CallArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Eventually (callStep code ro k0 k1 a t) (ReturnedParse P code ro k0 k1 a R ra t)
    ⟨t, Kraken.Labels.label! V2.PARSE_ENTRY⟩

/-- **The first call's conclusion at the FIRST return**: for a return address outside the text, the first state that
is back at the return address has returned. -/
def ParseConclFirst (P : CallArgs → List (BitVec 8) → Prop) (code ro : Program) [Host] (k0 k1 : Nat)
    (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ReturnOutside code k0 ra →
    FirstReach (callStep code ro k0 k1 a t) (BackAt ra t) (ReturnedParse P code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! V2.PARSE_ENTRY⟩

/-- **The second call's conclusion**: every run from `cl_fold` reaches a state that has returned with the claim. -/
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

/-! ## 8. The two steps at one placement -/

/-- **Step one at a placement**: for all call arguments `a`, every frame `R` (the caller's other memory), every return
address `ra` and every entry state `t` that Kraken's System V call admits with the memory `callPre ∗ R`, the registers
`CallIn` and the writable part apart from the code, the conclusion `Concl` holds. -/
def ParseStepAt [Host] (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop)
    (code ro : Program) (k0 k1 : Nat) : Prop :=
  ∀ (a : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData),
    Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ R)) ra t → CallIn a t →
    CodeApart code k0 a t →
    Concl k0 k1 a R ra t

/-- **Step two at a placement**: the same for every call with arguments `a` and a work region whose bytes `w`, of the
region's length, satisfy `P a w`, with the memory `callPreFold a w ∗ R` (no input cells). -/
def FoldStepAt [Host] (P : CallArgs → List (BitVec 8) → Prop)
    (Concl : Nat → Nat → CallArgs → SepProp → Int64 → MachineData → Prop) (code ro : Program) (k0 k1 : Nat) :
    Prop :=
  ∀ (a : CallArgs) (w : List (BitVec 8)) (R : SepProp) (ra : Int64) (t : MachineData),
    P a w → w.length = a.wlen →
    Call STACK_ROOM (Satisfies (callPreFold code ro k0 k1 a w ∗ R)) ra t → CallIn a t →
    CodeApart code k0 a t →
    Concl k0 k1 a R ra t

/-! ## 9. The statement form -/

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

/-- **The two-call statement of a text at the claim `Claim`**: the text is closed, it has the labels `cl_parse` and
`cl_fold`, and the two steps hold in the "eventually" form and in the first-return form. -/
def TwoStepStatementWith (Claim : CallArgs → BitVec 64 → Prop) (code ro : Program) : Prop :=
  V2.ClosedText code ro ∧
  V2.PARSE_ENTRY ∈ Kraken.Program.labels code ∧
  V2.FOLD_ENTRY ∈ Kraken.Program.labels code ∧
  TwoStepG Claim code ro ∧
  TwoStepGFirst Claim code ro

end ConLecheX86.Check.Strong
