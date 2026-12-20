module

public import Leap.Binary.Machine
public import Leap.Statement.Strong

/-!
# The statements of a call, at the bytes

DEFINITIONS ONLY. `Leap/Statement/Strong.lean` states what a call of the checker does for a Kraken program at
every placement. This file states the same of the bytes of a binary: a checker is its code section and its table
section (`Image`), at the addresses where the loader puts them, and it runs as `Leap/Binary/Machine.lean` says
bytes run. No Kraken program, no layout, no label and no reader of assembly appears here.

A statement here is what `Strong.lean`'s is, piece by piece, with three replacements:

* the text's image in memory (`textImage`) is the table section in memory (`Loaded c.tables`), and the addresses
  of that image (`V2.ImageSet`) are the addresses of the table section (`Image.Tables`);
* the run is the run of the bytes of the code section (`Leap.Machine.step [c.text]`), not Kraken's step of a
  program: the machine fetches at `pc` what `Leap.Bytes.decode` reads there and runs it as Kraken's semantics of
  that instruction says, with the same checks of every access;
* the entry is an offset in the code section, and "the return address is outside the text" is "outside the code
  section" (`Image.Outside`); the writable part is apart from the addresses of the code section (`Image.Apart`).

What a call hands over (`Strong.CallArgs`), its registers (`Strong.CallIn`), the writable addresses
(`Strong.WriteSet`), Kraken's call and return under the System V convention, the heap predicates, the answer codes
and the claim are `Strong.lean`'s own, by name.

That a binary's sections meet these statements is a theorem of `Leap/Binary/`, proved from the theorems of
`Challenge.lean` and of `Leap/Bytes/`.
-/

@[expose] public section

namespace Leap.Machine

open Leap.Bytes
open ConLecheX86.Check
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-- **A checker as bytes**: its code section and its table section. -/
structure Image where
  text : Section
  tables : Section

namespace Image

variable (c : Image)

/-! ## The memory of a call -/

/-- **The memory handed over at the call** besides the return cell: the input readable with its bytes, the work
region owned and holding zero bytes, the table section in memory. -/
def pre (a : Strong.CallArgs) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  pointsToBytes a.work (List.replicate a.wlen 0#8) ∗
  Loaded c.tables

/-- **The memory handed back at the return**: the input and the table section unchanged, the work region with
any contents. -/
def post (a : Strong.CallArgs) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  memRegion a.work a.wlen ∗
  Loaded c.tables

/-- The memory handed back at the first call's return: the work region holds the bytes `w`. -/
def postParse (a : Strong.CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗
  pointsToBytes a.work w ∗
  Loaded c.tables

/-- The memory handed over at the second call: the work region with the bytes `w`, the table section. No input
cells. -/
def preFold (a : Strong.CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytes a.work w ∗
  Loaded c.tables

/-- The memory handed back at the second call's return. -/
def postFold (a : Strong.CallArgs) : SepProp :=
  memRegion a.work a.wlen ∗
  Loaded c.tables

/-! ## The addresses a call may touch -/

/-- The addresses of the table section. -/
def Tables (x : Nat) : Prop := V2.InBlock (BitVec.ofNat 64 c.tables.addr) c.tables.size x

/-- The addresses of the code section. -/
def CodeBytes (x : Nat) : Prop := V2.InBlock (BitVec.ofNat 64 c.text.addr) c.text.size x

/-- **Readable**: the writable part, the input, the table section. -/
def readSet (a : Strong.CallArgs) (t : MachineData) (x : Nat) : Prop :=
  Strong.WriteSet a t x ∨ V2.InBlock a.inp a.b.size x ∨ c.Tables x

/-- **Readable at the second call**: the writable part and the table section (no input). -/
def readSetFold (a : Strong.CallArgs) (t : MachineData) (x : Nat) : Prop :=
  Strong.WriteSet a t x ∨ c.Tables x

/-- **The writable part and the code section are apart.** -/
def Apart (a : Strong.CallArgs) (t : MachineData) : Prop :=
  ∀ x : Nat, Strong.WriteSet a t x → ¬ c.CodeBytes x

/-- **The return address is not an address of the code section.** -/
def Outside (ra : Int64) : Prop := ¬ ∃ off, off < c.text.size ∧ ra = c.text.at off

/-- The run of a call: the bytes of the code section, every access checked against what the call hands over. -/
abbrev callStep (a : Strong.CallArgs) (t : MachineData) : MachineState → (MachineState → Prop) → Prop :=
  Leap.Machine.step [c.text] (c.readSet a t) (Strong.WriteSet a t)

/-- The run of the second call. -/
abbrev foldStep (a : Strong.CallArgs) (t : MachineData) : MachineState → (MachineState → Prop) → Prop :=
  Leap.Machine.step [c.text] (c.readSetFold a t) (Strong.WriteSet a t)

/-! ## One call -/

/-- **A state of the run that has returned with the claim `Claim`**: as `Strong.ReturnedWith`. -/
def Returned (Claim : Strong.CallArgs → BitVec 64 → Prop) (a : Strong.CallArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (c.post a ∗ R)) ra t st.data ∧
  V2.KeptAtReturn t st.data ∧
  st.data.regs.rax.toNat < 4 ∧ Claim a st.data.regs.rax.toBitVec

/-- **THE STATEMENT OF ONE CALL, AT THE BYTES.** `entry` is the offset of the entry in the code section. On a
64-bit platform, every call of the entry by the System V convention, with the input readable, the work region
owned and zero, the table section in memory, the registers of `Strong.CallIn` and the writable part apart from the
code section, runs the bytes of the code section, with every access checked, to a state that has returned with
the claim, on every path; and when the return address is outside the code section, the first state that is back
at the return address is such a state. -/
def AcceptStatement (Claim : Strong.CallArgs → BitVec 64 → Prop) (entry : Nat) : Prop :=
  System.Platform.numBits = 64 →
    ∀ (a : Strong.CallArgs) (R : SepProp) (ra : Int64) (t : MachineData),
      Call STACK_ROOM (Satisfies (c.pre a ∗ R)) ra t → Strong.CallIn a t → c.Apart a t →
        Eventually (c.callStep a t) (c.Returned Claim a R ra t) ⟨t, c.text.at entry⟩ ∧
        (c.Outside ra →
          FirstReach (c.callStep a t) (BackAt ra t) (c.Returned Claim a R ra t) ⟨t, c.text.at entry⟩)

/-! ## Two calls -/

/-- A state of the first run that has returned: as `Strong.ReturnedParse`. -/
def ReturnedParse (P : Strong.CallArgs → List (BitVec 8) → Prop) (a : Strong.CallArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  (∃ w : List (BitVec 8), w.length = a.wlen ∧
    Ret STACK_ROOM (Satisfies (c.postParse a w ∗ R)) ra t st.data ∧
    (st.data.regs.rax.toBitVec = V2.PARSED → P a w)) ∧
  V2.KeptAtReturn t st.data ∧
  1 ≤ st.data.regs.rax.toNat ∧ st.data.regs.rax.toNat ≤ 4

/-- A state of the second run that has returned with the claim: as `Strong.ReturnedFold`. -/
def ReturnedFold (Claim : Strong.CallArgs → BitVec 64 → Prop) (a : Strong.CallArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (c.postFold a ∗ R)) ra t st.data ∧
  V2.KeptAtReturn t st.data ∧
  st.data.regs.rax.toNat < 4 ∧ Claim a st.data.regs.rax.toBitVec

/-- The premises of the first call. -/
def ParseCall (a : Strong.CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  Call STACK_ROOM (Satisfies (c.pre a ∗ R)) ra t ∧ Strong.CallIn a t ∧ c.Apart a t

/-- The premises of the second call, on a work region with the bytes `w`. -/
def FoldCall (a : Strong.CallArgs) (w : List (BitVec 8)) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  w.length = a.wlen ∧ Call STACK_ROOM (Satisfies (c.preFold a w ∗ R)) ra t ∧ Strong.CallIn a t ∧ c.Apart a t

/-- **THE STATEMENT OF THE TWO CALLS, AT THE BYTES.** `parse` and `fold` are the offsets of the two entries in
the code section. On a 64-bit platform there is a property `P` of the call's arguments and the bytes of the work
region such that every call of the first entry under the premises of the one-call statement returns, on every
path, with the answer 1 to 4 and, at the answer PARSED, a work region whose bytes satisfy `P`; and every call of
the second entry with the same arguments on a work region whose bytes satisfy `P`, with no input cells, returns
with the claim. The same, with a `P` of its own, at the first return. -/
def TwoStepStatement (Claim : Strong.CallArgs → BitVec 64 → Prop) (parse fold : Nat) : Prop :=
  System.Platform.numBits = 64 →
    (∃ P : Strong.CallArgs → List (BitVec 8) → Prop,
      (∀ a R ra t, c.ParseCall a R ra t →
        Eventually (c.callStep a t) (c.ReturnedParse P a R ra t) ⟨t, c.text.at parse⟩) ∧
      (∀ a w R ra t, P a w → c.FoldCall a w R ra t →
        Eventually (c.foldStep a t) (c.ReturnedFold Claim a R ra t) ⟨t, c.text.at fold⟩)) ∧
    (∃ P : Strong.CallArgs → List (BitVec 8) → Prop,
      (∀ a R ra t, c.ParseCall a R ra t → c.Outside ra →
        FirstReach (c.callStep a t) (BackAt ra t) (c.ReturnedParse P a R ra t) ⟨t, c.text.at parse⟩) ∧
      (∀ a w R ra t, P a w → c.FoldCall a w R ra t → c.Outside ra →
        FirstReach (c.foldStep a t) (BackAt ra t) (c.ReturnedFold Claim a R ra t) ⟨t, c.text.at fold⟩))

end Image

end Leap.Machine
