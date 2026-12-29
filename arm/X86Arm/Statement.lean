import X86Arm.Run
import ConLecheStatement.TwoCalls

/-!
# The statement about the checker's two calls, for AArch64

DEFINITIONS ONLY, as in `ConLecheStatement/TwoCalls.lean`, which says the same of the x86-64 text. What does not depend
on the instruction set is taken from there: the arguments (`CallArgs`), the memory assertions, the answers.

**The calling convention** is x86-64's, on the registers that `gpr` names: `view t` is the AArch64 state `t` read in
that way. The stack pointer is `x4`, the return address lies in memory at `x4`, the arguments are in `x7`, `x6`, `x8`
and `x9`, the answer comes back in `x0`. The other registers of AArch64 are not kept.
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Label Labels label!)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap ConLecheX86.Check ConLecheX86.Check.Strong

/-! ## The state -/

/-- The AArch64 state as a caller of x86-64 code sees it. -/
def view (t : AData) : XData where
  regs :=
    { rax := t.regs.X0, rcx := t.regs.X1, rdx := t.regs.X2, rbx := t.regs.X3, rsp := t.regs.X4, rbp := t.regs.X5,
      rsi := t.regs.X6, rdi := t.regs.X7, r8 := t.regs.X8, r9 := t.regs.X9, r10 := t.regs.X10, r11 := t.regs.X11,
      r12 := t.regs.X12, r13 := t.regs.X13, r14 := t.regs.X14, r15 := t.regs.X15 }
  dmem := t.dmem

/-- **The run reaches `post` at the first state that meets `stop`**, on every path. -/
inductive FirstReach {State : Type} (trans : State → (State → Prop) → Prop) (stop post : State → Prop) : State → Prop
  | done (s : State) : stop s → post s → FirstReach trans stop post s
  | step (s : State) (mid : State → Prop) : ¬ stop s → trans s mid → (∀ m, mid m → FirstReach trans stop post m) →
      FirstReach trans stop post s

/-! ## The program in memory -/

section
variable (q : AProg)

/-- Every instruction has four bytes. -/
def Four [l : Layout q] : Prop := ∀ (i : Nat) (x : AInstr), q[i]? = some (.instr x) → l.instrSize i = 4

/-- The addresses of the program `q`'s bytes. -/
def Inside [l : Layout q] (v : Int64) : Prop := ∃ n : Nat, n < Program.size q ∧ v = l.start + .ofNat n

/-- The bytes that a data directive puts in memory at the address `a`. -/
def dirImage [Labels] (d : ADir) (a : Int64) : List (BitVec 8) :=
  match d with
  | .byteArray arr => arr.data.toList.map (·.toBitVec)
  | .word n e => (Int.toBytes n (e.interp! ⟨a, a + .ofNat n⟩).toInt).map (·.toBitVec)
  | _ => []

/-- The read-only image of the directives `ds`, the `i`-th of them at `addr i`. -/
def imageFrom [Labels] (addr : Nat → Int64) : List ADir → Nat → SepProp
  | [], _ => emp
  | d :: ds, i => pointsToBytesRO (addr i).toBitVec (dirImage d (addr i)) ∗ imageFrom addr ds (i + 1)

/-- **The program's data in memory**: read-only cells. -/
def image [Layout q] : SepProp :=
  letI := q.toExecutable.labels
  imageFrom q.toExecutable.addrOf q 0

/-- The addresses of the program's data. -/
def ImageSet [Layout q] (x : Nat) : Prop :=
  letI := q.toExecutable.labels
  ∃ i d, q[i]? = some d ∧
    V2.InBlock (q.toExecutable.addrOf i).toBitVec (dirImage d (q.toExecutable.addrOf i)).length x

/-- The addresses of the program's bytes, without what an alignment leaves open between them. -/
def OwnSet [l : Layout q] (x : Nat) : Prop :=
  ∃ i d, q[i]? = some d ∧ (∀ a, d ≠ .align a none) ∧ V2.InBlock (q.toExecutable.addrOf i).toBitVec (l.size i) x

/-! ## The two calls -/

/-- Readable at the first call: what is writable, the input, the program's data. -/
def ReadParse [Layout q] (a : CallArgs) (t : AData) (x : Nat) : Prop :=
  WriteSet a (view t) x ∨ V2.InBlock a.inp a.b.size x ∨ ImageSet q x

/-- Readable at the second call: what is writable and the program's data. NOT the input. -/
def ReadFold [Layout q] (a : CallArgs) (t : AData) (x : Nat) : Prop :=
  WriteSet a (view t) x ∨ ImageSet q x

/-- **What a caller has to see to**, whatever the call: the registers `CallIn`, no writable byte is a byte of the
program, the return address is none of its addresses. -/
def CallOk [Layout q] (a : CallArgs) (ra : Int64) (t : AData) : Prop :=
  CallIn a (view t) ∧ (∀ x, WriteSet a (view t) x → ¬ OwnSet q x) ∧ ¬ Inside q ra

/-- The memory at the first call: the input (read-only), the work region (zero), the program's data. -/
def preParse [Layout q] (a : CallArgs) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗ pointsToBytes a.work (List.replicate a.wlen 0#8) ∗ image q

/-- The memory at the first call's return: the work region holds `w`. -/
def postParse [Layout q] (a : CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗ pointsToBytes a.work w ∗ image q

/-- The memory at the second call: the work region holds `w`. No input. -/
def preFold [Layout q] (a : CallArgs) (w : List (BitVec 8)) : SepProp :=
  pointsToBytes a.work w ∗ image q

/-- The memory at the second call's return: the work region with any bytes. -/
def postFold [Layout q] (a : CallArgs) : SepProp := memRegion a.work a.wlen ∗ image q

/-- **The first call has returned**: at the return address, with the stack pointer and the registers that are to be
kept, the input and the program's data as before, an answer from 1 to 4 (never ACCEPT), and a work region whose bytes
have `P` when the answer is PARSED. -/
def ReturnedParse [Layout q] (P : CallArgs → List (BitVec 8) → Prop) (a : CallArgs) (R : SepProp) (ra : Int64) (t : AData)
    (st : Kraken.AArch64.MachineState) : Prop :=
  st.pc = ra ∧
  (∃ w : List (BitVec 8), w.length = a.wlen ∧
    Ret STACK_ROOM (Satisfies (postParse q a w ∗ R)) ra (view t) (view st.data) ∧
    (st.data.regs.X0.toBitVec = V2.PARSED → P a w)) ∧
  V2.KeptAtReturn (view t) (view st.data) ∧
  1 ≤ st.data.regs.X0.toNat ∧ st.data.regs.X0.toNat ≤ 4

/-- **The second call has returned with the claim `Claim`**: an answer from 0 to 3, and `Claim a` of it. -/
def ReturnedFold [Layout q] (Claim : CallArgs → BitVec 64 → Prop) (a : CallArgs) (R : SepProp) (ra : Int64) (t : AData)
    (st : Kraken.AArch64.MachineState) : Prop :=
  st.pc = ra ∧
  Ret STACK_ROOM (Satisfies (postFold q a ∗ R)) ra (view t) (view st.data) ∧
  V2.KeptAtReturn (view t) (view st.data) ∧
  st.data.regs.X0.toNat < 4 ∧ Claim a st.data.regs.X0.toBitVec

/-- **The first call**, with every admitted argument, comes to the return address on every path, and is there the first
time in a state that has returned. Every access of the run is checked. -/
def ParseStep [WellFormedLayout q] (P : CallArgs → List (BitVec 8) → Prop) : Prop :=
  ∀ (a : CallArgs) (R : SepProp) (ra : Int64) (t : AData),
    Call STACK_ROOM (Satisfies (preParse q a ∗ R)) ra (view t) → CallOk q a ra t →
    FirstReach (stepA (ReadParse q a t) (WriteSet a (view t)) (ExecIn q) q.toExecutable) (fun st => st.pc = ra)
      (ReturnedParse q P a R ra t) ⟨t, @Labels.label! q.toExecutable.labels V2.PARSE_ENTRY⟩

/-- **The second call**, with the same arguments and a work region whose bytes have `P`. -/
def FoldStep [WellFormedLayout q] (P : CallArgs → List (BitVec 8) → Prop) (Claim : CallArgs → BitVec 64 → Prop) : Prop :=
  ∀ (a : CallArgs) (w : List (BitVec 8)) (R : SepProp) (ra : Int64) (t : AData),
    P a w → w.length = a.wlen →
    Call STACK_ROOM (Satisfies (preFold q a w ∗ R)) ra (view t) → CallOk q a ra t →
    FirstReach (stepA (ReadFold q a t) (WriteSet a (view t)) (ExecIn q) q.toExecutable) (fun st => st.pc = ra)
      (ReturnedFold q Claim a R ra t) ⟨t, @Labels.label! q.toExecutable.labels V2.FOLD_ENTRY⟩

/-- **The statement about the AArch64 program `q`**: it has the two entries, no label twice, and at every placement
with four bytes for each instruction some `P` makes the two steps hold. -/
def TwoStep (Claim : CallArgs → BitVec 64 → Prop) : Prop :=
  V2.PARSE_ENTRY ∈ Program.labels q ∧ V2.FOLD_ENTRY ∈ Program.labels q ∧ (Program.labels q).Nodup ∧
  (System.Platform.numBits = 64 → ∀ [WellFormedLayout q], Four q →
    ∃ P : CallArgs → List (BitVec 8) → Prop, ParseStep q P ∧ FoldStep q P Claim)

end

end X86Arm
