import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.Hand.Own.PinCells

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre bytesOf textImage)

namespace ConLecheX86.F2.Entries

def ANS_PARSED : BitVec 64 := 4#64

/-- **What a return of `cl_parse` answers**: 1, 2, 3 (NO_CLAIM) or 4 (parsed). No claim. -/
def ParseRes (s : MachineData) : Prop := 1 ≤ s.regs.rax.toNat ∧ s.regs.rax.toNat ≤ 4

variable [XHost]

def clParseC (code ro : Program) (k0 k1 : Nat) (J : CallArgs → SepProp) : Contract CallArgs where
  pre a _ := callPre code ro k0 k1 a
  args a t := ConLecheX86.Hand.Own.PinCells.CallInE a t ∧ ConLecheX86.Check.V2.CodeApart code k0 a t
  post a _ s := if s.regs.rax.toBitVec = ANS_PARSED then J a ∗ anyHeap else anyHeap
  res _ _ s := ParseRes s
  acc a t := ConLecheX86.Prove.F9.Top.CallAcc code ro k0 k1 a t

def GoalParse (code ro : Program) (k0 k1 : Nat) (J : CallArgs → SepProp) : Prop :=
  (clParseC code ro k0 k1 J).Meets 0 (Kraken.Labels.label! "cl_parse")

/-- **The access facts of the second call**: `CallAcc` without the input (the pin data, the work region read and
write, the return cell, the text's image). -/
def CallAccFold (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) : Prop :=
  RdOK a.pins a.pb.size ∧ RdOK a.work a.wlen ∧ WrOK a.work a.wlen ∧
    RdOK t.regs.rsp.toBitVec 8 ∧ WrOK t.regs.rsp.toBitVec 8 ∧
    ∀ x, ConLecheX86.Check.V2.ImageSet code ro k0 k1 x → XHost.rd x

/-- **The memory of the second call**: the pin data read-only with the bytes `a.pb`, the work region owned with
bytes `w` of its length that satisfy `Inv a w`, the text's image. No cell of the input. -/
def callPreFold (code ro : Program) (k0 k1 : Nat) (Inv : CallArgs → List (BitVec 8) → Prop)
    (a : CallArgs) : SepProp :=
  pointsToBytesRO a.pins (bytesOf a.pb) ∗
  (∃∗ w : List (BitVec 8), ⌜w.length = a.wlen ∧ Inv a w⌝ ∗ pointsToBytes a.work w) ∗
  textImage code ro k0 k1

/-- **The contract of `cl_fold`**: `callPreFold`, the args `CallInE`, `CallAccFold`; the answer below 4, and an
ACCEPT claims `ClaimOwn` (con-leche's pure checker with the `And` pin test at its own prelude). `Inv` is a parameter. -/
def clFoldC (code ro : Program) (k0 k1 : Nat) (Inv : CallArgs → List (BitVec 8) → Prop) :
    Contract CallArgs where
  pre a _ := callPreFold code ro k0 k1 Inv a
  args a t := ConLecheX86.Hand.Own.PinCells.CallInE a t ∧ ConLecheX86.Check.V2.CodeApart code k0 a t
  post _ _ _ := anyHeap
  res a _ s := s.regs.rax.toNat < 4 ∧ ConLecheX86.Hand.Own.Claim.ClaimOwn a s.regs.rax.toBitVec
  acc a t := CallAccFold code ro k0 k1 a t

def GoalFold (code ro : Program) (k0 k1 : Nat) (Inv : CallArgs → List (BitVec 8) → Prop) : Prop :=
  (clFoldC code ro k0 k1 Inv).Meets 0 (Kraken.Labels.label! "cl_fold")

end ConLecheX86.F2.Entries
