import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.ReplayC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

/-- The ghost of a call: the two roots beside `names_replay`'s. -/
structure PLArgs extends LArgs where
  t : Nat
  v' : Nat

/-- What a call is given beside its registers. -/
structure PLOK (x : PLArgs) : Prop where
  ok : LOK x.toLArgs
  dt : (x.st.decodeE x.t).isSome = true
  dv : (x.st.decodeE x.v').isSome = true

/-- What holds of the list. -/
def QOK (x : PLArgs) (q' : FrLater.Img) : Prop := FrLater.Holds x.st q' ∧ FrLater.Same x.q q'

/-- What holds of the tables. -/
def VOK (x : PLArgs) (v' : Tabs) : Prop := v'.OK x.st ∧ x.v.Le v'

variable [XHost]

/-- **The contract of `names_pass`**: the answer is 8 only where the names bit is set; the list's clause holds of what it leaves. -/
def passLaterC : Contract PLArgs where
  pre x t := LCells x.toLArgs x.v x.q t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ PLOK x ∧ (t.regs.rdx.toBitVec.toNat = x.t ∧ t.regs.rcx.toBitVec.toNat = x.v' ∧ t.regs.r8.toBitVec.toNat ≤ 1) ∧
    x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ b : Bool, ∃∗ v' : Tabs, ∃∗ q' : FrLater.Img, ⌜(VOK x v' ∧ QOK x q') ∧ (b = true → t.regs.r8.toBitVec.toNat = 1) ∧ s.regs.rax.toBitVec.toNat = 8 * b.toNat⌝ ∗
    LCells x.toLArgs v' q' t.regs.rsp.toBitVec
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := LAcc x.toLArgs t.regs.rsp.toBitVec

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
