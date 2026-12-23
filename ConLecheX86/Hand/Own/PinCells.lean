import X86WP.Heap.Laws
import ConLecheX86.Hand.Own.Weak
import ConLecheX86.Hand.Own.PinConst

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Hand.Own.PinCells

open ConLecheX86.Check (CallArgs SliceOk STACK_ROOM)
open ConLecheX86.Hand.Own.Weak (pnA CallInW)
open ConLecheX86.Hand.Own.PinConst (pnLen)

/-- **The call's registers at a text that holds its pin data**: `CallIn` with `a.pins = pnA` and
`a.pb.size = pnLen` in the place of `rdx = a.pins` and `rcx = a.pb.size`, and `a.pb.size < 2 ^ 64` in the place
of `SliceOk a.pins a.pb.size`. -/
def CallInE [Kraken.Labels] (a : CallArgs) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.inp ∧ t.regs.rsi.toNat = a.b.size ∧
  a.pins = pnA ∧ a.pb.size = pnLen ∧
  t.regs.r8.toBitVec = a.work ∧ t.regs.r9.toNat = a.wlen ∧
  SliceOk a.inp a.b.size ∧ a.pb.size < 2 ^ 64 ∧ SliceOk a.work a.wlen ∧
  STACK_ROOM ≤ t.regs.rsp.toNat

/-- The call's pin fields at a text that holds its pin data: the label's address and the stored length. -/
def PinsAt [Kraken.Labels] (a : CallArgs) : Prop := a.pins = pnA ∧ a.pb.size = pnLen

end ConLecheX86.Hand.Own.PinCells
