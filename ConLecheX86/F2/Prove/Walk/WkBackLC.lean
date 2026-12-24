import ConLecheX86.F2.Prove.Walk.LrDoorC
import ConLecheX86.Hand.Kept.DoorCells
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (DoorW doorWords doorCellsE)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.F2.Prove.Walk

def doorAtL (t : MachineData) (w : DoorW) : DoorW := { w with sp := t.regs.rsp.toBitVec, d := 4294967295#32 }

variable [XHost]

def WkBackL (V : Tables2) (Λ : LvSide) (en : BitVec 32) (dm dd : Nat) : Prop :=
  ∀ (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) (w : DoorW) (s : MachineState), (lrDC V Λ en dm dd).args x t.noMem → (lrDC V Λ en dm dd).acc x t.noMem → StackOK dd t → dd < 2 ^ 64 →
    t.regs.rsp.toBitVec.toNat % 16 = 8 →
    LrBackX (x.marked x.ws.nst.wk.mark) dd (doorWords t.regs.r14.toBitVec (doorAtL t w) ∗ (((t.regs.r14.toBitVec + 4020#64) ↦₃₂ en) ∗ (((t.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ R))) ra t s →
    Runs (Kraken.Labels.label! "wk_back") s.data ((lrDC V Λ en dm dd).Outcome dd x (doorCellsE t.regs.r14.toBitVec en ∗ R) ra t)

end ConLecheX86.F2.Prove.Walk.Lr
