import ConLecheX86.F2.Prove.Walk.WnGAsm
import ConLecheX86.Hand.Kept.DoorCells
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (DoorW doorWords doorCellsE)

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.F2.Prove.Walk

def doorAtN (t : MachineData) (bp : BitVec 64) : DoorW :=
  ⟨t.regs.rsp.toBitVec, BitVec.setWidth 32 t.regs.rbp.toBitVec, t.regs.rbx.toBitVec, t.regs.r12.toBitVec, BitVec.setWidth 32 t.regs.rdi.toBitVec, bp⟩

variable [XHost]

def WkBackN (V : Tables2) (en : BitVec 32) (dm dd : Nat) : Prop :=
  ∀ (y : NArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (bp : BitVec 64) (s : MachineState), (goDC V en dm dd).args y t.noMem → (goDC V en dm dd).acc y t.noMem → StackOK dd t → dd < 2 ^ 64 →
    t.regs.rsp.toBitVec.toNat % 16 = 8 → GoN.BackN dd y (doorWords t.regs.r14.toBitVec (doorAtN t bp) ∗ (((t.regs.r14.toBitVec + 4020#64) ↦₃₂ en) ∗ R)) ra t s →
    Runs (Kraken.Labels.label! "wk_back") s.data ((goDC V en dm dd).Outcome dd y (doorCellsE t.regs.r14.toBitVec en ∗ R) ra t)

end ConLecheX86.F2.Prove.Walk.Wn
