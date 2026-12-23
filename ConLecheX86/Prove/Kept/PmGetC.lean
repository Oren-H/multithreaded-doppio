import ConLecheX86.Prove.Kept.View
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.Kept.PmGet

/-- The ghost values of a call: the PAIR image, the tower, the two keys. -/
structure Args where
  p : PairImg
  e : Bool
  a : Nat
  b : Nat

variable [XHost]

/-- The contract of `pm_get`. -/
def pmGetC : Contract Args where
  pre x t := PairCells t.regs.r14.toBitVec x.p ∗ TowerCell t.regs.r14.toBitVec x.e
  args x t := PairOK x.p ∧ t.regs.rdi.toBitVec.toNat = x.a ∧ x.a < 2 ^ 32 ∧
    t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.b
  post x t s := ⌜s.regs.rax.toBitVec.toNat = x.p.get x.e x.a x.b⌝ ∗
    (PairCells t.regs.r14.toBitVec x.p ∗ TowerCell t.regs.r14.toBitVec x.e)
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.p.base (8 * x.p.ws.length)

theorem pmGetC_pre (x : Args) (t : MachineData) :
    pmGetC.pre x t = (PairCells t.regs.r14.toBitVec x.p ∗ TowerCell t.regs.r14.toBitVec x.e) := rfl

end ConLecheX86.Prove.Kept.PmGet
