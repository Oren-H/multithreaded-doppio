import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.U5

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.ConstInst

/-- The arguments: the const node `k` and the term `tm`. -/
structure CI where
  k : Handle
  tm : Handle

/-- `rdi = k`, a const node of the model's store; `rsi = tm`, a live expression. -/
def CI.regs (σ : RState) (x : CI) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.k ∧ (∃ n us, σ.store.viewE? x.k = some (.const n us)) ∧
    t.regs.rsi.toBitVec.toNat = x.tm ∧ ConLecheX86.Prove.F7.LiveE σ.store x.tm

variable (V : ConLecheX86.F2.Prove.F7.KView) [XHost]

/-- **The contract of `const_inst_at`**: `rax` = the term `tm` at the levels of the const node `k`. -/
def constInstAtK : Contract (ConLecheX86.F2.Prove.F7.KArgs V CI) :=
  ConLecheX86.F2.Prove.F7.rmC V { regs := CI.regs, res := ConLecheX86.Prove.F7.resH, need := 80 }
    (fun x fe _ => ConLecheX86.Hand.Model.ProjLazy.constInstHF2 fe x.k x.tm) ConLecheX86.Prove.F7.fuelTop

end ConLecheX86.Hand.Prove.F7.ConstInst
