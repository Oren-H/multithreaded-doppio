import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.F2.Models.Fused
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86Text.F2

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs rmC)
open ConLecheX86.Prove.F7 (HD LiveE)

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

/-! ## 2. The contract of `unfold_whnf_c` -/

/-- `unfold_whnf_c(rdi e, rdx d)`: `rdi` the handle (zero-extended), `rdx` the depth (a u64 by value), the handle
a live expression node of the model state's store. (`rsi` is not read: the routine sets it to 1 before the tail
jump.) -/
def uwcRegs (σ : RState) (x : HD) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.d ∧ LiveE σ.store x.i

section Contract

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

def uwcC2 (n nu : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := uwcRegs, res := ConLecheX86.Prove.F7.resOH, need := nu }
    (fun x fe e => M3c.unfoldWhnfCHF2 (K fe n e) fe x.d x.i) n

end Contract

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
