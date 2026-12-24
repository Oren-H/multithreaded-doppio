import ConLecheX86.F2.Prove.F7.KWalk

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (RangeA KSig resH fuelTop)

namespace ConLecheX86.F2.Prove.F7

noncomputable section

variable [XHost]

/-- The registers of `inst_rev_range_m`, and what the closed door asks. -/
def RangeA.regsC (σ : RState) (x : RangeA) (t : MachineData) : Prop :=
  RangeA.regs σ x t ∧ (∀ v ∈ x.cs, σ.store.lbr v.toNat = 0) ∧ (x.d = 0 ∨ σ.store.lbr x.e ≠ satLbr)

/-- **`inst_rev_range_c` in the knot form**: `instRevRangeK` under the closed door's premise. -/
def instRevRangeCK (V : KView) (nd : Nat) : Contract (KArgs V RangeA) :=
  rmC V { regs := RangeA.regsC, res := resH, xcells := RangeA.xcells, xacc := RangeA.xacc, need := nd }
    (fun x _ _ => Red.instRevRangeF2 x.e x.args 0 x.cs.length x.d) fuelTop

end

end ConLecheX86.F2.Prove.F7
