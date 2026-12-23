import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadCallees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

namespace ConLecheX86.F2.Prove.F11.Dread
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI)

/-! ## `ib_open_pis` -/

/-- **The contract of `ib_open_pis`** in the F11 form (stack `nd`). -/
def openPisC [XHost] (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Dread.OpenArgs) :=
  ibC T { regs := OpenArgs.regs, res := openRes, out := openOut, need := nd }
    (fun x _ => @openPisAtFvarsFF2 RState T.I x.n x.e x.i)

/-! ## `inst1` (inst_rev.s) -/

/-- **The contract of `inst1`** in the knot form at `fuelTop` (stack `nd`): `instantiate1Fast` at the tier's
context. -/
def inst1C [XHost] (nd : Nat) : Contract (KArgs T.V HHN) :=
  rmC T.V { regs := HHN.regs, res := resH, need := nd }
    (fun x _ _ => @instantiate1FastF2 RState T.I coreWalkFuel x.e x.v x.d) fuelTop

end ConLecheX86.F2.Prove.F11.Dread
