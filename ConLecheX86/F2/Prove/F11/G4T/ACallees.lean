import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ACallees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ACallees
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ACallees

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

variable (T : TierI)

/-! ## `ib_target_pi_doms_with` -/

/-- **The contract of `ib_target_pi_doms_with`** in the F11 form (stack `nd`): `targetPiDomsWith xs e` at the
tier's context, the list `xs` lent read-only (`HsRO`, its access facts inside). -/
def piDomsC [XHost] (nd : Nat) : Contract (IArgs T PdArgs) :=
  ibC T { regs := PdArgs.regs, res := pdRes, xcells := fun x => HsRO x.xa x.xs, out := pdOut, need := nd }
    (fun x _ => @targetPiDomsWithF2 RState T.I x.xs x.e)

/-! ## `ib_tmaj_at` -/

end ConLecheX86.F2.Prove.F11.G4T.ACallees
