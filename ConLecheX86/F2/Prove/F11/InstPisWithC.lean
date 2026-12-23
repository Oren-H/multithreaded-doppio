import ConLecheX86.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.M4b.Positivity
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.InstPis
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.InstPis

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

variable (T : TierI)

/-- **The contract of `ib_inst_pis_with`**: M4b's `instPisWith as e` at the tier's context. -/
def ipwC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.InstPis.IPA) :=
  ibC T (ConLecheX86.Prove.F11.InstPis.ipSig nd) (fun x _ => @instPisWithF2 RState T.I x.as x.e)

end ConLecheX86.F2.Prove.F11.InstPis
