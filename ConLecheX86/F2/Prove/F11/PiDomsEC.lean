import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ACallees
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ACallees

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI)

def piDomsEC [XHost] (nd : Nat) : Contract (IArgs T PdArgs) :=
  ibEC T { regs := PdArgs.regs, res := pdRes, xcells := fun x => HsRO x.xa x.xs, out := pdOut, need := nd }
    (fun x _ => @targetPiDomsWithF2 RState T.I x.xs x.e) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.F2.Prove.F11.G4T.ACallees
