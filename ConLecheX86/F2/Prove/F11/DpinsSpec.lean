import ConLecheX86.Prove.F11.DpinsRecords
import ConLecheX86.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.M4b.RecCheck
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Pins
open_if_ns ConLecheX86.Prove.F11.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

variable (T : TierI)

def pinsC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Pins.PinsA) :=
  ibC T (ConLecheX86.Prove.F11.Pins.pinsSig nd) (fun a _ => @targetRecPinsMkF2 RState T.I a.p a.block)

end ConLecheX86.F2.Prove.F11.Pins
