import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Equiv

open ConLecheX86.Prove.Lvl.Equiv (HH sigEqv sigEqL)
open ConLecheX86.F2.Prove.F7 (KView KArgs rmC)

variable [XHost] (V : KView)

def equivK (n : Nat) : Contract (KArgs V HH) := rmC V sigEqv (fun a _ _ => isEquivLHF2 a.u a.v) n

def equivListK (n : Nat) : Contract (KArgs V HH) := rmC V sigEqL (fun a _ _ => M3c.isEquivLsHF2 a.u a.v) n

end ConLecheX86.F2.Prove.Lvl.Equiv
