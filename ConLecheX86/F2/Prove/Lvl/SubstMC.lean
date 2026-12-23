import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Prove.Lvl.SubstM

open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC)
open ConLecheX86.Prove.F5c (LPLists)
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

/-- One name and one level: the low and the high half of the caller's word `w`. -/
def OnePair (L : LPLists) : Prop :=
  ∃ (w : BitVec 64) (p z : Nat), L.xws = [w] ∧ L.ks = .ext 0 ∧ L.vs = .ext 1 ∧ L.ksL = [p] ∧ L.vsL = [z]

variable [XHost]

/-- **The contract of `lvl_subst_m`**: `lvlSubstC` at one pair. -/
def lvlSubstMC (V : Tables2) : Contract (SubstArgs V) :=
  { lvlSubstC V with args := fun x t => (lvlSubstC V).args x t ∧ OnePair x.L }

end ConLecheX86.F2.Prove.Lvl.SubstM
