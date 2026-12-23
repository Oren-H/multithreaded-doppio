import ConLecheX86.Prove.Walk.LiftGoREntry
import ConLecheX86.Prove.Walk.LiftGoRMiss
import ConLecheX86.Prove.Walk.LiftGoRNotapp
import ConLecheX86.Prove.Walk.LiftGoEnds
import ConLecheX86.Prove.Walk.LiftGoModel
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.Walk.LiftGoRBin
import ConLecheX86.Prove.Walk.LiftGoRLet
import ConLecheX86.Prove.Walk.LiftLooseCuts
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.LiftGo

open ConLecheX86.Prove.Walk

variable [XHost]

/-- A contract met at the reservation 0 is met at every reservation. -/
theorem meets_of_zero {α : Type} {c : Contract α} {l : Int64} (h : c.Meets 0 l) (d : Nat) : c.Meets d l := by
  rcases Nat.lt_or_ge d (2 ^ 64) with h1 | h1
  · exact Contract.Meets.mono_room h (Nat.zero_le _) h1
  · exact Contract.Meets.of_large h1 _

end ConLecheX86.Prove.Walk.LiftGo
