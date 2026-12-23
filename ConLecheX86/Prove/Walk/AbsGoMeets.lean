import ConLecheX86.Prove.Walk.AbsGoREntry
import ConLecheX86.Prove.Walk.AbsGoRMiss
import ConLecheX86.Prove.Walk.AbsGoRNotapp
import ConLecheX86.Prove.Walk.AbsGoRApp
import ConLecheX86.Prove.Walk.AbsGoRBin
import ConLecheX86.Prove.Walk.AbsGoRLet
import ConLecheX86.Prove.Walk.AbsGoEnds
import ConLecheX86.Prove.Walk.AbsRange
import ConLecheX86.Prove.Walk.Abs1
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.AbsGo

open ConLecheX86.Prove.Walk

variable [XHost]

/-- A contract met at the reservation 0 is met at every reservation. -/
theorem absMeets_of_zero {α : Type} {c : Contract α} {l : Int64} (h : c.Meets 0 l) (d : Nat) : c.Meets d l := by
  rcases Nat.lt_or_ge d (2 ^ 64) with h1 | h1
  · exact Contract.Meets.mono_room h (Nat.zero_le _) h1
  · exact Contract.Meets.of_large h1 _

end ConLecheX86.Prove.Walk.AbsGo
