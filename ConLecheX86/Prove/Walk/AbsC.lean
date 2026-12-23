import ConLecheX86.Prove.Walk.LiftGoC
import ConLecheX86.M3a.Abstract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk

/-- The kind of the abstraction walk's memo in T14 (WM_OFF_ABS). -/
abbrev absWalkKind : Nat := 2

variable [XHost]

end ConLecheX86.Prove.Walk
