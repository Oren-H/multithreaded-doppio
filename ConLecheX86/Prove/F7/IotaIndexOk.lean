import ConLecheX86.Prove.F7.IotaB
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.DefeqArms
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.Bits
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Prove.F7.IotaB.Idx

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## The model side -/

section Model

variable (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat)

end Model

/-! ## The two names of a u32 cell list, regions -/

/-! ## Frame lemmas -/

/-! ## The region -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `wcallK hc with y (frame := f)`: a call to a function in the knot form (`wpS_callK`). -/
syntax "wcallK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| wcallK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.Prove.F7.IotaB.Idx
