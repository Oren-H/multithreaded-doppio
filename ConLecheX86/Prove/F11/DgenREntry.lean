import ConLecheX86Text.F11Class1
import ConLecheX86.M4b.GenRec
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Records

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Dgen

open ConLecheX86.Prove.F11

/-! ## The model of the entry -/

variable (T : TierI)

/-! ## The laws the entry region needs (to be supplied from `genRecC` and DgenModel by the assembly) -/

section Machine

variable [XHost]

syntax "xdropD " term : tactic
macro_rules
  | `(tactic| xdropD $h) => `(tactic| first
      | exact ConLecheX86.Prove.F7.any_frame $h
      | (apply ConLecheX86.Prove.F7.any_absorb; xdropD $h))

syntax "xcallIED " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIED $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)

end Machine

end ConLecheX86.Prove.F11.Dgen
