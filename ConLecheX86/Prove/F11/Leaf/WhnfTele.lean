import ConLecheX86.Prove.F11.LeafForm
import AsmRead
import ConLecheX86.Prove.F11.KCallO
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F11.WalkArena
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Leaf.WhnfTele

/-! ## Small lemmas -/

/-- `tcallK hc with y (frame := f)`: a call to a function in the knot form. -/
syntax "tcallK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| tcallK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The cut table -/

variable (T : TierI) [XHost]

/-! ## The entry -/

/-! ## The loop -/

end ConLecheX86.Prove.F11.Leaf.WhnfTele

namespace ConLecheX86.Prove.F11.Leaf.WhnfTele

/-! ## The theorem -/

end ConLecheX86.Prove.F11.Leaf.WhnfTele
