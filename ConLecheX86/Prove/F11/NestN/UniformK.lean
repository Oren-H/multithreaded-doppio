import ConLecheX86.Prove.F11.NestN.Uniform
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.NestN

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NsRO)
open ConLecheX86.Prove.F11.NestN.UniCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section KC

variable (T : TierI) [XHost]

end KC

namespace Uni.Keep

variable [XHost] (T : TierI)

/-- `xcallIEu hc with y (frame := f)`: the `ibEC` call rule (`wpS_callIE`), i.e. `xcallI` with the entry fact
`?hxargs` asked. -/
local syntax "xcallIEu " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIEu $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The regions -/

end Uni.Keep

section ResultK

variable [XHost] (T : TierI)

end ResultK

end ConLecheX86.Prove.F11.NestN
