import ConLecheX86.Prove.F11.G4T.FieldsAgreeRun
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.G4T.NSpec
import ConLecheX86.Prove.F11.G4T.ASpec
import ConLecheX86.Prove.F11.G4.P1TmajAt
import ConLecheX86.Prove.F11.G4T.FieldsAgreeNodesE
import ConLecheX86.Prove.F11.TierLendE

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.G4T.FieldsAgree

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.ACallees

variable (T : TierI) [XHost]

/-- `faE_call hc with y (frame := f)`: `xcallI` for an `ibEC` callee (`wpS_callIE`); the goals left are named by
its hypotheses (`hxargs` besides `wpS_callI`'s). -/
syntax "faE_call " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| faE_call $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- `faE_lend hout hc with y Own Lent X (frame := f)`: `xcallIL` for an `ibEC` callee; the goals left are named by its hypotheses. -/
syntax "faE_lend " term:max term:max " with " term:max term:max term:max term:max
  " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| faE_lend $hout $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE_lend _ (F := ?$f:ident) $hout ?htgt $h $y $o $l $x
      ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal
      ?hdf ?hret ?hend)

/-! ## The regions (one Prop per segment between cuts) and the assembly -/

end ConLecheX86.Prove.F11.G4T.FieldsAgree
