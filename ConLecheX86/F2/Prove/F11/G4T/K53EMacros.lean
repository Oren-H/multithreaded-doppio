import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC

open Kraken.X64

/-- `k53e_call hc with y (frame := f)`: `xcallI` for an `ibEC` callee (`wpS_callIE`); the goals left are named by
its hypotheses (`hxargs` besides `wpS_callI`'s). -/
syntax (name := k53eCallF2Tac) "k53e_call " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| k53e_call $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- `k53e_lend hout hc with y Own Lent X (frame := f)`: `xcallIL` for an `ibEC` callee; the goals left are named by its hypotheses (`htgt` among them: close it with `xtgt`). -/
syntax (name := k53eLendF2Tac) "k53e_lend " term:max term:max " with " term:max term:max term:max term:max
  " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| k53e_lend $hout $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.wpS_callIE_lend _ (F := ?$f:ident) $hout ?htgt $h $y $o $l $x
      ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal
      ?hdf ?hret ?hend)
