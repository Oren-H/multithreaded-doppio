import ConLecheX86.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.Prove.F9.LpShape
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PA

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf (EnvLink LiveLs u32s)

variable [XHost] (T : TierI) (L : EnvLink T.V)

/-- `xcallKXa hc with y (frame := f)`: a call to a knot-form callee with an entry condition. -/
local syntax "xcallKXa " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKXa $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

open Lean Elab Tactic X86WP.Loop.Tac in
/-- `xgoto1 hk`: one goto of `xrun` (an exit to a block that is not a cut, or the fall-through at a block's end)
on the main goal, no stepping: the block's first instruction is then stepped by hand (`xstep n`). -/
elab "xgoto1 " hk:term : tactic => withMainContext do
  let hkE ← Term.elabTerm hk none
  let bs ← blocksOf hkE
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let g ← if t.isMData then g.replaceTargetDefEq t.consumeMData else pure g
  let t := t.consumeMData
  let mut cuts := {}
  if let some C := tableOf? t then cuts ← g.withContext (cutLabels C)
  match ← classify bs cuts g with
  | .goto bl viaExit =>
    let hb ← Term.exprToSyntax bl.hb
    let he ← Term.exprToSyntax bl.hend
    let gs' ← if viaExit then
        runTac g (← `(tactic| refine X86WP.Loop.exit_goto_at $hb (X86WP.Loop.label_head $hb rfl) $he ?_))
      else runTac g (← `(tactic| refine X86WP.Loop.nil_goto_at $hb $he ?_))
    replaceMainGoal gs'
  | .toCut _ => throwError "xgoto1: an exit to a cut"
  | .stop => throwError "xgoto1: not a goto"

end ConLecheX86.Prove.F11.Iota.PA
