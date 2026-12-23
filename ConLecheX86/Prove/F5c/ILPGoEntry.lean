import ConLecheX86.Prove.F5c.ILPGoFacts
import X86WP.Heap.Words
import ConLecheX86.M1.LinkBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Prove.F5c.ILPGo.Entry

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo

/-! ## `rfl` restatements of other modules' definitions (no equation lemma of theirs is generated here) -/

/-! ## The slot of kind 14 at the text's address, as three cells -/

/-! ## Opening the seven words below the return cell -/

open Lean Elab Tactic Meta in
/-- `xcut j` without its `dsimp only` (goals: the cut's pre, memory and measure, with `m`, `hm`). -/
elab "xcutK " j:term : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some C := X86WP.Loop.Tac.tableOf? t | throwError "xcutK: the goal names no cut table"
  let Cs ← Term.exprToSyntax C
  let m := mkIdent `m; let hm := mkIdent `hm
  evalTactic (← `(tactic|
    refine X86WP.Loop.exit_cut (C := $Cs) $j rfl (fun $m $hm => ⟨?pre, ?mem, ?meas⟩)))
  let gs ← getGoals
  let mut out := #[]
  for g' in gs do
    out := out.push (← g'.withContext (X86WP.Loop.Tac.reduceGoal C g'))
  setGoals out.toList

/-! ## The stack below the entry's stack pointer -/

/-! ## The memory after the pushes, in the arm regions' form -/

end ConLecheX86.Prove.F5c.ILPGo.Entry

namespace ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo.Entry

variable [XHost]

end ConLecheX86.Prove.F5c.ILPGo
