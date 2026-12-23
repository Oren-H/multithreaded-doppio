import Lean
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

namespace ConLecheX86.F2.Gen.PruneB

open Lean Elab Tactic Meta X86WP.Loop.Tac

def pruneBudget : Nat := 20000

def withBudget {α} (n : Nat) (m : TacticM α) : TacticM α :=
  withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) (withCurrHeartbeats m)

/-- `prune` with its own budget: `pruneOld`, then `pruneStruct` where that throws a runtime exception; a
`pruneStruct` that throws one too keeps the goal (nothing changed). -/
def pruneB (n : Nat) (g : MVarId) : TacticM Bool := do
  match ← withBudget n (pruneOld g) with
  | some r => return r
  | none =>
    let saved ← saveState
    tryCatchRuntimeEx (do
        let r ← withBudget n (pruneStruct g)
        logInfo m!"xrunHB: pruneOld over its budget ({n}); pruneStruct closed the goal: {r}"
        return r)
      (fun _ => do
        saved.restore
        logInfo m!"xrunHB: pruneOld and pruneStruct over their budget ({n}); the goal is kept"
        return false)

partial def runAllB (n : Nat) (hk : Expr) (gs : List MVarId) (extra : Array Expr := #[]) :
    TacticM (List MVarId) := do
  let bs ← blocksOf hk
  let mut cuts := {}
  for g in gs do
    let t ← instantiateMVars (← g.getType)
    if let some C := tableOf? t then
      cuts ← g.withContext (cutLabels C)
      break
  for l in extra do cuts := cuts.insert l
  let ctx ← X86WP.Tac.mkNormCtx
  let rec go (fuel : Nat) (gs : List MVarId) (acc0 : Array MVarId) : TacticM (Array MVarId) := do
    match gs with
    | [] => return acc0
    | g :: rest =>
      if ← g.isAssigned then return ← go fuel rest acc0
      let g ← do
        let t ← instantiateMVars (← g.getType)
        if t.isMData then g.replaceTargetDefEq t.consumeMData else pure g
      let stepped ← try X86WP.Tac.run ctx 10000 [g]
        catch e =>
          logWarning m!"xrun: xstep failed on a goal, left as it was: {e.toMessageData}"
          pure [g]
      let stepped ← do
        if !(← g.isAssigned) then
          pure (if stepped.contains g then stepped else stepped ++ [g])
        else
          let open_ ← getMVarsNoDelayed (← instantiateMVars (.mvar g))
          let mut extra := #[]
          for mv in open_ do
            if stepped.contains mv || (← mv.isAssigned) then continue
            if ← isProp (← mv.getType) then extra := extra.push mv
          pure (stepped ++ extra.toList)
      let mut todo := #[]
      let mut acc := acc0
      for g' in stepped do
        if ← pruneB n g' then continue
        match ← classify bs cuts g' with
        | .stop => acc := acc.push g'
        | .toCut bl =>
          let hb ← Term.exprToSyntax bl.hb
          let gs' ← runTac g' (← `(tactic|
            refine X86WP.Loop.nil_exit (X86WP.Loop.label_head $hb rfl) ?_))
          acc := acc ++ gs'.toArray
        | .goto bl viaExit =>
          if fuel == 0 then
            logWarning m!"xrun: more than {xrunBudget} gotos from one goal (a loop without a cut at its head?); stopped"
            acc := acc.push g'
          else
            let hb ← Term.exprToSyntax bl.hb
            let he ← Term.exprToSyntax bl.hend
            let gs' ← if viaExit then
                runTac g' (← `(tactic|
                  refine X86WP.Loop.exit_goto_at $hb (X86WP.Loop.label_head $hb rfl) $he ?_))
              else runTac g' (← `(tactic| refine X86WP.Loop.nil_goto_at $hb $he ?_))
            todo := todo ++ gs'.toArray
      let acc' ← go (fuel - 1) todo.toList acc
      go fuel rest acc'
  let out ← go xrunBudget gs #[]
  return out.toList

/-- `xrunB hk`: `xrun hk` with the budgeted prune. -/
elab "xrunB " hk:term:max : tactic => withMainContext do
  let hk ← Term.elabTerm hk none
  let gs ← getGoals
  let out ← runAllB pruneBudget hk gs
  setGoals out

/-- `xrunHB hk`: `xrunH hk` (bit-vector equations hidden) with the budgeted prune. -/
macro "xrunHB " hk:term:max : tactic =>
  `(tactic| (bv_hideK; xrunB $hk; all_goals bv_showK))

end ConLecheX86.F2.Gen.PruneB
