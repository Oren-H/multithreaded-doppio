import X86WP.Loop.Tactic
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.StructEtaFull

open Lean Meta Elab Tactic in
partial def part121RunB (tag : String) (ctx : Simp.Context) (hb : Nat) (fuel : Nat) (gs : List MVarId) :
    MetaM (List MVarId) := do
  match fuel, gs with
  | 0, _ => return gs
  | _, [] => return []
  | fuel + 1, g :: gs =>
    let some g ← X86WP.Tac.introAll ctx g | part121RunB tag ctx hb fuel gs
    let g ← match ← X86WP.Tac.fragHead? g with
      | some (g', _) => pure g'
      | none => pure g
    let h0 ← IO.getNumHeartbeats
    let t0 ← IO.monoMsNow
    let s0 ← saveState
    let made := (← getThe Core.State).nextMacroScope
    let r ← tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 })
        (withCurrHeartbeats (X86WP.Tac.step ctx g)))
      (fun e => do
        if e.isMaxHeartbeat then
          s0.restore
          return .stuck g
        throw e)
    let h1 ← IO.getNumHeartbeats
    let t1 ← IO.monoMsNow
    let used := (h1 - h0) / 1000
    let over := used ≥ hb
    let r ← match r with
      | .stuck _ =>
        if over then
          s0.restore
          modifyThe Core.State fun s => { s with nextMacroScope := made }
          pure (.stuck g)
        else pure r
      | .stepped _ => pure r
    if t1 - t0 ≥ 1000 || over then
      let what := match r with
        | .stepped _ => "stepped"
        | .stuck _ => "stuck"
      logInfo m!"STEP {tag} hb {used} ms {t1 - t0} {what}{if over then " over-budget" else ""}"
    match r with
    | .stepped new =>
      let new ← new.filterMapM fun g' => do
        let some g' ← X86WP.Tac.introAll ctx g' | return none
        some <$> X86WP.Tac.normGoal ctx g'
      part121RunB tag ctx hb fuel (new ++ gs)
    | .stuck g' => return g' :: (← part121RunB tag ctx hb (fuel + 1) gs)

open Lean Meta Elab Tactic X86WP.Loop.Tac in
/-- `X86WP.Loop.Tac.runAll` (the loop of `xrun`), word for word, with `part121RunB` in place of
`X86WP.Tac.run` for the stepping of each goal. -/
partial def part121RunAllB (tag : String) (hb : Nat) (hk : Expr) (gs : List MVarId) (extra : Array Expr := #[]) :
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
  let rec goF2 (fuel : Nat) (gs : List MVarId) (acc0 : Array MVarId) : TacticM (Array MVarId) := do
    match gs with
    | [] => return acc0
    | g :: rest =>
      if ← g.isAssigned then return ← goF2 fuel rest acc0
      let g ← do
        let t ← instantiateMVars (← g.getType)
        if t.isMData then g.replaceTargetDefEq t.consumeMData else pure g
      let stepped ← try part121RunB tag ctx hb 10000 [g]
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
        if ← prune g' then continue
        match ← classify bs cuts g' with
        | .stop => acc := acc.push g'
        | .toCut bl =>
          let hb' ← Term.exprToSyntax bl.hb
          let gs' ← runTac g' (← `(tactic|
            refine X86WP.Loop.nil_exit (X86WP.Loop.label_head $hb' rfl) ?_))
          acc := acc ++ gs'.toArray
        | .goto bl viaExit =>
          if fuel == 0 then
            logWarning m!"xrun: more than {xrunBudget} gotos from one goal (a loop without a cut at its head?); stopped"
            acc := acc.push g'
          else
            let hb' ← Term.exprToSyntax bl.hb
            let he ← Term.exprToSyntax bl.hend
            let gs' ← if viaExit then
                runTac g' (← `(tactic|
                  refine X86WP.Loop.exit_goto_at $hb' (X86WP.Loop.label_head $hb' rfl) $he ?_))
              else runTac g' (← `(tactic| refine X86WP.Loop.nil_goto_at $hb' $he ?_))
            todo := todo ++ gs'.toArray
      let acc' ← goF2 (fuel - 1) todo.toList acc
      goF2 fuel rest acc'
  let out ← goF2 xrunBudget gs #[]
  return out.toList

open Lean Meta Elab Tactic in
elab "w121_xrun " hk:term " budget " n:num : tactic => withMainContext do
  let hk ← Term.elabTerm hk none
  let gs ← getGoals
  let out ← part121RunAllB "xrun" n.getNat hk gs
  setGoals out

end ConLecheX86.F2.Prove.F7.StructEtaFull
