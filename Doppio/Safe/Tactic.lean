-- Holds text of Kraken (https://github.com/AeneasVerif/kraken; MIT License, Copyright (c) 2026 AeneasVerif: LICENSES/Kraken-LICENSE), changed.
module

public import Kraken.Tactics
public import Doppio.Safe.Step

open Kraken.X64

public meta section

open Lean Meta Elab Tactic Kraken
open Sym Sym.DSimp

namespace ConLecheX86.Start.Safe

@[grind_tactic symKStep]
partial def evalSymKStepS : Grind.GrindTactic :=
  fun stx : Syntax => do
  let cfg := stx[1]
  let config ← elabKStepConfig cfg
  let maxSteps? : Option Nat := if stx[2].isNone then none else some stx[2][0].toNat
  let goal : Grind.Goal ← Grind.getMainGoal
  let goalType ← goal.withContext do instantiateMVars (← goal.mvarId.getType)
  unless (goalType.find? fun e => e.isConstOf ``stepS || e.isConstOf ``AllS).isSome do throwUnsupportedSyntax

  let gimmickRule ← mkBackwardRuleFromDecl ``gimmick
  let insertGimmick (goal: Grind.Goal): Grind.GrindTacticM Grind.Goal := do
    let .goals [mvarId] ← Grind.liftGrindM (gimmickRule.apply goal.mvarId) | failure
    pure { goal with mvarId }

  let gimmickRule ← mkBackwardRuleFromDecl ``gimmickInv
  let removeGimmick (goal: Grind.Goal): Grind.GrindTacticM Grind.Goal := do
    let mvarId ← Grind.liftGrindM (do
      let .goals [mvarId] ← gimmickRule.apply goal.mvarId | failure
      pure mvarId
    )
    pure { goal with mvarId }

  let goal ← insertGimmick goal

  let env ← getEnv

  let declsForDSimp := ``AllS :: (kstepExtension.getState env).toList
  let maxInstrCount ← maxSteps?.mapM (IO.mkRef ·)
  let kdsimpDecls := kdeltaBetaOnly declsForDSimp

  let simpTheorems ← ksimpExt.getTheorems
  let simpMethods: Sym.Simp.Methods := { post := Sym.Simp.evalGround >> simpTheorems.rewrite }

  let specLemmas : List Name := [``load_sepS, ``store_sepS]
  let specTree: DiscrTree Name ← specLemmas.foldlM (fun specTree name => do
    let (pat, _) ← mkEqPatternFromDecl name
    pure (insertPattern specTree pat name)
  ) {}

  let introsIf (goal: Grind.Goal): Grind.GrindTacticM Grind.Goal := do
    let goal ← removeGimmick goal
    let goal ← match ← Grind.liftGrindM (goal.intros #[]) with
      | Grind.IntrosResult.failed => pure goal
      | .goal _ goal => pure goal
    pure (← insertGimmick goal)

  let rec getListElem? (xs : Expr) (i : Nat) : MetaM (Option Expr) := do
    let xs ← whnf xs
    match_expr xs with
    | List.cons _ hd tl =>
      match i with
      | 0 => return some hd
      | i + 1 => getListElem? tl i
    | _ => return none

  let rec findLabelIdx? (xs : Expr) (lbl : Expr) (i : Nat) : MetaM (Option Nat) := do
    let xs ← whnf xs
    match_expr xs with
    | List.cons _ hd tl =>
      let hd ← whnf hd
      match_expr hd with
      | Kraken.Directive.label _ _ l =>
        if ← isDefEq l lbl then
          return some i
        else
          findLabelIdx? tl lbl (i + 1)
      | _ => findLabelIdx? tl lbl (i + 1)
    | _ => return none

  let rec getEffectsState (e : Expr) : Option Expr :=
    match e with
    | .letE _ _ _ body _ => getEffectsState body
    | .mdata _ e => getEffectsState e
    | _ =>
      if e.isAppOfArity ``AllS 4 then some e else none

  let resolveLabel? (goal : Grind.Goal) : Grind.GrindTacticM (Option Grind.Goal) := do
    let goalT ← goal.withContext do instantiateMVars (← goal.mvarId.getType)
    let_expr gimmickId goalT' := goalT | return none
    let some labelApp := goalT'.find? (fun e =>
      e.isAppOfArity ``Kraken.Labels.label! 2 &&
      (e.getArg! 0).isAppOfArity ``Kraken.Executable.labels 3 &&
      ((e.getArg! 0).getArg! 2).isAppOfArity ``Kraken.Layout.apply 4 &&
      !(e.getArg! 1).hasLooseBVars)
    | return none
    let labelsInst := labelApp.getArg! 0
    let lblExpr := labelApp.getArg! 1
    let exe := labelsInst.getArg! 2
    let_expr Kraken.Layout.apply instrType constType p l := exe | return none
    let some k ← goal.withContext (findLabelIdx? p lblExpr 0) | return none
    let goal ← goal.withContext do
      let isLabelPred ← mkAppOptM ``Kraken.Directive.isLabel #[some instrType, some constType, some lblExpr]
      let findIdxExpr ← mkAppM ``List.findIdx? #[isLabelPred, p]
      let someK ← mkAppM ``Option.some #[mkNatLit k]
      let hkType ← mkEq findIdxExpr someK
      let hkProof ← mkExpectedTypeHint (← mkEqRefl someK) hkType
      let heq ← mkAppOptM ``Kraken.label?_eq_some_addrOf
        #[some instrType, some constType, some p, some l, some lblExpr, some (mkNatLit k), some hkProof]
      let heq ← mkAppM ``Kraken.Labels.label!_of_label? #[heq]
      let r ← goal.mvarId.rewrite (← goal.mvarId.getType) heq false
      let eNew ← Grind.liftSymM <| Sym.preprocessExpr r.eNew
      let mvarId ← goal.mvarId.replaceTargetEq eNew r.eqProof
      return { goal with mvarId }
    return some goal

  let stepAt? (goal : Grind.Goal) : Grind.GrindTacticM (Option Grind.Goal) := do
    if (← maxInstrCount.mapM (·.get)) == some 0 then
      return none
    let goalT ← goal.withContext do instantiateMVars (← goal.mvarId.getType)
    let_expr gimmickId goalT' := goalT | return none
    let_expr Eventually _ trans post state := goalT' | return none
    unless trans.isAppOfArity ``stepS 3 do return none
    let rd := trans.getArg! 0
    let wr := trans.getArg! 1
    let exe := trans.getArg! 2
    let_expr Kraken.Layout.apply _ _ p _ := exe | return none
    let_expr Kraken.MachineState.mk _ s pc := state | return none
    let_expr Kraken.Executable.addrOf _ _ pcExe kExpr := pc | return none
    let some k := kExpr.nat? <|> kExpr.rawNatLit? | return none
    let some d ← goal.withContext do
      unless ← isDefEq pcExe exe do return none
      getListElem? p k
    | return none
    unless d.isAppOfArity ``Kraken.Directive.label 3 do
      maxInstrCount.forM (·.modify (· - 1))
    let goal ← removeGimmick goal
    let goal ← goal.withContext do
      let someD ← mkAppM ``Option.some #[d]
      let getElemExpr ← mkAppM ``GetElem?.getElem? #[p, mkNatLit k]
      let hdType ← mkEq getElemExpr someD
      let hdProof ← mkExpectedTypeHint (← mkEqRefl someD) hdType
      let stepFn ← mkAppOptM ``step_atS
        #[some rd, some wr, some p, none, some (mkNatLit k), some d, some hdProof, some post, some s]
      let .forallE _ hType _ _ ← inferType stepFn | throwError "kstep: unexpected step_atS type"
      let hType' ← Grind.liftSymM <| Sym.preprocessExpr hType
      let mvarNew ← mkFreshExprMVar hType'
      goal.mvarId.assign (mkApp stepFn mvarNew)
      return { goal with mvarId := mvarNew.mvarId! }
    some <$> insertGimmick goal

  let normalize (goal : Grind.Goal) : Grind.GrindTacticM (Bool × Grind.Goal) := do
    let goal ← goal.withContext do
      let mvarId ← goal.mvarId.replaceTargetDefEq (← Grind.liftGrindM <|
        Sym.dsimp (← goal.mvarId.getType)
          { pre := klog >> kdsimpDecls >> kdsimpMatch >> kdsimpProj >> kbeta }
          { maxSteps := 1000000 })
      let mvarId ← mvarId.replaceTargetDefEq (← Grind.liftGrindM <|
        Sym.dsimp (← mvarId.getType)
          { pre := klog >> evalGround >> kdsimpDecls >> kdsimpMatch >> kdsimpProj >> kbeta
            post := kzetaNatLit }
          { maxSteps := 1000000 })
      introsIf ({ goal with mvarId })

    if config.debug then
      goal.withContext do
        logInfo m!"MAIN LOOP, after step 1: {goal.mvarId}"

    let (keepGoingSimp, goal) ← goal.withContext do
      Grind.liftGrindM do
        let simpResult ← Sym.simpGoal goal.mvarId simpMethods
        match simpResult with
        | .noProgress => pure (false, goal)
        | .goal mvarId => pure (true, { goal with mvarId })
        | .closed => throwError "unexpected"
    pure (keepGoingSimp, goal)

  let rec go (goal: Grind.Goal): Grind.GrindTacticM (Grind.Goal × List Grind.Goal) := do
    let (keepGoingSimp, goal) ← normalize goal
    if config.debug then
      goal.withContext do
        let t ← goal.mvarId.getType
        logInfo m!"MAIN LOOP, after step 2: {t}"

    if let some goal' ← resolveLabel? goal then
      return ← go goal'

    if let some goal' ← stepAt? goal then
      return ← go goal'

    goal.withContext do
      let goalT ← goal.mvarId.getType
      let_expr gimmickId goalT' := goalT | throwError "missing gimmick"
      let goalT' ← instantiateMVars goalT'
      let some goalState := getEffectsState goalT' | return (goal, [])

      let (keepGoingSpec, goal) ←
        match Sym.getMatch (← getMCtx) specTree goalState with
        | #[ thmName ] =>
          if config.debug then logInfo m!"Found a spec lemma: {thmName}"
          let (goal, subGoals) ← rwTarget goal false (mkConst thmName)

          let subGoals ← subGoals.mapM fun (subGoal: Grind.Goal) => do
            let simpResult ← Grind.liftGrindM (Sym.simpGoal subGoal.mvarId simpMethods)
            match simpResult with
            | .noProgress => pure subGoal
            | .goal mvarId => pure { subGoal with mvarId }
            | .closed => pure subGoal

          let solveIfNotAlready: Grind.Goal → Grind.GrindTacticM Bool := fun subGoal => do
            if ← subGoal.mvarId.isAssigned then
              return false

            if ← withReducible subGoal.mvarId.assumptionCore then
              return true

            try
              subGoal.mvarId.refl
              return true
            catch _ => pure ()

            return false

          let starGoal ← subGoals.findM? (fun g => do
            let t ← g.mvarId.getType
            if t.getAppFn.isConstOf `Std.ExtHashMap.sep then
              return true
            else
              return false
          )

          if let some g := starGoal then
            let solved ← solveIfNotAlready g
            if not solved then
              let (_, goal) ← normalize goal
              return (goal, subGoals)

          while ← (
            subGoals.foldlM (fun progress subGoal => do
              let r ← solveIfNotAlready subGoal
              pure (r || progress)
            ) false
          ) do pure ()

          let unsolvedGoals ← subGoals.filterMapM fun (g: Grind.Goal) => do
            if ← g.mvarId.isAssigned then
              return none
            else
              return some g
          if unsolvedGoals.length > 0 then
            let (_, goal) ← normalize goal
            return (goal, unsolvedGoals)

          pure (true, goal)
        | #[] =>
          pure (false, goal)
        | _ =>
          throwError "kstep: more than one rule matches"

      if keepGoingSimp || keepGoingSpec then
        go goal
      else
        pure (goal, [])

  let (goal, subGoals) ← go goal

  let goal ← removeGimmick goal

  if let .some r := maxInstrCount then
    let remaining ← r.get
    if remaining > 0 then
      throwError m!"kstep could not step through the remaining {remaining} steps"

  Grind.setGoals (subGoals ++ [ goal ])

end ConLecheX86.Start.Safe
