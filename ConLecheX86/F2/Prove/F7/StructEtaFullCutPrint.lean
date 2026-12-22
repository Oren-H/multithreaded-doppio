import Lean

open Lean Elab Tactic Meta

namespace ConLecheX86.F2.Prove.F7.CutPrint

/-- The text of `e` (a type when `isType`), the explicit flag, and whether the text elaborates back to `e`. -/
def ppRound (e : Expr) (mode : Nat) (isType : Bool) (indent : Nat) : TermElabM (String × Nat) := do
  let fmt ← withOptions (fun o =>
      let o := o.setBool `pp.proofs true
      let o := o.set `pp.maxSteps (100000000 : Nat)
      let o := o.setBool `pp.deepTerms true
      let o := o.setBool `pp.mvars true
      let o := if mode ≥ 1 then o.setBool `pp.structureInstances false else o
      if mode ≥ 2 then (o.setBool `pp.explicit true).setBool `pp.natLit true else o) (ppExpr e)
  let str := (Format.nest indent fmt).pretty 120 0 indent
  let s ← saveState
  let ok ← try
      match Parser.runParserCategory (← getEnv) `term str with
      | .error _ => pure 0
      | .ok stx =>
        let e' ← if isType then Term.elabType stx else Term.elabTerm stx (← inferType e)
        Term.synthesizeSyntheticMVarsNoPostponing
        let e' ← instantiateMVars e'
        if e' == e then pure 2 else if (← withReducible (isDefEq e' e)) then pure 1 else pure 0
    catch _ => pure 0
  s.restore
  return (str, ok)

/-- The first of the three texts that elaborates back to the same term; else the first that elaborates back to a
reducibly defeq term, marked; the marker when none does. -/
def ppBest (e : Expr) (isType : Bool) (indent : Nat) : TermElabM String := do
  let (s1, ok1) ← ppRound e 0 isType indent
  if ok1 == 2 then return s1
  let (s2, ok2) ← ppRound e 1 isType indent
  if ok2 == 2 then return s2
  let (s3, ok3) ← ppRound e 2 isType indent
  if ok3 == 2 then return s3
  if ok1 == 1 then return s1 ++ " /- F2PRINT-DEFEQ -/"
  if ok2 == 1 then return s2 ++ " /- F2PRINT-DEFEQ -/"
  if ok3 == 1 then return s3 ++ " /- F2PRINT-DEFEQ -/"
  return s3 ++ " /- F2PRINT-NO-ROUNDTRIP -/"

elab "f2_print_cut " nm:ident pfx:ident skips:(ppSpace colGt ident)* : tactic => withMainContext do
  let g ← getMainGoal
  let lctx ← getLCtx
  let skipNames := skips.map (·.getId)
  let decls := lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
  let mut lctx' := lctx
  let mut k := 0
  let mut introNames : Array String := #[]
  let mut shadow : Array String := #[]
  for i in [0:decls.size] do
    let d := decls[i]!
    if skipNames.contains d.userName then continue
    let later := (decls.extract (i + 1) decls.size).any (fun d' => d'.userName == d.userName)
    if d.userName.hasMacroScopes || d.userName.isAnonymous then
      lctx' := lctx'.setUserName d.fvarId (Name.mkSimple s!"{pfx.getId}_i{k}")
      k := k + 1
      introNames := introNames.push "_"
    else if later then
      let nn := Name.mkSimple s!"{d.userName}_{pfx.getId}_s{k}"
      lctx' := lctx'.setUserName d.fvarId nn
      k := k + 1
      shadow := shadow.push s!"{d.userName} -> {nn}"
      introNames := introNames.push (toString nn)
    else
      introNames := introNames.push (toString d.userName)
  let txt ← withLCtx lctx' (← getLocalInstances) do
    let mut out := s!"def {nm.getId} : Prop :=\n"
    for d in decls do
      if skipNames.contains d.userName then continue
      let some d' := lctx'.find? d.fvarId | continue
      if d'.isLet then
        out := out ++ s!"  -- F2PRINT-LET {d'.userName}\n"
      let (o, c) := match d'.binderInfo with
        | .implicit => ("\x7b", "\x7d")
        | .instImplicit => ("[", "]")
        | .strictImplicit => ("⦃", "⦄")
        | _ => ("(", ")")
      let ty ← instantiateMVars d'.type
      let tys ← ppBest ty true 6
      out := out ++ s!"  ∀ {o}{d'.userName} :\n      {tys}{c},\n"
    let tgt ← instantiateMVars (← g.getType)
    let ts ← ppBest tgt true 2
    out := out ++ s!"  {ts}\n"
    return out
  logInfo m!"F2PRINT-BEGIN {nm.getId}\n{txt}F2PRINT-END {nm.getId}"
  logInfo m!"F2PRINT-INTRO {nm.getId}: intro {" ".intercalate introNames.toList}\nF2PRINT-SHADOW {shadow.toList}"

elab "f2_clear_pos " n:num " [" ps:num,* "]" " skipping" ids:(ppSpace colGt ident)* : tactic =>
    liftMetaTactic fun g => g.withContext do
  let skipNames := ids.map (·.getId)
  let mut ds : Array FVarId := #[]
  let mut nms : Array String := #[]
  for d in (← getLCtx) do
    if !d.isAuxDecl && !skipNames.contains d.userName then
      ds := ds.push d.fvarId
      nms := nms.push s!"{ds.size - 1}:{d.userName}"
  unless ds.size == n.getNat do
    throwError m!"f2_clear_pos: {ds.size} hypotheses in the context, expected {n.getNat}; the context: {" ".intercalate nms.toList}"
  let mut fv : Array FVarId := #[]
  for p in ps.getElems do
    unless p.getNat < ds.size do
      throwError "f2_clear_pos: position {p.getNat} is out of range"
    fv := fv.push ds[p.getNat]!
  let g' ← g.tryClearMany fv
  let left ← g'.withContext do
    let mut c := 0
    for d in (← getLCtx) do
      if !d.isAuxDecl && !skipNames.contains d.userName then c := c + 1
    return c
  unless left + fv.size == ds.size do
    throwError "f2_clear_pos: cleared {ds.size - left} of the {fv.size} listed"
  return [g']

elab "f2_revert_all_but" ids:(ppSpace colGt ident)* : tactic => liftMetaTactic fun g => g.withContext do
  let skipNames := ids.map (·.getId)
  let mut fv : Array FVarId := #[]
  for d in (← getLCtx) do
    if !d.isAuxDecl && !skipNames.contains d.userName then fv := fv.push d.fvarId
  let (_, g) ← g.revert (clearAuxDeclsInsteadOfRevert := true) fv
  return [g]

end ConLecheX86.F2.Prove.F7.CutPrint
