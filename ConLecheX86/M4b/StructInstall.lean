-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

def checkStructDomsAt (mode : CheckMode) (fe : EnvV) (off : Nat)
    (fvs doms : List Handle) : Nat → AM σ Unit
  | 0 => pure ()
  | j + 1 => do
    let a ← unwrapOr fvs[j]? (.internal "direct structure: domain index")
    let b ← unwrapOr doms[j]? (.internal "direct structure: domain index")
    unless ← isDefEqCore mode fe checkFuel (off + j) (← fvarTypeD a) b do
      fail (.notImplemented "direct structure: binder domain mismatch")
    checkStructDomsAt mode fe off fvs doms j

def checkStructProjTable (t : ProjTableH) (fe : EnvV) : AM σ Unit := do
  let scopedOk ← t.bodies.toList.allM fun b => do
    pure (!(← hasFvarFast coreWalkFuel b) &&
      (← allLevelParamsDefined t.levelParams b) &&
      (← constsResolveFFast fe b) &&
      (← looseBVarsBoundedFast coreWalkFuel (t.numParams + 1) b))
  unless t.bodies.size = t.numFields ∧ scopedOk do
    fail (.internal "direct structure: projection body scoping")
  unless (← fe.find? t.structName).isSome do
    fail (.internal "direct structure: projection table before its structure")
  unless (← fe.findTable? t.structName).isNone do
    fail (.invalid "projection table taken")

/-! ## The per-field universe bound -/

def checkStructFieldSortsI (mode : CheckMode) (fe : EnvV) (isProp large : Bool)
    (s : Handle) (nP : Nat) (fvs idxArgs : List Handle) : Nat → AM σ Unit
  | 0 => pure ()
  | j + 1 => do
    let fv ← unwrapOr fvs[j]? (.internal "direct sum: field index")
    let ty ← inferTypeCore mode fe checkFuel (nP + j) (← fvarTypeD fv)
    let u ← ensureSortCore mode fe checkFuel (nP + j) ty
    if !isProp then do
      unless ← liftFueled "level comparison" (← lvlLeq? u s) do
        fail (.invalid "a constructor field lives in a larger universe than its inductive type")
    else if large then do
      let z ← zeroLevel
      unless (← lvlEq? u z) == some true || idxArgs.contains fv do
        fail (.invalid "direct sum: large eliminator with a non-propositional \
          field outside the indices")
    checkStructFieldSortsI mode fe isProp large s nP fvs idxArgs j

end ConLecheX86.Model.Ind
