-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.IotaRead
public import ConLecheX86.M4b.BlockTail
public import ConLecheX86.M4b.BlockShape
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLeche ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

def piSortTeleLen? : Nat → Handle → AM σ (Option Nat)
  | 0, _ => fail (.internal "fuel exhausted: piSortTeleLen?")
  | fuel + 1, h => do
    match ← view h with
    | .forallE _ body => pure ((← piSortTeleLen? fuel body).map (· + 1))
    | .sort _ => pure (some 0)
    | _ => pure none

def indParamsOk (nP : Nat) : List CInfoH → AM σ Bool
  | [] => pure true
  | ci :: rest => do
    let ok ← match ci with
      | .indInfo cvT _ => do
        match ← piSortTeleLen? coreWalkFuel cvT.type with
        | some n => pure (decide (nP ≤ n))
        | none => pure true
      | .ctorInfo _ nPc _ _ => pure (nPc == nP)
      | _ => pure true
    if ok then indParamsOk nP rest else pure false

def checkIndDelta (fe : EnvV) (block : List CInfoH) (nP : Nat) :
    AM σ (List CInfoH × List ProjTableH) := do
  if !(← indParamsOk nP block) then
    fail (.invalid "number of parameters mismatch")
  else
    match ← readBlock nP block with
    | .ok p => do
      let (cs, Q) ← checkBlockDelta .verified fe block p
      let recs ← blockRecs p p.recs
      bumpLGenN cs.length
      if ← recsRead (fe.pushAll cs) recs then do
        bumpLGenN (if (fe.pushAll cs).ovl.isEmpty then 0 else 1)
        pure (cs, Q)
      else fail (.invalid "the recursor's minor premise does not state the constructor's fields, indices and parameters as the constructor's type does")
    | .error e => fail e

def checkIndRoute (fe : EnvV) (block : List CInfoH) (nP : Nat) : AM σ EnvV := do
  let (cs, Q) ← checkIndDelta fe block nP
  pure (fe.pushDelta cs Q)

end ConLecheX86.Model.Ind
