module

public import ConLecheX86.Hand.Model.ProjLazy

@[expose] public section

namespace ConLecheX86.Hand.Model.ProjLazy

open ConLeche
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH

section

variable (LR : Handle → Handle → Array Handle → RM Handle) (fe : EnvV) (eager : Bool)

/-- **The one walk is taken** for the constant `h` and the field `f`. -/
def oneWalkH (h f : Handle) : RM Bool := do
  match ← probeConstVal h with
  | some _ => pure false
  | none =>
    match ← Red.view h with
    | .const n _ => do
      let s ← get
      pure ((fe.base.findH s.store n).isSome && s.store.lbr f != satLbr)
    | _ => pure false

/-- The answer at the mark's answer `a` (0 or 1), as before: the parts at the levels, then the arguments. -/
def twoWalksH (sn : Handle) (i : Nat) (pe h : Handle) (na a : Nat) (b f : Handle) : RM (Option Handle) := do
  match ← partsAtH fe h na a b f with
  | none => pure none
  | some (b', f') => do
    let args ← Red.appArgsArr pe
    if a = 0 then do
      let r ← Red.instRevRange f' args 0 na
      pure (some r)
    else do
      let e' ← Red.instRevRange b' args 0 na
      putUM fe eager .whnf pe e'
      reduceProjCoreH fe sn i e'

/-- `projLazyAtH` with the one walk. -/
def projLazyAtOH (sn : Handle) (i : Nat) (pe h : Handle) (na : Nat) : RM (Option Handle) := do
  match ← Red.view h with
  | .const c us =>
    if na = 2 ∧ (← M3c.levelsNilQH us) ∧ opNameH fe c then pure none else
    if na = 1 ∧ (← M3c.levelsNilQH us) ∧ (M3c.wkIs fe c .natSuccName ∨ M3c.wkIs fe c .byteArraySizeName) then pure none else
    match ← Red.findC fe c with
    | some (.defnInfo cv x _) =>
      if (← Red.lsLen us) = cv.lps.length then do
        let kv ← probeConstVal h
        match ← peelLamsH na (kv.getD x) with
        | some b =>
          match ← Red.view b with
          | .strLit _ => pure none
          | _ =>
            match ← reduceProjCoreH fe sn i b with
            | none => pure none
            | some f => do
              match ← Red.view (← Red.appFn b) with
              | .const kk _ =>
                if M3c.wkIs fe kk .natSuccName ∨ opNameH fe kk then pure none
                else if na = 0 then do
                  let f' ← atLevelsH fe h f
                  pure (some f')
                else do
                  let a ← xSeenH pe
                  if 1 < a then pure none
                  else if a = 0 && (← oneWalkH fe h f) then do
                    let args ← Red.appArgsArr pe
                    let r ← LR h f args
                    pure (some r)
                  else twoWalksH fe eager sn i pe h na a b f
              | _ => pure none
        | none => pure none
      else pure none
    | _ => pure none
  | _ => pure none

/-- **The model of `proj_lazy(pe, sn, i, d)`** with the one walk. -/
def projLazyOH (sn : Handle) (i : Nat) (pe : Handle) : RM (Option Handle) := do
  match ← Red.view pe with
  | .app _ _ => do
    match ← probeU fe eager .whnf pe with
    | some _ => pure none
    | none => do
      let na ← Red.numArgs pe
      let h ← Red.appFn pe
      projLazyAtOH LR fe eager sn i pe h na
  | .const _ _ => do
    match ← probeU fe eager .whnf pe with
    | some _ => pure none
    | none => projLazyAtOH LR fe eager sn i pe pe 0
  | _ => pure none

end

end ConLecheX86.Hand.Model.ProjLazy
