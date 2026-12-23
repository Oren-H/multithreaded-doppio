-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

/-! ## Level lists over handles -/

def paramLevels (lps : List Handle) : AM σ Handle := do
  let rec go : List Handle → AM σ (List Handle)
    | [] => pure []
    | n :: ns => do
      let u ← internLNode (.param n)
      let rest ← go ns
      pure (u :: rest)
  internLsNode (← go lps)

/-! ## The spines -/

def structPsAt (o nP : Nat) : AM σ (List Handle) :=
  let rec go : Nat → Nat → AM σ (List Handle)
    | 0, _ => pure []
    | n + 1, k => do
      let b ← internE (.bvar (o + nP - 1 - k))
      let rest ← go n (k + 1)
      pure (b :: rest)
  go nP 0

def structElimLevel (elim : Handle) (large : Bool) : AM σ Handle :=
  if large then internLNode (.param elim) else internLNode .zero

/-! ## A constructor's residual at an indexed family -/

def structCtorResidOk (T : Handle) (lps : List Handle) (nP o nIdx : Nat)
    (cbody : Handle) : AM σ Bool := do
  let us ← paramLevels lps
  let hd ← internE (.const T us)
  let fn ← getAppFn coreWalkFuel cbody
  let args ← getAppArgs coreWalkFuel cbody
  let ps ← structPsAt o nP
  pure (fn == hd && args.length == nP + nIdx && args.take ps.length == ps)

/-! ## The projection bodies -/

def structProjPs (nP : Nat) : AM σ (List Handle) := structPsAt 1 nP

def structProjArgP (T : Handle) (j : Nat) : AM σ Handle := do
  let b ← internE (.bvar 0)
  internE (.proj T j b)

def structProjBodiesGo (T : Handle) (vs : Array Handle) : Nat → Nat → Handle → AM σ (Option (List Handle))
  | 0, _, _ => pure (some [])
  | k + 1, i, h => do
    if (← tagOf h) == ETag.forallE then
      match ← view h with
      | .forallE fdom body => do
        let b ← instantiateLiftFast coreWalkFuel fdom vs 0
        let a ← structProjArgP T i
        match ← structProjBodiesGo T (vs.push a) k (i + 1) body with
        | some r => pure (some (b :: r))
        | none => pure none
      | _ => pure none
    else pure none

def structProjBodies (T : Handle) (nP nF : Nat) (cty : Handle) :
    AM σ (Option (Array Handle)) := do
  match ← stripPis nP cty with
  | some p => do
    let ps ← structProjPs nP
    match ← structProjBodiesGo T ps.toArray nF 0 p.2 with
    | some l => pure (some l.toArray)
    | none => pure none
  | none => pure none

/-! ## `mentionsConst` — `mentionsAnyConst` at one name -/

def mentionsConstGo (T : Handle) (memo : Std.HashMap Handle Bool) :
    Nat → Handle → AM σ (Bool × Std.HashMap Handle Bool)
  | 0, _ => fail (.internal "fuel exhausted: mentionsConst")
  | fuel + 1, h => do
    match ← view h with
    | .bvar _ => pure (false, memo)
    | .sort _ => pure (false, memo)
    | .natLit _ | .strLit _ => pure (false, memo)
    | .const n _ => pure (n == T, memo)
    | v =>
      match memo[h]? with
      | some r => pure (r, memo)
      | none => do
        let (r, memo) ← match v with
          | .fvar _ ty => mentionsConstGo T memo fuel ty
          | .app f a => do
            let (b₁, memo) ← mentionsConstGo T memo fuel f
            let (b₂, memo) ← mentionsConstGo T memo fuel a
            pure (b₁ || b₂, memo)
          | .lam ty body => do
            let (b₁, memo) ← mentionsConstGo T memo fuel ty
            let (b₂, memo) ← mentionsConstGo T memo fuel body
            pure (b₁ || b₂, memo)
          | .forallE ty body => do
            let (b₁, memo) ← mentionsConstGo T memo fuel ty
            let (b₂, memo) ← mentionsConstGo T memo fuel body
            pure (b₁ || b₂, memo)
          | .letE ty val body => do
            let (b₁, memo) ← mentionsConstGo T memo fuel ty
            let (b₂, memo) ← mentionsConstGo T memo fuel val
            let (b₃, memo) ← mentionsConstGo T memo fuel body
            pure (b₁ || b₂ || b₃, memo)
          | .proj s _ sub => do
            let (b, memo) ← mentionsConstGo T memo fuel sub
            pure (s == T || b, memo)
          | _ => pure (false, memo)
        pure (r, memo.insert h r)

def mentionsConst (T : Handle) (e : Handle) : AM σ Bool := do
  pure (← mentionsConstGo T ∅ coreWalkFuel e).1

end ConLecheX86.Model.Ind
