-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.BlockInstall
public import ConLecheX86.M4b.StructParts
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

def _root_.ConLecheX86.Model.EnvV.pushAll : List CInfoH → EnvV → EnvV
  | [], fe => fe
  | ci :: rest, fe => EnvV.pushAll rest (fe.push ci)

def _root_.ConLecheX86.Model.EnvV.pushTable (fe : EnvV) (t : ProjTableH) : EnvV :=
  { fe with base := { fe.base with tables := fe.base.tables.push t } }

def _root_.ConLecheX86.Model.EnvV.pushTables : List ProjTableH → EnvV → EnvV
  | [], fe => fe
  | t :: rest, fe => EnvV.pushTables rest (fe.pushTable t)

def _root_.ConLecheX86.Model.EnvV.pushDelta (fe : EnvV) (L : List CInfoH) (Q : List ProjTableH) : EnvV :=
  EnvV.pushTables Q (EnvV.pushAll L fe)

def blockFormers (p : BlockShape) (isRec : Bool) : AM σ (List CInfoH) :=
  (p.members.map (·.declared)).zipIdx.mapM fun (cv, i) => do
    pure (.indInfo cv (← blockCapsAt p i isRec))

def blockCtors (p : BlockShape) : List CInfoH :=
  p.ctorGroups.flatMap fun g => g.2.map fun c => .ctorInfo c.1 p.nP c.2 g.1

def exprDropVars : Nat → Handle → AM σ Handle
  | 0, e => pure e
  | n + 1, e => do
    let s0 ← internSortE (← zeroLevel)
    exprDropVars n (← instantiate1Fast coreWalkFuel e s0 0)

def recFire (p : BlockShape) (rc : RecShape) : AM σ RecRuleFireH := do
  if rc.tgt < p.k then pure .plain
  else
    match ← stripPis rc.mI rc.cvR.type with
    | none => pure .plain
    | some q =>
      if (← tagOf q.2) == ETag.forallE then
        match ← viewBind q.2 with
        | none => failDanglingE
        | some (dom, _) => do
          let hd ← getAppFn coreWalkFuel dom
          if (← tagOf hd) == ETag.const then
            match ← viewConst hd with
            | none => failDanglingE
            | some (_, us) => do
              let lvls ← viewLs us
              let args ← getAppArgs coreWalkFuel dom
              let nI := rc.mI - rc.rP
              let ps ← (args.take (args.length - nI)).mapM (exprDropVars nI)
              pure (.nested lvls ps)
          else pure .plain
      else pure .plain

def blockRecs (p : BlockShape) : List RecShape → AM σ (List CInfoH)
  | [] => pure []
  | rc :: rest => do
    let f ← recFire p rc
    let r : CInfoH :=
      .recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := f }))
    pure (r :: (← blockRecs p rest))

def blockTables (p : BlockShape) : List MemberShape → AM σ (Option (List ProjTableH))
  | [] => pure (some [])
  | ms :: rest => do
    match ms.structCtor? with
    | some c =>
      match ← structProjBodies ms.declared.name p.nP c.2 c.1.type with
      | some bodies =>
        let t : ProjTableH := ⟨ms.declared.name, p.lps, p.nP, c.1.name, c.2, bodies⟩
        pure ((← blockTables p rest).map (t :: ·))
      | none => pure none
    | none => blockTables p rest

def blockConstants (p : BlockShape) : AM σ (List CInfoH) := do
  let isRec ← blockIsRec p
  let fs ← blockFormers p isRec
  pure (fs ++ blockCtors p ++ (← blockRecs p p.recs))

end ConLecheX86.Model.Ind
