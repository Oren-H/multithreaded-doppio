-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.Install
public import ConLecheX86.M4b.BlockTail
public import ConLecheX86.M4b.GenRec
public import ConLecheX86.M4b.StructParts
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

/-! ## The recursor's own type -/

def piTele : Nat → Handle → AM σ (Nat × Handle)
  | 0, _ => fail (.internal "fuel exhausted: piTele")
  | fuel + 1, h => do
    if (← tagOf h) == ETag.forallE then
      match ← viewBind h with
      | none => failDanglingE
      | some (_, b) => do
        let r ← piTele fuel b
        pure (r.1 + 1, r.2)
    else pure (0, h)

def iotaFrame (cv : CValH) (mI rP : Nat) :
    AM σ (Option (List Handle × List Handle × Handle)) := do
  match ← stripPis rP cv.type with
  | none => pure none
  | some (pre, rest) =>
    match ← stripPis (← addWord (mI - rP) 1) rest with
    | none => pure none
    | some (doms, body) => pure (some (pre, doms, body))

def isMinorAt (pre : List Handle) (mot q : Nat) : AM σ Bool := do
  let d ← exprGetD pre q
  let t ← piTele coreWalkFuel d
  let hd ← getAppFn coreWalkFuel t.2
  if (← tagOf hd) == ETag.bvar then
    match ← viewBVar hd with
    | none => failDanglingE
    | some m => if mot < q then pure (m == t.1 + (q - 1 - mot)) else pure false
  else pure false

def minorsFrom (pre : List Handle) (mot : Nat) (q : Nat) : AM σ (List Nat) := do
  if q < pre.length then do
    let b ← isMinorAt pre mot q
    let rest ← minorsFrom pre mot (q + 1)
    if b then pure (q :: rest) else pure rest
  else pure []
termination_by pre.length - q

structure IotaRec where
  pre : List Handle
  minors : List Nat
  us : Handle
  params : List Handle
  deriving Inhabited

def iotaRecMajor (pre doms : List Handle) (nIdx rP k : Nat) : AM σ (Option IotaRec) := do
  let minors ← minorsFrom pre (rP + nIdx - k) 0
  let dom ← exprGetD doms nIdx
  let dh ← getAppFn coreWalkFuel dom
  if (← tagOf dh) == ETag.const then
    match ← viewConst dh with
    | none => failDanglingE
    | some (_, us) => do
      let args ← getAppArgs coreWalkFuel dom
      let ps ← (args.take (args.length - nIdx)).mapM (exprDropVars nIdx)
      pure (some ⟨pre, minors, us, ps⟩)
  else pure none

def iotaRecOf (cv : CValH) (mI rP : Nat) : AM σ (Option IotaRec) := do
  let nIdx := mI - rP
  match ← iotaFrame cv mI rP with
  | none => pure none
  | some (pre, doms, body) =>
    let hd ← getAppFn coreWalkFuel body
    if (← tagOf hd) == ETag.bvar then
      match ← viewBVar hd with
      | none => failDanglingE
      | some k => iotaRecMajor pre doms nIdx rP k
    else pure none

structure IIotaParts where
  fieldDoms : List Handle
  idx : List Handle
  us : Handle
  params : List Handle
  deriving Inhabited

def liftFieldDoms (amt : Nat) : List Handle → Nat → AM σ (List Handle)
  | [], _ => pure []
  | d :: ds, j => do
    let d' ← liftLooseBVarsFast coreWalkFuel amt j d
    let rest ← liftFieldDoms amt ds (j + 1)
    pure (d' :: rest)

def liftIdxArgs (amt nT nF : Nat) : List Handle → AM σ (List Handle)
  | [] => pure []
  | a :: as => do
    let b ← exprDropVars nT a
    let c ← liftLooseBVarsFast coreWalkFuel amt nF b
    let rest ← liftIdxArgs amt nT nF as
    pure (c :: rest)

def iotaPartsOfAt (rr : IotaRec) (rP nIdx i : Nat) (rl : RecRuleH) :
    AM σ (Option IIotaParts) := do
  if i < rr.minors.length then do
    let q := rr.minors.getD i 0
    let d ← exprGetD rr.pre q
    match ← stripPis rl.nfields d with
    | none => pure none
    | some (fd, inner) => do
      let fds ← liftFieldDoms (rP - q) fd 0
      let t ← piTele coreWalkFuel inner
      let args ← getAppArgs coreWalkFuel t.2
      let idx ← liftIdxArgs (rP - q) t.1 rl.nfields (args.take nIdx)
      pure (some ⟨fds, idx, rr.us, rr.params⟩)
  else pure none

/-! ## The proofs' reading: through the constructor -/

def ctorLevelsAt (rl : RecRuleH) (ctorLps : List Handle) : AM σ Handle := do
  match rl.fire with
  | .nested lvls _ => internLsNode lvls
  | .levels lvls => internLsNode lvls
  | .plain => paramLevels ctorLps

def iotaBVars (rP n : Nat) (i : Nat) : AM σ (List Handle) := do
  if i < n then do
    let b ← internBVarE (rP - 1 - i)
    let rest ← iotaBVars rP n (i + 1)
    pure (b :: rest)
  else pure []
termination_by n - i

def iotaParamsAt (rl : RecRuleH) (rP cnP : Nat) : AM σ (List Handle) := do
  match rl.fire with
  | .nested _ pins => pure pins
  | _ => iotaBVars rP (min cnP rP) 0

def iotaPartsAtBody (cnP mI rP : Nat) (rl : RecRuleH) (lvls : Handle) (params pd : List Handle)
    (ctorBody : Handle) : AM σ (Option (IIotaParts × List Handle)) := do
  let body ← instantiateLiftFast coreWalkFuel ctorBody params.toArray
  match ← stripPis rl.nfields body with
  | none => pure none
  | some (fieldDoms, concl) => do
    let args ← getAppArgs coreWalkFuel concl
    let indices := args.drop cnP
    if params.length = cnP then
      if rP ≤ mI then
        if indices.length = mI - rP then pure (some (⟨fieldDoms, indices, lvls, params⟩, pd))
        else pure none
      else pure none
    else pure none

def iotaPartsAt (cvj : CValH) (cnP mI rP : Nat) (rl : RecRuleH) :
    AM σ (Option (IIotaParts × List Handle)) := do
  let lvls ← ctorLevelsAt rl cvj.levelParams
  let params ← iotaParamsAt rl rP cnP
  let ty ← instLPFast coreWalkFuel cvj.levelParams lvls cvj.type
  match ← stripPis cnP ty with
  | none => pure none
  | some (pd, ctorBody) => iotaPartsAtBody cnP mI rP rl lvls params pd ctorBody

/-! ## The checker's rule: the two readings are one -/

def lvlEq : Nat → Handle → Handle → AM σ Bool
  | 0, _, _ => fail (.internal "fuel exhausted: lvlEq")
  | fuel + 1, a, b => do
    if a == b then pure true
    else if (← tagOf a) == (← tagOf b) then
    if (← tagOf a) == ETag.sort then
      match ← viewSort a, ← viewSort b with
      | some u, some v => do
        pure ((← lvlEq? u v) == some true)
      | _, _ => failDanglingE
    else if (← tagOf a) == ETag.const then
      match ← viewConst a, ← viewConst b with
      | some (n, us), some (m, vs) => do
        if n == m then do
          pure ((← lvlsEq? us vs) == some true)
        else pure false
      | _, _ => failDanglingE
    else if (← tagOf a) == ETag.app then
      match ← viewApp a, ← viewApp b with
      | some (f, x), some (g, y) => do
        if ← lvlEq fuel f g then lvlEq fuel x y else pure false
      | _, _ => failDanglingE
    else if (← tagOf a) == ETag.lam || (← tagOf a) == ETag.forallE then
      match ← viewBind a, ← viewBind b with
      | some (t, x), some (t', y) => do
        if ← lvlEq fuel t t' then lvlEq fuel x y else pure false
      | _, _ => failDanglingE
    else if (← tagOf a) == ETag.letE then
      match ← viewLet a, ← viewLet b with
      | some (t, v, x), some (t', v', y) => do
        if ← lvlEq fuel t t' then
          if ← lvlEq fuel v v' then lvlEq fuel x y else pure false
        else pure false
      | _, _ => failDanglingE
    else if (← tagOf a) == ETag.proj then
      match ← viewProj a, ← viewProj b with
      | some (s, i, x), some (s', i', y) => do
        if s == s' then
          if i == i' then lvlEq fuel x y else pure false
        else pure false
      | _, _ => failDanglingE
    else pure false
    else pure false

def topName (s : String) : AM σ Handle := do
  let a ← internNNode .anonymous
  internNNode (.str a (← internS s))

def annWitness (fe : EnvV) (D : Handle) : AM σ Bool := do
  if (← tagOf D) == ETag.const then
    match ← viewConst D with
    | none => failDanglingE
    | some (n, us) => do
      match ← viewLsLen us with
      | some 0 => do
        let m ← internNNode (.str n (← internS "missing"))
        match ← fe.find? m with
        | some c =>
          if c.toConstantVal.type == D then pure (c.toConstantVal.levelParams.length == 0)
          else pure false
        | none => pure false
      | some _ => pure false
      | none => failDanglingLs
  else pure false

def annIdentBody (fe : EnvV) (p p' : Handle) (arity : Nat) (b : Handle) : AM σ Bool := do
  if arity == 1 then
    if (← tagOf b) == ETag.bvar then
      match ← viewBVar b with
      | none => failDanglingE
      | some j => if j == 0 then pure (p == p') else pure false
    else pure false
  else if arity == 2 then
    if (← tagOf b) == ETag.lam then
      match ← viewBind b with
      | none => failDanglingE
      | some (D, c) =>
        if (← tagOf c) == ETag.bvar then
          match ← viewBVar c with
          | none => failDanglingE
          | some j =>
            if j == 1 then
              if p == p' then do
                let z ← internBVarE 0
                if D == z then pure true else annWitness fe D
              else pure false
            else pure false
        else pure false
    else pure false
  else pure false

def annIdentVal (fe : EnvV) (lps : List Handle) (arity : Nat) (v : Handle) : AM σ Bool := do
  if lps.length == 1 then
    if (← tagOf v) == ETag.lam then
      match ← viewBind v with
      | none => failDanglingE
      | some (ty, b) =>
        if (← tagOf ty) == ETag.sort then
          match ← viewSort ty with
          | none => failDanglingE
          | some u => do
            match ← viewL u with
            | .param p' => annIdentBody fe (lps.getD 0 default) p' arity b
            | _ => pure false
        else pure false
    else pure false
  else pure false

def annIdent (fe : EnvV) (n : Handle) (arity : Nat) : AM σ Bool := do
  match ← fe.find? n with
  | some (.defnInfo cv v _) => annIdentVal fe cv.levelParams arity v
  | _ => pure false

def annEq (fe : EnvV) : Nat → Handle → Handle → AM σ Bool
  | 0, _, _ => fail (.internal "fuel exhausted: annEq")
  | fuel + 1, s, c => do
    if ← lvlEq coreWalkFuel s c then pure true
    else if (← tagOf c) == ETag.app then
      match ← viewApp c with
      | none => failDanglingE
      | some (f, x) =>
        if (← tagOf f) == ETag.app then
          match ← viewApp f with
          | none => failDanglingE
          | some (g, a) =>
            if (← tagOf g) == ETag.const then
              match ← viewConst g with
              | none => failDanglingE
              | some (n, us) => do
                match ← viewLsLen us with
                | some 1 => do
                  let o ← topName "optParam"
                  let t ← topName "autoParam"
                  if n == o || n == t then
                    if ← annIdent fe n 2 then annEq fe fuel s a else pure false
                  else pure false
                | some _ => pure false
                | none => failDanglingLs
            else pure false
        else if (← tagOf f) == ETag.const then
          match ← viewConst f with
          | none => failDanglingE
          | some (n, us) => do
            match ← viewLsLen us with
            | some 1 => do
              let o ← topName "outParam"
              let t ← topName "semiOutParam"
              if n == o || n == t then
                if ← annIdent fe n 1 then annEq fe fuel s x else pure false
              else pure false
            | some _ => pure false
            | none => failDanglingLs
        else pure false
    else pure false

def listLvlEq : List Handle → List Handle → AM σ Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← lvlEq coreWalkFuel a b then listLvlEq as bs else pure false
  | _, _ => pure false

def listAnnEq (fe : EnvV) : List Handle → List Handle → AM σ Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← annEq fe coreWalkFuel a b then listAnnEq fe as bs else pure false
  | _, _ => pure false

def paramsAnnEq (fe : EnvV) (cnP : Nat) (cv : CValH) (pd : List Handle) : AM σ Bool := do
  match ← stripPis cnP cv.type with
  | some (rd, _) => listAnnEq fe rd pd
  | none => pure false

def iotaPartsRel (fe : EnvV) (cnP : Nat) (cv : CValH) (rl : RecRuleH)
    (p' p : IIotaParts) (pd : List Handle) : AM σ Bool := do
  if p'.idx == p.idx then
    if p'.us == p.us then
      if p'.params == p.params then
        if ← listLvlEq p'.fieldDoms p.fieldDoms then pure true
        else
          match rl.fire with
          | .plain =>
            if ← paramsAnnEq fe cnP cv pd then listAnnEq fe p'.fieldDoms p.fieldDoms
            else pure false
          | _ => pure false
      else pure false
    else pure false
  else pure false

def ruleReads (fe : EnvV) (cv : CValH) (rr : Option IotaRec) (mI rP i : Nat)
    (rl : RecRuleH) : AM σ Bool := do
  match rr with
  | none => pure false
  | some r =>
    match ← iotaPartsOfAt r rP (mI - rP) i rl with
    | none => pure false
    | some p' =>
      match ← fe.find? rl.ctor with
      | some (.ctorInfo cvj cnP _ _) =>
        match ← iotaPartsAt cvj cnP mI rP rl with
        | some (p, pd) => iotaPartsRel fe cnP cv rl p' p pd
        | none => pure false
      | _ => pure false

def rulesRead (fe : EnvV) (cv : CValH) (rr : Option IotaRec) (mI rP : Nat) :
    List RecRuleH → Nat → AM σ Bool
  | [], _ => pure true
  | rl :: rest, i => do
    if ← ruleReads fe cv rr mI rP i rl then rulesRead fe cv rr mI rP rest (i + 1)
    else pure false

def recReads (fe : EnvV) (ci : CInfoH) : AM σ Bool := do
  match ci with
  | .recInfo cv mI rP _ rules => do
    let rr ← iotaRecOf cv mI rP
    rulesRead fe cv rr mI rP rules 0
  | _ => pure true

def recsRead (fe : EnvV) : List CInfoH → AM σ Bool
  | [] => pure true
  | ci :: rest => do
    if ← recReads fe ci then recsRead fe rest else pure false

def blockReadsAt (fe : EnvV) (p : BlockShape) : AM σ (Bool × EnvV) := do
  let cs ← blockConstants p
  let recs ← blockRecs p p.recs
  let (feR, prevs) := consBlockRecsTemp cs fe []
  let ok ← recsRead feR recs
  let fe₀ := (prevs.foldr (fun (n, prev) acc => acc.popTemp n prev) feR).setFlags fe.natLit
    fe.strLit
  pure (ok, fe₀)

end ConLecheX86.Model.Ind
