-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.SumInstall
public import ConLecheX86.M4b.BlockShape
public import ConLecheX86.M4b.StructParts
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

/-! ## The capability record, per member -/

def memberNeverZero (p : BlockShape) (mi : Nat) : AM σ Bool := do
  match p.members[mi]? with
  | some ms => pure (← formerZ ms.declared).isNever
  | none => pure false

def blockCapsAt (p : BlockShape) (mi : Nat) (isRec : Bool) : AM σ IndCapsH := do
  let neverZero ← memberNeverZero p mi
  let names := p.memberNames
  match p.members[mi]? with
  | some ms =>
    match ms.ctors with
    | [c] =>
      let nIdx := ms.nIdx
      let eta : Bool :=
        if nIdx != 0 then false
        else if isRec then false
        else (p.flagsAt mi).hasEta
      pure { eta := eta
             all := names
             nparams := p.nP
             nIdx := nIdx
             ctors := [c.1.name]
             neverZero := neverZero }
    | cs => pure { all := names, nparams := p.nP, nIdx := ms.nIdx,
                   ctors := cs.map (·.1.name), neverZero := neverZero }
  | none => pure { all := names, nparams := p.nP, nIdx := 0, ctors := [], neverZero := neverZero }

def piDomsMentionAny (names : List Handle) : Nat → Handle → AM σ Bool
  | 0, _ => fail (.internal "fuel exhausted: piDomsMentionAny")
  | fuel + 1, e => do
    if (← tagOf e) == ETag.forallE then
      match ← viewBind e with
      | none => failDanglingE
      | some (ty, b) =>
        if ← mentionsAnyConst names ty then pure true
        else piDomsMentionAny names fuel b
    else pure false

def blockIsRec (p : BlockShape) : AM σ Bool := do
  let names := p.memberNames
  p.members.anyM fun ms =>
    ms.ctors.anyM fun c => piDomsMentionAny names coreWalkFuel c.1.type

/-! ## Stage 1: the formers -/

def checkBlockTele (mode : CheckMode) (fe : EnvV) (nP : Nat) (ms : MemberShape) :
    AM σ (CValH × Handle) := do
  checkConstantVal mode fe ms.cvT false false false
  let (cvTa, s) ← checkSumTele (nP + ms.nIdx) ms.cvT
  match ← stripPis (nP + ms.nIdx) cvTa.type with
  | none => fail (.internal "direct sum: type former telescope")
  | some q => do
    let srt ← internSortE s
    if q.2 == srt then pure (cvTa, s)
    else fail (.internal "direct sum: type former result sort")

def checkBlockTeles (mode : CheckMode) (fe : EnvV) (nP : Nat) :
    List MemberShape → AM σ (List (CValH × Handle))
  | [] => pure []
  | ms :: rest => do
    let r ← checkBlockTele mode fe nP ms
    let rs ← checkBlockTeles mode fe nP rest
    pure (r :: rs)

def checkBlockDomsAt (mode : CheckMode) (fe : EnvV) (off : Nat)
    (fvs doms : List Handle) : Nat → AM σ Unit
  | 0 => pure ()
  | j + 1 => do
    let a ← unwrapOr fvs[j]? (.internal "block: domain index")
    let b ← unwrapOr doms[j]? (.internal "block: domain index")
    let aT ← fvarTypeD a
    unless ← isDefEqCore mode fe checkFuel (off + j) aT b do
      fail (.invalid "parameters of all inductive datatypes must match")
    checkBlockDomsAt mode fe off fvs doms j

def checkBlockAgree (mode : CheckMode) (fe : EnvV) (nP : Nat)
    (cvTa₀ : CValH) (s₀ : Handle) : List (CValH × Handle) → AM σ Unit
  | [] => pure ()
  | (cvTa, s) :: rest => do
    let tq₀ ← unwrapOr (← openPisAtFvarsF nP cvTa₀.type 0)
      (.internal "block: type former telescope")
    let tq ← unwrapOr (← openPisAtFvarsF nP cvTa.type 0)
      (.invalid "parameters of all inductive datatypes must match")
    unless tq.1.length == tq₀.1.length do
      fail (.invalid "parameters of all inductive datatypes must match")
    let doms ← fvarTypeDs tq₀.1
    checkBlockDomsAt mode fe 0 tq.1 doms nP
    unless ← liftFueled "level comparison" (← lvlEq? s s₀) do
      fail (.invalid "mutually inductive types must live in the same universe")
    checkBlockAgree mode fe nP cvTa₀ s₀ rest

def consBlockInds (p₁ : BlockShape) (isRec : Bool) :
    List CValH → Nat → EnvV → AM σ EnvV
  | [], _, fe => pure fe
  | cvTa :: rest, i, fe => do
    let caps ← blockCapsAt p₁ i isRec
    bumpLGen
    consBlockInds p₁ isRec rest (i + 1) (fe.push (.indInfo cvTa caps))

def checkBlockInds (mode : CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    AM σ (EnvV × BlockShape) :=
  match p.members with
  | [] => fail (.internal "block: no type former")
  | ms₀ :: rest => do
    let nP := p.nP
    let (cvTa₀, s₀) ← checkBlockTele mode fe nP ms₀
    let cvs ← checkBlockTeles mode fe nP rest
    checkBlockAgree mode fe nP cvTa₀ s₀ cvs
    let p₁ ← p.withSort s₀
    let fe₁ ← consBlockInds p₁ isRec (p.members.map (·.declared)) 0 fe
    pure (fe₁, p₁)

/-! ## Stage 1b: the constructors, and the positivity check -/

def BlockShape.nestCtx (p : BlockShape) (fvsP : List Handle) : AM σ NestCtx := do
  let lps := p.lps
  let lvls ← paramLevels lps
  pure { names := p.memberNames, lps := lps, nP := p.nP, nIdxs := p.nIdxs,
         params := fvsP, sort := p.resSort, formers := p.formers, lvls := lvls,
         bound := p.boundedProp }

def checkBlockCtors (mode : CheckMode) (fe₀ fe : EnvV) (p : BlockShape) :
    List MemberShape → AM σ Unit
  | [] => pure ()
  | ms :: rest => do
    checkSumCtors mode fe₀ fe ms.cvT.name p.lps p.nP ms.nIdx p.resSort
      p.isProp p.large ms.cvT ms.ctors
    checkBlockCtors mode fe₀ fe p rest

def checkAbsCtorSorts (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (isProp : Bool) :
    List (CValH × Nat) → List (List NestFieldKind × Handle) → AM σ Unit
  | c :: cs, o :: os => do
    let tyN := o.2
    let nF := c.2
    unless ← allLevelParamsDefined ctx.lps tyN do
      fail (.internal "direct rec: a positivity normal form outside the block's level \
        parameters")
    let hi := ctx.hiAt 0
    let xq ← unwrapOr (← openPisAtFvarsF nF tyN hi)
      (.internal "direct rec: abstracted constructor fields")
    checkStructFieldSortsI mode fe isProp false ctx.sort hi xq.1 [] nF
    checkAbsCtorSorts mode fe ctx isProp cs os
  | _, _ => pure ()

def checkAbsCtorSortsAll (mode : CheckMode) (fe : EnvV) (ctx : NestCtx) (isProp : Bool) :
    List (List (CValH × Nat)) → List (List (List NestFieldKind × Handle)) → AM σ Unit
  | cs :: css, os :: oss => do
    checkAbsCtorSorts mode fe ctx isProp cs os
    checkAbsCtorSortsAll mode fe ctx isProp css oss
  | _, _ => pure ()

def blockNestCtx (p : BlockShape) : AM σ (NestCtx × List Handle) := do
  match p.formers with
  | [] => fail (.internal "direct rec: no type former")
  | cvTa₀ :: _ => do
    let pq ← unwrapOr (← openPisAtFvarsF p.nP cvTa₀.type 0)
      (.internal "direct rec: type former telescope")
    let ctx ← p.nestCtx pq.1
    let holes ← unwrapOr (← nestHoles ctx)
      (.internal "direct rec: a member is not a stored former")
    pure (ctx, holes)

def nestOutKinds (outs : List (List (List NestFieldKind × Handle))) :
    List (List (List NestFieldKind)) :=
  outs.map (·.map (·.1))

def checkBlockPositivity (mode : CheckMode) (fe : EnvV) (p : BlockShape) :
    AM σ (List (List (List NestFieldKind × Handle)) × NestState) := do
  let (ctx, holes) ← blockNestCtx p
  nestUniform ctx p.memberCtors
  let (outs, ns) ← nestRoot mode fe ctx holes p.memberCtors {} []
  let z ← zeroLevel
  let isProp := (← lvlEq? ctx.sort z) == some true
  checkAbsCtorSortsAll mode fe ctx isProp p.memberCtors outs
  pure (outs, ns)

/-! ## Stage 2: the tail -/

def checkBlockIdxSorts (mode : CheckMode) (fe : EnvV) (p : BlockShape) :
    List MemberShape → AM σ Unit
  | [] => pure ()
  | ms :: rest => do
    let tq ← unwrapOr (← openPisAtFvarsF (p.nP + ms.nIdx) ms.cvT.type 0)
      (.internal "direct rec: type former telescope")
    checkStructFieldSortsI mode fe true false p.resSort p.nP (tq.1.drop p.nP) [] ms.nIdx
    checkBlockIdxSorts mode fe p rest

def consBlockCtors (nP : Nat) : List (Handle × List (CValH × Nat)) → EnvV → EnvV
  | [], fe => fe
  | (T, ctorList) :: rest, fe => consBlockCtors nP rest (consSumCtors nP T ctorList fe)

end ConLecheX86.Model.Ind
