-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.RecCheck
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

def recDomsAt (mode : CheckMode) (fe : EnvV) (sfvs gfvs : List Handle) :
    Nat → Nat → AM σ Unit
  | _, 0 => pure ()
  | j, k + 1 => do
    match sfvs[j]?, gfvs[j]? with
    | some sv, some gv => do
      let a ← fvarTypeD sv
      let b ← fvarTypeD gv
      unless ← isDefEqCore mode fe checkFuel j a b do
        fail (.invalid "the type of the recursor  is not the generated one: the domain of binder  differs")
      recDomsAt mode fe sfvs gfvs (j + 1) k
    | _, _ => fail (.internal "stored recursor: domain index")

def recTyOpened (mode : CheckMode) (fe : EnvV) (n : Nat) :
    Option (List Handle × Handle) → Option (List Handle × Handle) → AM σ Unit
  | some (sfvs, srest), some (gfvs, grest) => do
    recDomsAt mode fe sfvs gfvs 0 n
    unless ← isDefEqCore mode fe checkFuel n srest grest do
      fail (.invalid "the type of the recursor  is not the generated one: its body after the major differs")
  | none, _ => fail (.invalid "the type of the recursor  is not the generated one: it has fewer than  binders")
  | some _, none => fail (.internal "the generated type of the recursor  has fewer than  binders")

def streamClosed (s g : Handle) : AM σ Bool := do
  if ← looseBVarsBoundedFast coreWalkFuel 0 s then
    if ← hasFvarFast coreWalkFuel s then pure false
    else do
      let h ← hasFvarFast coreWalkFuel g
      pure !h
  else pure false

def recTyCheck (mode : CheckMode) (fe : EnvV) (lps : List Handle) (n : Nat) (s g : Handle) :
    AM σ Unit := do
  unless ← streamClosed s g do
    fail (.invalid "the type of the recursor  is not closed")
  unless ← allLevelParamsDefined lps s do
    fail (.invalid "undeclared universe parameter in the type of the recursor ")
  unless ← constsResolveFFast fe s do
    fail (← unresolvedConstsError "the type of the recursor" s)
  let st ← inferTypeCore mode fe checkFuel 0 s
  let _ ← ensureSortCore mode fe checkFuel 0 st
  let so ← openPisAtFvarsF n s 0
  let go ← openPisAtFvarsF n g 0
  recTyOpened mode fe n so go

def ruleAgree (mode : CheckMode) (fe : EnvV) (lps : List Handle) (s g : Handle) : AM σ Unit := do
  unless ← streamClosed s g do
    fail (.invalid "the recursor 's rule for  has a right-hand side that is not closed")
  unless ← allLevelParamsDefined lps s do
    fail (.invalid "the recursor 's rule for  has an undeclared universe parameter")
  unless ← constsResolveFFast fe s do
    fail (← unresolvedConstsError "the recursor's rule" s)
  let ts ← inferTypeCore mode fe checkFuel 0 s
  let tg ← inferTypeCore mode fe checkFuel 0 g
  unless ← isDefEqCore mode fe checkFuel 0 ts tg do
    fail (.invalid "the recursor 's rule for  has a right-hand side whose type is not the generated one's")
  unless ← isDefEqCore mode fe checkFuel 0 s g do
    fail (.invalid "the recursor 's rule for  has a right-hand side that is not definitionally equal to the generated one")

def streamNestedDom (dom : Handle) (n : Nat) (lvls : List Handle) (pins : List Handle) : AM σ Bool := do
  let hd ← getAppFn coreWalkFuel dom
  if (← tagOf hd) == ETag.const then
    match ← viewConst hd with
    | none => failDanglingE
    | some (_, us) => do
      let usv ← viewLs us
      if usv == lvls then
        let args ← getAppArgs coreWalkFuel dom
        let ps ← pins.mapM (liftLooseBVarsFast coreWalkFuel n 0)
        let bs ← (List.range n).mapM (fun i => internBVarE (n - 1 - i))
        pure (args == ps ++ bs)
      else pure false
  else pure false

def streamNestedOk (ty : Handle) (mI rP : Nat) : RecRuleFireH → AM σ Bool
  | .plain => pure true
  | .levels _ => pure true
  | .nested lvls pins => do
    match ← stripPis mI ty with
    | none => pure false
    | some (_, rest) =>
      if (← tagOf rest) == ETag.forallE then
        match ← viewBind rest with
        | none => failDanglingE
        | some (dom, _) => streamNestedDom dom (mI - rP) lvls pins
      else pure false

def generatedFire (M : TargetMajor) (rP : Nat) : AM σ RecRuleFireH :=
  match M.member with
  | none => auxRuleFire M rP
  | some _ => pure .plain

def streamRulesShape : List RecRuleH → List (CValH × Nat) → AM σ Unit
  | [], [] => pure ()
  | r :: rs, c :: cs => do
    unless r.ctor == c.1.name && r.nfields == c.2 do
      fail (.invalid "the recursor 's rule for  is not the generated one's (constructor ,  fields)")
    streamRulesShape rs cs
  | _, _ => fail (.invalid "the recursor  carries  more or fewer rules than the generated one ( unmatched)")

def streamRulesCheck (mode : CheckMode) (fe : EnvV) (lps : List Handle) (rP : Nat) :
    List RecRuleH → List Handle → AM σ Unit
  | r :: rs, g :: gs => do
    ruleBinds rP r
    unless r.rhs == g do
      ruleAgree mode fe lps r.rhs g
    streamRulesCheck mode fe lps rP rs gs
  | [], [] => pure ()
  | _, _ => fail (.internal "the recursor : the generated rules are not one per stored rule")

def streamRecCompare (mode : CheckMode) (fe : EnvV) (rc : RecShape)
    (g : CValH × TargetMajor × List Handle) : AM σ Unit := do
  unless rc.cvR.type == g.1.type do
    recTyCheck mode fe g.1.levelParams (rc.mI + 1) rc.cvR.type g.1.type
  streamRulesCheck mode fe g.1.levelParams rc.rP rc.rules g.2.2

def streamRecCheck (mode : CheckMode) (fe : EnvV) (rc : RecShape)
    (g : CValH × TargetMajor × List Handle) : AM σ Unit := do
  streamRulesShape rc.rules g.2.1.ctors
  let fire ← generatedFire g.2.1 rc.rP
  unless ← streamNestedOk rc.cvR.type rc.mI rc.rP fire do
    fail (.invalid "the recursor 's stored type does not apply its major's container at the generated firing data")
  streamRecCompare mode fe rc g

def streamRecsCheck (mode : CheckMode) (fe : EnvV) :
    List RecShape → List (CValH × TargetMajor × List Handle) → AM σ Unit
  | rc :: rcs, g :: gs => do
    streamRecCheck mode fe rc g
    streamRecsCheck mode fe rcs gs
  | [], [] => pure ()
  | _, _ => fail (.internal "stored recursors: the generated family is not the records'")

def streamKCheck (p : BlockShape) :
    List RecShape → List (CValH × TargetMajor × List Handle) → AM σ Unit
  | rc :: rcs, g :: gs => do
    if p.noRules && !rc.rules.isEmpty then
      fail (.invalid "the recursor  carries reduction rules, but its block has no large \
        eliminator (hasLargeElim is false), so its recursors have none")
    else do
      unless rc.isK == recKExpected p g.2.1 do
        fail (.invalid "recursor  declares k := ; the generated recursor of this block is K-like")
      streamKCheck p rcs gs
  | _, _ => pure ()

/-! ## The declared feature flags -/

def memberFlagsCheck (p : BlockShape) (isRec : Bool) (i : Nat) (ms : MemberShape)
    (f : IndFlags) : AM σ Unit :=
  let kOk : Bool := match ms.ctors with
    | [c] => if i == 0 && p.k == 1 && p.isProp then c.2 == 0 else false
    | _ => false
  let projOk : Bool := if ms.ctors.length == 1 && ms.nIdx == 0 then
      (if f.isImpredicative then false else true)
    else false
  let etaOk : Bool := if f.hasProjections then (if isRec then false else true) else false
  if f.isK && !kOk then
    fail (.invalid "inductive type  is declared with K-like reduction (isK), but it is \
      not a proposition alone in its block with one constructor without fields")
  else if f.hasProjections && !projOk then
    fail (.invalid "inductive type  is declared with projections (hasProjections), but it \
      does not have exactly one constructor and no indices, or it is impredicative")
  else if f.hasEta && !etaOk then
    fail (.invalid "inductive type  is declared with eta (hasEta), but it has no \
      projections or is recursive")
  else pure ()

def membersFlagsCheck (p : BlockShape) (isRec : Bool) :
    Nat → List MemberShape → List IndFlags → AM σ Unit
  | i, ms :: rest, f :: fs => do
    memberFlagsCheck p isRec i ms f
    membersFlagsCheck p isRec (i + 1) rest fs
  | _, _, _ => pure ()

def largeElimFlagOk (p : BlockShape) (f0 : IndFlags) : AM σ Bool := do
  if f0.hasLargeElim then
    if f0.isImpredicative then pure false
    else do
      let l ← readLevelM p.resSort
      if Level.isNeverZero l then pure true
      else
        let n := p.numCtors
        pure (p.k == 1 && (n == 0 || (n == 1 && (f0.hasEta || f0.isK))))
  else pure true

def majorsFlagsCheck (p : BlockShape) (f0 : IndFlags) (fe : EnvV) :
    List TargetMajor → AM σ Unit
  | [] => pure ()
  | M :: Ms =>
    match M.member with
    | some _ => majorsFlagsCheck p f0 fe Ms
    | none => do
      if p.isProp && (match M.ctors with | [c] => c.2 == 0 | _ => false) then
        fail (.invalid "inductive block  nests , a proposition with one constructor without \
          fields; its K-like reduction cannot be kept inside the block")
      else if f0.isImpredicative then
        match ← fe.findTable? M.ind with
        | some _ => fail (.invalid "inductive block  is impredicative (isImpredicative) and \
            nests , which has projections; an impredicative type cannot have projections")
        | none => majorsFlagsCheck p f0 fe Ms
      else majorsFlagsCheck p f0 fe Ms

def blockFlagsCheck (p : BlockShape) (isRec : Bool) (Ms : List TargetMajor) (fe : EnvV) :
    AM σ Unit :=
  match p.flags with
  | none => pure ()
  | some fl => do
    let f0 := fl.headD default
    if fl.length != p.k then
      fail (.internal "inductive block : flags for  of  types")
    else if !(fl.all fun f => f.isImpredicative == f0.isImpredicative &&
        f.hasLargeElim == f0.hasLargeElim) then
      fail (.invalid "inductive block : its types disagree on isImpredicative or hasLargeElim")
    else if f0.isImpredicative && !p.isProp then
      fail (.invalid "inductive block  is declared impredicative (isImpredicative), but its \
        type is not a proposition")
    else if f0.hasLargeElim != p.large then
      fail (.invalid "inductive block : hasLargeElim is , but its recursors eliminate ")
    else if !(← largeElimFlagOk p f0) then
      fail (.invalid "inductive block  is declared with a large eliminator (hasLargeElim), but \
        it may be a proposition and is not a single type with no constructor, or with one \
        constructor that has eta or K-like reduction")
    else do
      membersFlagsCheck p isRec 0 p.members fl
      majorsFlagsCheck p f0 fe Ms

end ConLecheX86.Model.Ind
