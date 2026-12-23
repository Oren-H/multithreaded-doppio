-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4b.GenRec
public import ConLecheX86.M4b.StreamRecs
public import ConLecheX86.M4b.Install
public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model.Ind

open ConLecheX86.Model

variable {σ : Type} [IndCtx σ]

open ConLeche

structure BlockPass where
  env1 : EnvV
  p : BlockShape
  kinds : List (List (List NestFieldKind))
  params : List Handle
  rd : ClassRead
  cls : List TargetMajor
  tbl : List NestCtorNf

def checkBlockPass (mode : CheckMode) (fe : EnvV) (p₀ : BlockShape) (isRec : Bool) :
    AM σ BlockPass := do
  let (fe₁, p₁) ← checkBlockInds mode fe p₀ isRec
  flushCaches
  checkBlockCtors mode fe₁ fe₁ p₁ p₁.members
  let (ctx, holes) ← blockNestCtx p₁
  let (rd, ms) ← checkBlockClasses mode fe₁ p₁ ctx.params
  let (outs, pos) ← checkBlockPositivity mode fe₁ p₁
  let seeds ← classSeeds ctx holes ms
  let ns ← nestSeeds mode fe₁ ctx seeds pos
  pure { env1 := fe₁, p := p₁, kinds := nestOutKinds outs, params := ctx.params,
         rd := rd, cls := ms, tbl := ns.ctorNfs.toList }

def checkBlockRec (mode : CheckMode) (fe : EnvV) (p : BlockShape) (nested : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead)
    (ms : List TargetMajor) (block : List CInfoH) :
    AM σ (EnvV × List (CValH × TargetMajor × List Handle)) :=
  genRecCheck mode fe p nested params tbl rd ms block

def consBlockRecsTemp :
    List CInfoH → EnvV → List (Handle × Option CInfoH) →
      EnvV × List (Handle × Option CInfoH)
  | [], fe, prevs => (fe, prevs)
  | ci :: rest, fe, prevs =>
    let prev : Option CInfoH := none
    consBlockRecsTemp rest (fe.push ci) (prevs ++ [(ci.name, prev)])

def consBlockRecsBareTemp (p : BlockShape) :
    Nat → List (CValH × TargetMajor × List Handle) → EnvV →
      List (Handle × Option CInfoH) → EnvV × List (Handle × Option CInfoH)
  | _, [], fe, prevs => (fe, prevs)
  | m, (cv, _, _) :: rest, fe, prevs =>
    let prev : Option CInfoH := none
    consBlockRecsBareTemp p (m + 1) rest
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []))
      (prevs ++ [(cv.name, prev)])

def checkBlockBound (mode : CheckMode) (fe : EnvV) (p : BlockShape) : AM σ Unit :=
  if p.boundedProp then checkBlockCtors mode fe fe { p with isProp := false } p.members
  else pure ()

def checkBlockTables (fe : EnvV) : List ProjTableH → AM σ Unit
  | [] => pure ()
  | t :: rest => do
    checkStructProjTable t fe
    checkBlockTables fe rest

def checkBlockFlags (q : BlockPass) : AM σ Unit :=
  match q.p.flags with
  | none => pure ()
  | some _ => do
    let isRec ← blockIsRec q.p
    blockFlagsCheck q.p isRec q.cls q.env1

def checkBlockTail (mode : CheckMode) (block : List CInfoH) (q : BlockPass)
    (Q : List ProjTableH) : AM σ EnvV := do
  let p := q.p
  checkBlockFlags q
  checkBlockBound mode q.env1 p
  checkBlockIdxSorts mode q.env1 p p.members
  let fe₂ := consBlockCtors p.nP p.ctorGroups q.env1
  bumpLGenN (p.ctorGroups.foldl (fun n g => n + g.2.length) 0)
  flushCaches
  let nested := blockNestedBit p q.kinds
  let (fe₂b, out) ← checkBlockRec mode fe₂ p nested q.params q.tbl q.rd q.cls block
  streamKCheck p p.recs out
  let (feB, prevs) := consBlockRecsBareTemp p 0 out fe₂b []
  bumpLGenN prevs.length
  flushCaches
  let _ ← (if p.noRules then streamRecsCheck mode feB p.recs (ruleOutAll out)
    else streamRecsCheck mode feB p.recs out)
  let fe₃ := (prevs.foldr (fun (n, prev) acc => acc.popTemp n prev) feB).setFlags fe₂b.natLit
    fe₂b.strLit
  bumpLGenN (if prevs.isEmpty then 0 else 1)
  flushCaches
  checkBlockTables fe₃ Q
  pure fe₃

/-! ## The block's check -/

def declinedAtDefinition : AM σ (List Handle) := do
  pure [← pinStringOfByteArray, ← pinListNil, ← pinListCons, ← pinBool, ← pinByteArrayMk, ← pinArrayMk,
    ← pinUInt8OfNat]

def reduceMember (mode : CheckMode) (fe : EnvV) (ms : MemberShape) (nP : Nat) :
    AM σ MemberShape := do
  if ← formerDefHeaded ms.cvT then
    if (← declinedAtDefinition).contains ms.cvT.name then
      fail (.notImplemented "this family stored at a definition")
    else do
      checkConstantVal mode fe ms.cvT false false false
      let cvR ← reducedFormer mode fe ms.cvT (nP + ms.nIdx)
      unless ← isDefEqCore mode fe checkFuel 0 ms.cvT.type cvR.type do
        fail (.invalid "direct sum: a type former's declared type and its reduct differ")
      pure { ms with cvT := cvR }
  else pure ms

def reduceMembers (mode : CheckMode) (fe : EnvV) (nP : Nat) :
    List MemberShape → AM σ (List MemberShape)
  | [] => pure []
  | ms :: rest => do
    flushCaches
    let ms' ← reduceMember mode fe ms nP
    let rest' ← reduceMembers mode fe nP rest
    pure (ms' :: rest')

def checkBlockDelta (mode : CheckMode) (fe : EnvV) (block : List CInfoH)
    (p₀ : BlockShape) : AM σ (List CInfoH × List ProjTableH) := do
  let ctorNames := p₀.allCtors.map (·.1.name)
  if !nameNodup ctorNames || !nameNodup p₀.memberNames then
    fail (.invalid "direct rec: duplicate constructor")
  else do
    let bt ← pinBoolTrue
    let bf ← pinBoolFalse
    if p₀.memberNames.contains bt || p₀.memberNames.contains bf then
      fail (.invalid "direct rec: a family at a `Bool` constructor's name")
    else do
      let ms ← reduceMembers mode fe p₀.nP p₀.members
      flushCaches
      let isRec ← blockIsRec p₀
      let q ← checkBlockPass mode fe { p₀ with members := ms } isRec
      let Q ← unwrapOr (← blockTables p₀ p₀.projMembers)
        (.internal "direct structure: projection bodies")
      let fe₃ ← checkBlockTail mode block q Q
      bumpLGenN (if fe.ovl.length < fe₃.ovl.length then 1 else 0)
      pure (← blockConstants p₀, Q)

def checkBlock (mode : CheckMode) (fe : EnvV) (block : List CInfoH)
    (p₀ : BlockShape) : AM σ EnvV := do
  let (cs, Q) ← checkBlockDelta mode fe block p₀
  pure (fe.pushDelta cs Q)

end ConLecheX86.Model.Ind
