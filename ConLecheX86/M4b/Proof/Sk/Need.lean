-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M4b.Link

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

/-! ## Part 1: need proper -/

def rawTableV (fe : EnvV) (T : Handle) : Option ProjTableH :=
  fe.base.tables.toList.reverse.find? (·.structName == T)

def ExprOps.InstLVec (st : Store) (vs : Array Handle) (ws : List Expr) : Prop :=
  vs.toList.mapM st.decodeE = some ws.reverse

def denoteNL (st : Store) : List Handle → List Name → Prop
  | [], [] => True
  | h :: hs, x :: xs => st.decodeN h = some x ∧ denoteNL st hs xs
  | _, _ => False

def TablesStored (env : Env) : Prop :=
  ∀ pt ∈ env.tables, (env.find? pt.structName).isSome = true

structure IProjTableOK (t : ProjTableH) : Prop where
  bodies : t.bodies.size = t.numFields

def TblGate (_fe : EnvV) : Prop := True

def FlagsOK (_fe : EnvV) : Prop := True

section Spec

variable {σ : Type} [IndCtx σ] [IndLaw σ]

structure IFEnvOK (env : Env) (fe : EnvV) (s : σ) : Prop where
  view : EnvOKV (IndCtx.store s) fe env
  kok : ∃ (P env₀ : Env) (fe₀ : EnvV), KOK P env₀ fe₀ s ∧ fe₀.base = fe.base

structure FoldOK (P env : Env) (fe : EnvV) (s : σ) : Prop where
  check : CheckOK P env fe s
  envWF : EnvWF env
  gate : TblGate fe

end Spec

/-- con-ron `exprTag`: a term's tag, the model's `ETag` (con-ron's tags are
`UInt32` constants of the same ten kinds; both literal kinds are `ETag.lit`, as the model's `tagOf`). -/
def exprTag : Expr → ETag
  | .bvar _ => ETag.bvar
  | .fvar _ _ => ETag.fvar
  | .sort _ => ETag.sort
  | .const _ _ => ETag.const
  | .app _ _ => ETag.app
  | .lam _ _ => ETag.lam
  | .forallE _ _ => ETag.forallE
  | .letE _ _ _ => ETag.letE
  | .lit _ => ETag.lit
  | .proj _ _ _ => ETag.proj

/-- con-ron `exprFn`: the function of an application. -/
def exprFn : Expr → Expr | .app f _ => f | e => e
/-- con-ron `exprArg`: the argument of an application. -/
def exprArg : Expr → Expr | .app _ a => a | e => e
/-- con-ron `exprConstName`: the name of a constant. -/
def exprConstName : Expr → ConLeche.Name | .const n _ => n | _ => .anonymous
/-- con-ron `exprConstLevels`: the universe arguments of a constant. -/
def exprConstLevels : Expr → List Level | .const _ us => us | _ => []
/-- con-ron `exprSort`: the level of a sort. -/
def exprSort : Expr → Level | .sort u => u | _ => .zero
/-- con-ron `exprBinderType`: the binder type of a `lam`/`forallE`/`letE`. -/
def exprBinderType : Expr → Expr
  | .lam t _ => t | .forallE t _ => t | .letE t _ _ => t | e => e
/-- con-ron `exprBody`: the body of a `lam`/`forallE`/`letE`. -/
def exprBody : Expr → Expr
  | .lam _ b => b | .forallE _ b => b | .letE _ _ b => b | e => e
/-- con-ron `exprLetVal`: the value of a `letE`. -/
def exprLetVal : Expr → Expr | .letE _ v _ => v | e => e
/-- con-ron `exprProjName`: the structure name of a projection. -/
def exprProjName : Expr → ConLeche.Name | .proj n _ _ => n | _ => .anonymous
/-- con-ron `exprProjIdx`: the field index of a projection. -/
def exprProjIdx : Expr → Nat | .proj _ i _ => i | _ => 0
/-- con-ron `exprProjStruct`: the projected structure. -/
def exprProjStruct : Expr → Expr | .proj _ _ s => s | e => e

/-- con-ron `PairAns`: a `Bool` answer about two optional subjects, as a
predicate on their denotations. -/
def PairAns (P : Expr → Expr → Bool → Prop) : Option Expr → Option Expr → Bool → Prop
  | some x, some y, r => P x y r
  | _, _, _ => True

/-- con-ron `RelE`: `r` in `st'` denotes `f` of what `c` denotes in `st`. -/
def RelE (f : Expr → Expr) (st : Store) (c : Handle) (st' : Store) (r : Handle) : Prop :=
  ∀ e, st.decodeE c = some e → st'.decodeE r = some (f e)

/-- con-ron `RelV`: the answer relation at a representation-free result. -/
def RelV {α : Type} (f : Expr → α) (st : Store) (c : Handle) (x : α) : Prop :=
  ∀ e, st.decodeE c = some e → x = f e

/-- con-ron `IFEnvOKS env fe st`: `IFEnvOK` at every state whose
store is `st`. On the model the view's spec reads the store only, so it is M4a's `EnvOKV st fe env` (the
`view` field of `IFEnvOK`; its `kok` field is about a state, not a store). -/
def IFEnvOKS (env : Env) (fe : EnvV) (st : Store) : Prop :=
  EnvOKV st fe env

def denoteCtors (st : Store) : List (CValH × Nat) → Option (List (ConstantVal × Nat))
  | [] => some []
  | (cv, n) :: cs =>
    match Store.decCV st cv, denoteCtors st cs with
    | some c, some rest => some ((c, n) :: rest)
    | _, _ => none

/-- con-ron `denoteCtors3`: `blockSplitCtors`' constructor list
denotes. -/
def denoteCtors3 (st : Store) : List (CValH × Nat × Nat) → Option (List (ConstantVal × Nat × Nat))
  | [] => some []
  | (cv, a, b) :: cs =>
    match Store.decCV st cv, denoteCtors3 st cs with
    | some c, some rest => some ((c, a, b) :: rest)
    | _, _ => none

/-- con-ron `ListRel`: a relation lifted pointwise to two lists of
the same length. -/
def ListRel {β γ : Type} (R : Store → β → γ → Prop) (st : Store) : List β → List γ → Prop
  | [], [] => True
  | b :: bs, c :: cs => R st b c ∧ ListRel R st bs cs
  | _, _ => False

/-- con-ron `denoteOpen`: the denotation of an opener's answer:
`none` is `none`, a `some` denotes when its free variables and its residual do. -/
def denoteOpen (st : Store) : Option (List Handle × Handle) → Option (Option (List Expr × Expr))
  | none => some none
  | some (fvs, e) =>
    (denoteEList st fvs).bind fun xs => (Store.decodeE st e).map fun x => some (xs, x)

/-- con-ron `denoteRaw`: the denotation of the raw opener's
answer (the substitution is a push-order vector, so its list is reversed). -/
def denoteRaw (st : Store) :
    Option (List Handle × Array Handle × Handle) → Option (Option (List Expr × List Expr × Expr))
  | none => some none
  | some (fvs, acc, e) =>
    (denoteEList st fvs).bind fun xs =>
      (denoteEList st acc.toList).bind fun ws =>
        (Store.decodeE st e).map fun x => some (xs, ws.reverse, x)

/-! ## Part 1, continued: `IndSpec` -/

section Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ]

structure IndSpec (σ : Type) [IndCtx σ] [IndLaw σ] : Prop where
  run : ∀ {env : Env} {fe fe' : EnvV} {s s' : σ}
      {block : List CInfoH} {b : List ConstantInfo} {nP : Nat}
      {pinsP : List NatOpPinSet},
    FoldOK env env fe s → denoteCIList (IndCtx.store s) block = some b →
    Ind.checkIndRoute fe block nP s = .ok (fe', s') →
    StateOK s' ∧ (IndCtx.store s).Ext (IndCtx.store s') ∧
      ∃ env',
        ConLeche.checkDeclKind (ConLeche.pureOps .verified) pinsP env (.indDecl b nP)
          = .ok env'

end Ind

end ConLecheX86.Link.Ind
