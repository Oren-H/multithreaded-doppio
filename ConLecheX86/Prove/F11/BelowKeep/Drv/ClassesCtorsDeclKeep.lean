import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.Arms
import ConLecheX86.Prove.F11.BelowKeep.ArmsAxioms
import ConLecheX86.Prove.F11.BelowKeep.Base
import ConLecheX86.Prove.F11.BelowKeep.Blk.InstallDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.BlockDelta
import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
import ConLecheX86.Prove.F11.BelowKeep.ClassWalk
import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.Prove.F11.BelowKeep.Defeq
import ConLecheX86.Prove.F11.BelowKeep.Drv.CheckBlockDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.EnvDecOK
import ConLecheX86.Prove.F11.BelowKeep.IndRoute
import ConLecheX86.Prove.F11.BelowKeep.IndRoute2
import ConLecheX86.Prove.F11.BelowKeep.Infer
import ConLecheX86.Prove.F11.BelowKeep.Iota
import ConLecheX86.Prove.F11.BelowKeep.IotaRead
import ConLecheX86.Prove.F11.BelowKeep.Levels
import ConLecheX86.Prove.F11.BelowKeep.M3a
import ConLecheX86.Prove.F11.BelowKeep.M3aShared
import ConLecheX86.Prove.F11.BelowKeep.M3c
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Tier
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Walk
import ConLecheX86.Prove.F11.BelowKeep.NestAnch
import ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
import ConLecheX86.Prove.F11.BelowKeep.NestLiveC
import ConLecheX86.Prove.F11.BelowKeep.NestLiveClosed
import ConLecheX86.Prove.F11.BelowKeep.NestLivePos
import ConLecheX86.Prove.F11.BelowKeep.NestWalk
import ConLecheX86.Prove.F11.BelowKeep.PosWalk
import ConLecheX86.Prove.F11.BelowKeep.PropPW
import ConLecheX86.Prove.F11.BelowKeep.QuotAt
import ConLecheX86.Prove.F11.BelowKeep.QuotAtJoin
import ConLecheX86.Prove.F11.BelowKeep.QuotAtWalk
import ConLecheX86.Prove.F11.BelowKeep.Replace
import ConLecheX86.Prove.F11.BelowKeep.Shared
import ConLecheX86.Prove.F11.BelowKeep.Tier
import ConLecheX86.Prove.F11.BelowKeep.WhnfCore
import ConLecheX86.Prove.F11.BelowKeep.Drv.PrefixBindersDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepCC
open ConLecheX86.Prove.F11.BelowKeep.ArmsKeep
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.Blk.InstKeep
open ConLecheX86.Prove.F11.BelowKeep.IndRoute
open ConLecheX86.Prove.F11.BelowKeep.Bodies
open ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
open ConLecheX86.Prove.F11.BelowKeep.ClassWalk
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Defeq
open ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.Iota
open ConLecheX86.Prove.F11.BelowKeep.IotaRead
open ConLecheX86.Prove.F11.BelowKeep.Levels
open ConLecheX86.Prove.F11.BelowKeep.M3a
open ConLecheX86.Prove.F11.BelowKeep.M3aShared
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.NatPinsX
open ConLecheX86.Prove.F11.BelowKeep.NestAnch
open ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
open ConLecheX86.Prove.F11.BelowKeep.NestLiveC
open ConLecheX86.Prove.F11.BelowKeep.NestWalk
open ConLecheX86.Prove.F11.BelowKeep.PosWalk
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.QuotAtX
open ConLecheX86.Prove.F11.BelowKeep.PinnedX
open ConLecheX86.Prove.F11.BelowKeep.Replace
open ConLecheX86.Prove.F11.BelowKeep.Shared
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.Drv.DeclKeepShared ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPB

variable (T : TierI)

/-! ## New walks: the erasure -/

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Replace.dkx_internLetEE)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.Replace.dkx_internProjE)

/-- `eraseFVarTys`' map: a variable `i` becomes `fvar i (Sort 0)`, three interns. -/
theorem dkx_fvMapAt_erase (i : Nat) : DKX (@fvMapAt RState T.I .erase i) := by
  unfold fvMapAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvMapAt_erase)

theorem dkx_replaceFVarsGo_erase : ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
    DKX (@replaceFVarsGo RState T.I .erase memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold replaceFVarsGo; dkY
  | succ n ih => intro memo h; unfold replaceFVarsGo; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_replaceFVarsGo_erase)

theorem dkx_eraseFVarTys (e : Handle) : DKX (@eraseFVarTys RState T.I e) := by
  unfold eraseFVarTys replaceFVars; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_eraseFVarTys)

/-! ## Node agreement (K.53′) -/

scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IndRoute.dkx_targetClassMatch)

theorem dkx_targetK53 (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (Mc : TargetMajor) (tele : List Handle) (majDom f : Handle) :
    DKX (@targetK53 RState T.I mode fe p formerTys Mc tele majDom f) := by
  unfold targetK53; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetK53)

theorem dkx_classLeafAt (m : TargetMajor) (leaf : Handle) : DKX (@classLeafAt RState T.I m leaf) := by
  unfold classLeafAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classLeafAt)

theorem dkx_classNodesAgree (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (mc : TargetMajor) (tele : List Handle) (leaf : Handle) (fvs : List Handle)
    (i : Nat) : ∀ es : List NestCtorNf, DKX (@classNodesAgree RState T.I mode fe p formerTys mc tele leaf fvs i es) := by
  intro es
  induction es with
  | nil => unfold classNodesAgree; dkY
  | cons e es ih => unfold classNodesAgree; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classNodesAgree)

theorem dkx_classFieldsAgree (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (ms : List TargetMajor) (fvs : List Handle) (es : List NestCtorNf) :
    ∀ (ks : List ClassField) (i : Nat), DKX (@classFieldsAgree RState T.I mode fe p formerTys ms fvs es i ks) := by
  intro ks
  induction ks with
  | nil => intro i; unfold classFieldsAgree; dkY
  | cons k ks ih =>
    intro i
    cases k with
    | ordinary => unfold classFieldsAgree; dkY
    | recursive t tele => unfold classFieldsAgree; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classFieldsAgree)

/-! ## One constructor, a class, every class -/

/-- `classMinorSlot` reads no store (its `[IndCtx]` is not among its arguments): a pure filter, then a match. -/
theorem dkx_classMinorSlot (rd : ClassRead) (c : Nat) (C : Handle) : DKX (@classMinorSlot RState rd c C) := by
  unfold classMinorSlot; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classMinorSlot)

theorem dkx_classFieldsOf (p : BlockShape) (ihs : List (Nat × Nat)) :
    ∀ (fs : List Handle) (i : Nat), DKX (@classFieldsOf RState T.I p ihs i fs) := by
  intro fs
  induction fs with
  | nil => intro i; unfold classFieldsOf; dkY
  | cons f fs ih => intro i; unfold classFieldsOf; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classFieldsOf)

theorem dkx_targetCtorAt (M : TargetMajor) (c : CValH) : DKX (@targetCtorAt RState T.I M c) := by
  unfold targetCtorAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetCtorAt)

theorem dkx_classCtorOf (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (rd : ClassRead) (ms : List TargetMajor) (c : Nat) (ctor : CValH × Nat) :
    DKX (@classCtorOf RState T.I mode fe p formerTys rd ms c ctor) := by
  unfold classCtorOf; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classCtorOf)

theorem dkx_classCtorsOf (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (rd : ClassRead) (ms : List TargetMajor) (c : Nat) :
    ∀ cs : List (CValH × Nat), DKX (@classCtorsOf RState T.I mode fe p formerTys rd ms c cs) := by
  intro cs
  induction cs with
  | nil => unfold classCtorsOf; dkY
  | cons x cs ih => unfold classCtorsOf; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classCtorsOf)

theorem dkx_classesCtors (hT : KeepsExtTop T) :
    ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
      (rd : ClassRead) (ms : List TargetMajor) (c : Nat) (rest : List TargetMajor),
      DKX (@classesCtors RState T.I mode fe p formerTys rd ms c rest) := by
  intro mode fe p formerTys rd ms c rest
  induction rest generalizing c with
  | nil => unfold classesCtors; dkY
  | cons m rest ih => unfold classesCtors; dkY

/-- **The row's clause in the shape a caller reads it**: an accepting run of `classesCtors` leaves the
declaration words and the literal flags as it found them. -/
theorem classes_ctors_decl (hT : KeepsExtTop T) {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {formerTys : List Handle} {rd : ClassRead} {ms : List TargetMajor} {c : Nat} {rest : List TargetMajor}
    {σ σ' : RState} {v : List (List ClassCtor)}
    (h : @classesCtors RState T.I mode fe p formerTys rd ms c rest σ = .ok (v, σ')) :
    ExtTop σ.store σ'.store :=
  dkx_classesCtors T hT mode fe p formerTys rd ms c rest σ v σ' h

end ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepCC
