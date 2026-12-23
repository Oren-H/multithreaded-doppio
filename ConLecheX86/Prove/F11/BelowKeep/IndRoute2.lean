import ConLecheX86.Prove.F11.BelowKeep.IndRoute
import ConLecheX86.Prove.F11.BelowKeep.ClassWalk
import ConLecheX86.Prove.F11.BelowKeep.Drv.CheckBlockDeclKeep
import ConLecheX86.Prove.F11.Blk.InstallIBBumpCaps
import ConLecheX86.Prove.F11.Blk.IndDeclModel
import ConLecheX86.M4b.BlockInstall
import ConLecheX86.M4b.GenRec

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop)
open scoped ConLecheX86.Prove.F11.BelowKeep.Shared
open scoped ConLecheX86.Prove.F11.BelowKeep.Replace
open scoped ConLecheX86.Prove.F11.BelowKeep.NestWalk
open scoped ConLecheX86.Prove.F11.BelowKeep.ClassWalk

namespace ConLecheX86.Prove.F11.BelowKeep.IndRoute

variable (T : TierI)

/-! ## Readers: the caps and the formers leave the state alone -/

theorem dkx_of_stateEq {α : Type} {c : AM RState α}
    (h : ∀ (s s' : RState) (v : α), c s = .ok (v, s') → s' = s) : DKX c := by
  intro σ v σ' hr
  rw [h σ σ' v hr]

theorem dkx_blockCapsAt (p : BlockShape) (mi : Nat) (isRec : Bool) :
    DKX (@blockCapsAt RState T.I p mi isRec) :=
  dkx_of_stateEq (fun _ _ _ h => Blk.IIns.blockCapsAt_state_eq_tier T h)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockCapsAt)

theorem dkx_blockFormers (p : BlockShape) (isRec : Bool) : DKX (@blockFormers RState T.I p isRec) :=
  dkx_of_stateEq (fun _ _ _ h => (@Blk.blockFormers_state RState T.I (Blk.IIns.tierStLaws T) p isRec _ _ _ h).1)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockFormers)

local macro_rules | `(tactic| dkY_known) => `(tactic| apply Drv.DeclKeep.dkx_blockIsRec)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_bumpLGenN)

/-! ## Stage 1: `checkBlockInds` -/

theorem dkx_checkSumTele (n : Nat) (cv : CValH) : DKX (@checkSumTele RState T.I n cv) := by
  unfold checkSumTele; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkSumTele)

theorem dkx_checkBlockTele (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat)
    (ms : MemberShape) : DKX (@checkBlockTele RState T.I mode fe nP ms) := by
  unfold checkBlockTele; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkBlockTele)

theorem dkx_checkBlockTeles (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) :
    ∀ ms : List MemberShape, DKX (@checkBlockTeles RState T.I mode fe nP ms) := by
  intro ms
  induction ms with
  | nil => unfold checkBlockTeles; dkY
  | cons m rest ih => unfold checkBlockTeles; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkBlockTeles)

theorem dkx_checkBlockDomsAt (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (off : Nat)
    (fvs doms : List Handle) : ∀ j : Nat, DKX (@checkBlockDomsAt RState T.I mode fe off fvs doms j) := by
  intro j
  induction j with
  | zero => unfold checkBlockDomsAt; dkY
  | succ j ih => unfold checkBlockDomsAt; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkBlockDomsAt)

theorem dkx_checkBlockAgree (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat)
    (cvTa₀ : CValH) (s₀ : Handle) :
    ∀ cvs : List (CValH × Handle), DKX (@checkBlockAgree RState T.I mode fe nP cvTa₀ s₀ cvs) := by
  intro cvs
  induction cvs with
  | nil => unfold checkBlockAgree; dkY
  | cons c rest ih => unfold checkBlockAgree; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkBlockAgree)

theorem dkx_withSort (p : BlockShape) (s : Handle) : DKX (@BlockShape.withSort RState T.I p s) := by
  unfold BlockShape.withSort; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_withSort)

/-- **The single generation bump leaves the store alone**. -/
theorem dkx_bumpLGen : DKX (@bumpLGen RState T.I) := by
  intro s v s' h
  have he : (((), T.I.bumpGen s) : Unit × RState) = (v, s') := Except.ok.inj h
  have hs : T.I.bumpGen s = s' := congrArg Prod.snd he
  have hst : s'.store = s.store := by rw [← hs, T.bumpGen_eq]
  rw [hst]
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_bumpLGen)

theorem dkx_consBlockInds (p₁ : BlockShape) (isRec : Bool) :
    ∀ (cvs : List CValH) (i : Nat) (fe : EnvV), DKX (@consBlockInds RState T.I p₁ isRec cvs i fe) := by
  intro cvs
  induction cvs with
  | nil => intro i fe; unfold consBlockInds; dkY
  | cons c rest ih => intro i fe; unfold consBlockInds; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_consBlockInds)

/-- **Stage 1 of a block extends the store and keeps every node below the old top**, given the tier law. -/
theorem dkx_checkBlockInds (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) :
    ∀ (fe : EnvV) (p : BlockShape) (isRec : Bool), DKX (@checkBlockInds RState T.I mode fe p isRec) := by
  intro fe p isRec
  unfold checkBlockInds; dkY

/-! ## `classesNfs` (`DgenDeclKeepB`'s path) -/

theorem dkx_targetAbsGo (names : List Handle) (lvls : Handle) (holes : List Handle) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DKX (@targetAbsGo RState T.I names lvls holes memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; rw [@targetAbsGo.eq_def RState T.I]; dkY
  | succ n ih => intro memo h; rw [@targetAbsGo.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetAbsGo)

theorem dkx_targetAbs (names : List Handle) (lvls : Handle) (holes : List Handle) (e : Handle) :
    DKX (@targetAbs RState T.I names lvls holes e) := by
  unfold targetAbs; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetAbs)

theorem dkx_targetHoles : ∀ (tys : List Handle) (base : Nat), DKX (@targetHoles RState T.I tys base) := by
  intro tys
  induction tys with
  | nil => intro base; rw [@targetHoles.eq_def RState T.I]; dkY
  | cons ty tys ih => intro base; rw [@targetHoles.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetHoles)

theorem dkx_targetParamsDefEq (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat)
    (names : List Handle) (lvls : Handle) (holes pfvs : List Handle) : ∀ (as bs : List Handle),
      DKX (@targetParamsDefEq RState T.I mode fe d names lvls holes pfvs as bs) := by
  intro as
  induction as with
  | nil => intro bs; cases bs <;> (rw [@targetParamsDefEq.eq_def RState T.I]; dkY)
  | cons a as ih => intro bs; cases bs <;> (rw [@targetParamsDefEq.eq_def RState T.I]; dkY)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetParamsDefEq)

theorem dkx_targetClassMatch (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys pfvs : List Handle) (us : Handle) (ds : List Handle) (lvls : Handle) (eds : List Handle) :
    DKX (@targetClassMatch RState T.I mode fe p formerTys pfvs us ds lvls eds) := by
  unfold targetClassMatch; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetClassMatch)

theorem dkx_targetMajorNfs (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys pfvs : List Handle) (us : Handle) (ds : List Handle) (ctors : List (CValH × Nat)) :
    ∀ (es : List NestCtorNf), DKX (@targetMajorNfs RState T.I mode fe p formerTys pfvs us ds ctors es) := by
  intro es
  induction es with
  | nil => rw [@targetMajorNfs.eq_def RState T.I]; dkY
  | cons e es ih => rw [@targetMajorNfs.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_targetMajorNfs)

theorem dkx_classesNfs (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (formerTys : List Handle) (tbl : List NestCtorNf) :
    ∀ (ms : List TargetMajor), DKX (@classesNfs RState T.I mode fe p formerTys tbl ms) := by
  intro ms
  induction ms with
  | nil => rw [@classesNfs.eq_def RState T.I]; dkY
  | cons m ms ih => rw [@classesNfs.eq_def RState T.I]; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_classesNfs)

/-! ## `genRecCheck`, its four `Drv` callees as hypotheses -/

theorem dkx_flushCaches : DKX (@flushCaches RState) := by
  unfold flushCaches; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_flushCaches)

theorem dkx_structElimLevel (elim : Handle) (large : Bool) :
    DKX (@structElimLevel RState T.I elim large) := by
  unfold structElimLevel; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structElimLevel)

/-- **The general recursor check extends the store and keeps every node below the old top**, given the tier
law and its four `Drv` callees. -/
theorem dkx_genRecCheck (hT : KeepsExtTop T)
    (h_ctors : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
        (rd : ClassRead) (ms : List TargetMajor) (c : Nat) (rest : List TargetMajor),
        DKX (@classesCtors RState T.I mode fe p formerTys rd ms c rest))
    (h_pre : ∀ (g : ClassGen), DKX (@ClassGen.prefixBinders RState T.I g))
    (h_rtys : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat)
        (rcs : List RecShape) (cvs : List CValH) (cs : List Nat),
        DKX (@classRecTysOk RState T.I mode fe g k rcs cvs cs))
    (h_rules : ∀ (mode : ConLeche.CheckMode) (feR : EnvV) (pushed : List Handle) (g : ClassGen)
        (recCls : List Nat) (cvGs cvs : List CValH) (cs : List Nat),
        DKX (@classRecsRulesOk RState T.I mode feR pushed g recCls cvGs cvs cs))
    (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nestedBit : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) :
    DKX (@genRecCheck RState T.I mode fe p nestedBit params tbl rd ms block) := by
  have h_pins := dkx_targetRecPins T
  have h_stream := dkx_classStreamRecs T hT
  have h_large := dkx_blockLargeElimAllowed T
  have h_fty := dkx_classFormerTy T hT
  have h_nfs := dkx_classesNfs T hT
  unfold genRecCheck
  dkY

end ConLecheX86.Prove.F11.BelowKeep.IndRoute
