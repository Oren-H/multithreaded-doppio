import ConLecheX86.Prove.F11.ExtKeep.NestWalk
import ConLecheX86.Prove.F11.ExtKeep.Replace
import ConLecheX86.F2.Prove.F11.ExtKeep.Replace
import ConLecheX86.Prove.F11.ExtKeep.M3c
import ConLecheX86.F2.Prove.F11.ExtKeep.M3c
import ConLecheX86.M4b.Positivity
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Replace
namespace ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
open_if_ns ConLecheX86.Prove.F11.ExtKeep.NestWalk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.ExtKeep

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.ExtKeep.DKA
open ConLecheX86.Prove.F11.ExtKeep.Shared
open ConLecheX86.Prove.F11.ExtKeep.Replace

variable (T : TierI)

/-! ## Combinators of `List` in the monad -/

/-! ## The leaves -/

theorem dkx_abstract1Fast (fuel : Nat) (e : Handle) (d k : Nat) :
    DKX (@abstract1FastF2 RState T.I fuel e d k) :=
  DKA.dkx_storeW T _ fun _ _ _ hr => ConLecheX86.F2.Prove.F11.ExtKeep.M3c.abs1W_decl hr
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_abstract1Fast)

theorem dkx_depthGo : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle),
    DKX (@depthGo RState T.I memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold depthGo; dkY
  | succ fuel ih => intro memo h; unfold depthGo; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_depthGo)

theorem dkx_depth (e : Handle) : DKX (@depth RState T.I e) := by unfold depth; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_depth)

theorem dkx_whnfWalkFuel (e : Handle) : DKX (@whnfWalkFuel RState T.I e) := by unfold whnfWalkFuel; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_whnfWalkFuel)

theorem dkx_hasLooseBVarBGoSh : ∀ (fuel : Nat) (memo : Std.HashMap (Handle × Nat) Bool) (i : Nat) (h : Handle),
    DKX (@hasLooseBVarBGoSh RState T.I memo i fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo i h; unfold hasLooseBVarBGoSh; dkY
  | succ fuel ih => intro memo i h; unfold hasLooseBVarBGoSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_hasLooseBVarBGoSh)

theorem dkx_hasLooseBVarBFastSh (i : Nat) (e : Handle) : DKX (@hasLooseBVarBFastSh RState T.I i e) := by
  unfold hasLooseBVarBFastSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_hasLooseBVarBFastSh)

theorem dkx_structUsedLater (cty : Handle) (nP j : Nat) : DKX (@structUsedLater RState T.I cty nP j) := by
  unfold structUsedLater; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structUsedLater)

theorem dkx_pinQuot : DKX (@pinQuotF2 RState T.I) := by unfold pinQuotF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinQuot)

theorem dkx_checkSpineAt (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) :
    ∀ (as : List Handle) (t : Handle), DKX (@checkSpineAtF2 RState T.I mode fe d t as) := by
  intro as
  induction as with
  | nil => intro t; (first | rw [@checkSpineAtF2.eq_1 RState T.I] | rw [@checkSpineAtF2.eq_2 RState T.I] | rw [@checkSpineAtF2.eq_3 RState T.I] | rw [@checkSpineAtF2.eq_4 RState T.I] | rw [@checkSpineAtF2.eq_5 RState T.I] | rw [@checkSpineAtF2.eq_6 RState T.I] | rw [checkSpineAtF2]); dkY
  | cons a as ih => intro t; (first | rw [@checkSpineAtF2.eq_1 RState T.I] | rw [@checkSpineAtF2.eq_2 RState T.I] | rw [@checkSpineAtF2.eq_3 RState T.I] | rw [@checkSpineAtF2.eq_4 RState T.I] | rw [@checkSpineAtF2.eq_5 RState T.I] | rw [@checkSpineAtF2.eq_6 RState T.I] | rw [checkSpineAtF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkSpineAt)

theorem dkx_familyKeyCheck (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat)
    (c us : Handle) (ds : List Handle) : DKX (@familyKeyCheckF2 RState T.I mode fe d c us ds) := by
  unfold familyKeyCheckF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_familyKeyCheck)

theorem dkx_familyKeyChecks (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat)
    (us : Handle) (ds : List Handle) : ∀ cs : List Handle,
    DKX (@familyKeyChecksF2 RState T.I mode fe d us ds cs) := by
  intro cs
  induction cs with
  | nil => (first | rw [@familyKeyChecksF2.eq_1 RState T.I] | rw [@familyKeyChecksF2.eq_2 RState T.I] | rw [@familyKeyChecksF2.eq_3 RState T.I] | rw [@familyKeyChecksF2.eq_4 RState T.I] | rw [@familyKeyChecksF2.eq_5 RState T.I] | rw [@familyKeyChecksF2.eq_6 RState T.I] | rw [familyKeyChecksF2]); dkY
  | cons c cs ih => (first | rw [@familyKeyChecksF2.eq_1 RState T.I] | rw [@familyKeyChecksF2.eq_2 RState T.I] | rw [@familyKeyChecksF2.eq_3 RState T.I] | rw [@familyKeyChecksF2.eq_4 RState T.I] | rw [@familyKeyChecksF2.eq_5 RState T.I] | rw [@familyKeyChecksF2.eq_6 RState T.I] | rw [familyKeyChecksF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_familyKeyChecks)

theorem dkx_nestResHead (e : Handle) : DKX (@nestResHead RState T.I e) := by unfold nestResHead; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestResHead)

theorem dkx_nestCtorEntry (C : Handle) (ci : CInfoH) : DKX (@nestCtorEntry RState T.I C ci) := by
  unfold nestCtorEntry; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCtorEntry)

theorem dkx_nestContainer (fe : EnvV) (C : Handle) : DKX (@nestContainer RState T.I fe C) := by
  unfold nestContainer; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestContainer)

theorem dkx_nestGroupCtors (fe : EnvV) (nPc : Nat) :
    ∀ (cs : List Handle) (out : List (CValH × Nat)), DKX (@nestGroupCtors RState T.I fe nPc cs out) := by
  intro cs
  induction cs with
  | nil => intro out; unfold nestGroupCtors; dkY
  | cons c cs ih => intro out; unfold nestGroupCtors; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestGroupCtors)

theorem dkx_nestFrameSorts (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (sort : Handle)
    (hi : Nat) : ∀ (cs : List (CValH × Nat)) (os : List (List NestFieldKind × Handle)),
    DKX (@nestFrameSortsF2 RState T.I mode fe sort hi cs os) := by
  intro cs
  induction cs with
  | nil => intro os; unfold nestFrameSortsF2; dkY
  | cons c cs ih =>
    intro os
    cases os with
    | nil => unfold nestFrameSortsF2; dkY
    | cons o os => unfold nestFrameSortsF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestFrameSorts)

theorem dkx_nestBlockOf (fe : EnvV) (C : Handle) : DKX (@nestBlockOf RState T.I fe C) := by
  unfold nestBlockOf; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestBlockOf)

theorem dkx_nestFrameMates (fe : EnvV) (C : Handle) : DKX (@nestFrameMates RState T.I fe C) := by
  unfold nestFrameMates; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestFrameMates)

theorem dkx_nestWalkStack (ctx : NestCtx) (prog : List NestHole) (ds : List Handle) :
    DKX (@nestWalkStack RState T.I ctx prog ds) := by
  unfold nestWalkStack; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestWalkStack)

theorem dkx_nestInstType (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (hi : Nat) (key : NestKey) : DKX (@nestInstTypeF2 RState T.I mode fe ctx hi key) := by
  unfold nestInstTypeF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestInstType)

theorem dkx_nestGrowGroup (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (hi : Nat) (us : Handle) (ds : List Handle) :
    ∀ (cs : List Handle) (grp : List (Handle × Handle)),
    DKX (@nestGrowGroupF2 RState T.I mode fe ctx hi us ds cs grp) := by
  intro cs
  induction cs with
  | nil => intro grp; (first | rw [@nestGrowGroupF2.eq_1 RState T.I] | rw [@nestGrowGroupF2.eq_2 RState T.I] | rw [@nestGrowGroupF2.eq_3 RState T.I] | rw [@nestGrowGroupF2.eq_4 RState T.I] | rw [@nestGrowGroupF2.eq_5 RState T.I] | rw [@nestGrowGroupF2.eq_6 RState T.I] | rw [nestGrowGroupF2]); dkY
  | cons c cs ih => intro grp; (first | rw [@nestGrowGroupF2.eq_1 RState T.I] | rw [@nestGrowGroupF2.eq_2 RState T.I] | rw [@nestGrowGroupF2.eq_3 RState T.I] | rw [@nestGrowGroupF2.eq_4 RState T.I] | rw [@nestGrowGroupF2.eq_5 RState T.I] | rw [@nestGrowGroupF2.eq_6 RState T.I] | rw [nestGrowGroupF2]); dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestGrowGroup)

theorem dkx_nestPhs (n : Nat) : DKX (@nestPhsF2 RState T.I n) := by unfold nestPhsF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestPhs)

theorem dkx_nestCanonCrest (names : List Handle) (us : Handle) (n : Nat) (cty : Handle) :
    DKX (@nestCanonCrestF2 RState T.I names us n cty) := by unfold nestCanonCrestF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCanonCrest)

theorem dkx_nestCrest (names : List Handle) (us : Handle) (ds holes : List Handle) (cty : Handle) :
    DKX (@nestCrestF2 RState T.I names us ds holes cty) := by unfold nestCrestF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCrest)

theorem dkx_nestCtorNf (ctx : NestCtx) (prog : List NestHole) (us : Handle) (ds : List Handle) (cv : CValH)
    (closed : Handle) : DKX (@nestCtorNfF2 RState T.I ctx prog us ds cv closed) := by unfold nestCtorNfF2; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCtorNf)

/-! ## The walk's mutual block, at a fixed fuel from `nestPos` at that fuel -/

section Block

variable (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)

theorem dkx_nestFields_of (fuel : Nat)
    (hP : ∀ prog dep kb e ns, DKX (@nestPosF2 RState T.I mode fe ctx fuel prog dep kb e ns)) :
    ∀ (nF : Nat) (prog : List NestHole) (base j : Nat) (cur : Handle) (ns : NestState)
      (ks : List NestFieldKind) (nds : List Handle),
    DKX (@nestFieldsF2 RState T.I mode fe ctx fuel prog base nF j cur ns ks nds) := by
  intro nF
  induction nF with
  | zero => intro prog base j cur ns ks nds; unfold nestFieldsF2; dkY
  | succ nF ih => intro prog base j cur ns ks nds; unfold nestFieldsF2; dkY

include hT in
theorem dkx_nestCtors_of (root : Bool) (fuel : Nat)
    (hF : ∀ nF prog base j cur ns ks nds,
      DKX (@nestFieldsF2 RState T.I mode fe ctx fuel prog base nF j cur ns ks nds))
    (hFr : root = true → ∀ fuel' nF prog base j cur ns ks nds,
      DKX (@nestFieldsF2 RState T.I mode fe ctx fuel' prog base nF j cur ns ks nds)) :
    ∀ (cs : List (CValH × Nat)) (prog : List NestHole) (hi : Nat) (us : Handle) (ds names holes : List Handle)
      (ns : NestState) (outs : List (List NestFieldKind × Handle)),
    DKX (@nestCtorsF2 RState T.I mode fe ctx root fuel prog hi us ds names holes cs ns outs) := by
  intro cs
  induction cs with
  | nil => intro prog hi us ds names holes ns outs; unfold nestCtorsF2; dkY
  | cons c cs ih => intro prog hi us ds names holes ns outs; unfold nestCtorsF2; dkY

include hT in
theorem dkx_nestFrame_of (fuel : Nat)
    (hC : ∀ cs prog hi us ds names holes ns outs,
      DKX (@nestCtorsF2 RState T.I mode fe ctx false fuel prog hi us ds names holes cs ns outs)) :
    ∀ (prog : List NestHole) (hi : Nat) (us : Handle) (ds : List Handle) (nPc : Nat)
      (grp : List (Handle × Handle)) (ns : NestState),
    DKX (@nestFrameF2 RState T.I mode fe ctx fuel prog hi us ds nPc grp ns) := by
  intro prog hi us ds nPc grp ns
  unfold nestFrameF2; dkY

include hT in
theorem dkx_nestContNew_of (fuel : Nat)
    (hR : ∀ prog hi us ds nPc grp ns, DKX (@nestFrameF2 RState T.I mode fe ctx fuel prog hi us ds nPc grp ns)) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    DKX (@nestContNewF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) := by
  intro prog kb n us ds nPc cty ns
  unfold nestContNewF2; dkY

theorem dkx_nestContKey_of (fuel : Nat)
    (hN : ∀ prog kb n us ds nPc cty ns,
      DKX (@nestContNewF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns)) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    DKX (@nestContKeyF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) := by
  intro prog kb n us ds nPc cty ns
  unfold nestContKeyF2; dkY

include hT in
theorem dkx_nestCont_of (fuel : Nat)
    (hK : ∀ prog kb n us ds nPc cty ns,
      DKX (@nestContKeyF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns)) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (args : List Handle) (ns : NestState),
    DKX (@nestContF2 RState T.I mode fe ctx fuel prog kb n us args ns) := by
  intro prog kb n us args ns
  unfold nestContF2; dkY

/-! ## The block at every fuel -/

include hT in
/-- **`nestPos` keeps the declaration words**, at every fuel: the induction over the block's measure. -/
theorem dkx_nestPos : ∀ (fuel : Nat) (prog : List NestHole) (dep kb : Nat) (e : Handle) (ns : NestState),
    DKX (@nestPosF2 RState T.I mode fe ctx fuel prog dep kb e ns) := by
  intro fuel
  induction fuel with
  | zero => intro prog dep kb e ns; unfold nestPosF2; dkY
  | succ fuel ih =>
    have hF := dkx_nestFields_of T mode fe ctx fuel ih
    have hC := dkx_nestCtors_of T hT mode fe ctx false fuel hF (fun h => absurd h (by decide))
    have hR := dkx_nestFrame_of T hT mode fe ctx fuel hC
    have hN := dkx_nestContNew_of T hT mode fe ctx fuel hR
    have hK := dkx_nestContKey_of T mode fe ctx fuel hN
    have hO := dkx_nestCont_of T hT mode fe ctx fuel hK
    intro prog dep kb e ns
    unfold nestPosF2; dkY

include hT in
theorem dkx_nestFields : ∀ (fuel nF : Nat) (prog : List NestHole) (base j : Nat) (cur : Handle) (ns : NestState)
      (ks : List NestFieldKind) (nds : List Handle),
    DKX (@nestFieldsF2 RState T.I mode fe ctx fuel prog base nF j cur ns ks nds) :=
  fun fuel => dkx_nestFields_of T mode fe ctx fuel (dkx_nestPos T hT mode fe ctx fuel)

include hT in
/-- **`nestCtors` keeps the declaration words**, the root frame's (`root = true`, each constructor at its own
fuel) and a container frame's alike. -/
theorem dkx_nestCtors (root : Bool) (fuel : Nat) :
    ∀ (cs : List (CValH × Nat)) (prog : List NestHole) (hi : Nat) (us : Handle) (ds names holes : List Handle)
      (ns : NestState) (outs : List (List NestFieldKind × Handle)),
    DKX (@nestCtorsF2 RState T.I mode fe ctx root fuel prog hi us ds names holes cs ns outs) :=
  dkx_nestCtors_of T hT mode fe ctx root fuel
    (dkx_nestFields T hT mode fe ctx fuel) (fun _ fuel' => dkx_nestFields T hT mode fe ctx fuel')

include hT in
theorem dkx_nestFrame (fuel : Nat) :
    ∀ (prog : List NestHole) (hi : Nat) (us : Handle) (ds : List Handle) (nPc : Nat)
      (grp : List (Handle × Handle)) (ns : NestState),
    DKX (@nestFrameF2 RState T.I mode fe ctx fuel prog hi us ds nPc grp ns) :=
  dkx_nestFrame_of T hT mode fe ctx fuel (dkx_nestCtors T hT mode fe ctx false fuel)

include hT in
theorem dkx_nestContNew (fuel : Nat) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    DKX (@nestContNewF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) :=
  dkx_nestContNew_of T hT mode fe ctx fuel (dkx_nestFrame T hT mode fe ctx fuel)

include hT in
theorem dkx_nestContKey (fuel : Nat) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    DKX (@nestContKeyF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) :=
  dkx_nestContKey_of T mode fe ctx fuel (dkx_nestContNew T hT mode fe ctx fuel)

include hT in
theorem dkx_nestCont (fuel : Nat) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (args : List Handle) (ns : NestState),
    DKX (@nestContF2 RState T.I mode fe ctx fuel prog kb n us args ns) :=
  dkx_nestCont_of T hT mode fe ctx fuel (dkx_nestContKey T hT mode fe ctx fuel)

/-! ## `nestSeeds`, the row's clause -/

end Block

end ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
