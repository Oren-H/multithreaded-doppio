import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared
import ConLecheX86.Prove.F11.Drv.ReplaceDeclKeep
import ConLecheX86.Prove.F11.Iota.BlockReadsDecl113
import ConLecheX86.Prove.F11.KnotKeepM3c
import ConLecheX86.M4b.Positivity

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.Drv.NestWalkDK

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open scoped ConLecheX86.Prove.F11.DeclKeepA
open scoped ConLecheX86.Prove.F11.Drv.DeclKeepShared
open scoped ConLecheX86.Prove.F11.Drv.DeclKeepRM
open scoped ConLecheX86.Prove.F11.Drv.DeclKeepRepl

variable (T : TierI)

/-! ## Combinators of `List` in the monad -/

theorem dk_anyM {α : Type} {f : α → AM RState Bool} (hf : ∀ a, DK (f a)) :
    ∀ l : List α, DK (l.anyM f) := by
  intro l
  induction l with
  | nil => exact DK.pure _
  | cons a l ih =>
    unfold List.anyM
    exact DK.bind (hf a) fun b => by split <;> first | exact DK.pure _ | exact ih

theorem dk_allM {α : Type} {f : α → AM RState Bool} (hf : ∀ a, DK (f a)) :
    ∀ l : List α, DK (l.allM f) := by
  intro l
  induction l with
  | nil => exact DK.pure _
  | cons a l ih =>
    unfold List.allM
    exact DK.bind (hf a) fun b => by split <;> first | exact DK.pure _ | exact ih

theorem dk_filterMapM_loop {α β : Type} {f : α → AM RState (Option β)} (hf : ∀ a, DK (f a)) :
    ∀ (l : List α) (bs : List β), DK (List.filterMapM.loop f l bs) := by
  intro l
  induction l with
  | nil => intro bs; exact DK.pure _
  | cons a l ih =>
    intro bs
    unfold List.filterMapM.loop
    exact DK.bind (hf a) fun b => by split <;> exact ih _

theorem dk_filterMapM {α β : Type} {f : α → AM RState (Option β)} (hf : ∀ a, DK (f a))
    (l : List α) : DK (l.filterMapM f) := by
  unfold List.filterMapM
  exact dk_filterMapM_loop hf l []

theorem dk_foldlM {α β : Type} {f : β → α → AM RState β} (hf : ∀ b a, DK (f b a)) :
    ∀ (l : List α) (b : β), DK (l.foldlM f b) := by
  intro l
  induction l with
  | nil => intro b; exact DK.pure _
  | cons a l ih =>
    intro b
    rw [List.foldlM_cons]
    exact DK.bind (hf b a) fun b' => ih b'

scoped macro_rules | `(tactic| dkA_known) => `(tactic| (apply dk_anyM; intro _))
scoped macro_rules | `(tactic| dkA_known) => `(tactic| (apply dk_allM; intro _))
scoped macro_rules | `(tactic| dkA_known) => `(tactic| (apply dk_filterMapM; intro _))
scoped macro_rules | `(tactic| dkA_known) => `(tactic| (apply dk_foldlM; intro _ _))
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply ConLecheX86.Prove.F11.BlockReadsDecl.dk_viewLsLen)

/-! ## The leaves -/

theorem dk_abstract1Fast (fuel : Nat) (e : Handle) (d k : Nat) :
    DK (@abstract1Fast RState T.I fuel e d k) :=
  dk_storeW T _ fun _ _ _ hr => KnotKeepM3c.abs1W_decl hr
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_abstract1Fast)

theorem dk_depthGo : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle),
    DK (@depthGo RState T.I memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold depthGo; dkA
  | succ fuel ih => intro memo h; unfold depthGo; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_depthGo)

theorem dk_depth (e : Handle) : DK (@depth RState T.I e) := by unfold depth; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_depth)

theorem dk_whnfWalkFuel (e : Handle) : DK (@whnfWalkFuel RState T.I e) := by unfold whnfWalkFuel; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_whnfWalkFuel)

theorem dk_hasLooseBVarBGoSh : ∀ (fuel : Nat) (memo : Std.HashMap (Handle × Nat) Bool) (i : Nat) (h : Handle),
    DK (@hasLooseBVarBGoSh RState T.I memo i fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo i h; unfold hasLooseBVarBGoSh; dkA
  | succ fuel ih => intro memo i h; unfold hasLooseBVarBGoSh; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_hasLooseBVarBGoSh)

theorem dk_hasLooseBVarBFastSh (i : Nat) (e : Handle) : DK (@hasLooseBVarBFastSh RState T.I i e) := by
  unfold hasLooseBVarBFastSh; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_hasLooseBVarBFastSh)

theorem dk_structUsedLater (cty : Handle) (nP j : Nat) : DK (@structUsedLater RState T.I cty nP j) := by
  unfold structUsedLater; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_structUsedLater)

theorem dk_pinQuot : DK (@pinQuot RState T.I) := by unfold pinQuot; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinQuot)

theorem dk_checkSpineAt (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) :
    ∀ (as : List Handle) (t : Handle), DK (@checkSpineAt RState T.I mode fe d t as) := by
  intro as
  induction as with
  | nil => intro t; unfold checkSpineAt; dkA
  | cons a as ih => intro t; unfold checkSpineAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkSpineAt)

theorem dk_familyKeyCheck (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat)
    (c us : Handle) (ds : List Handle) : DK (@familyKeyCheck RState T.I mode fe d c us ds) := by
  unfold familyKeyCheck; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_familyKeyCheck)

theorem dk_familyKeyChecks (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat)
    (us : Handle) (ds : List Handle) : ∀ cs : List Handle,
    DK (@familyKeyChecks RState T.I mode fe d us ds cs) := by
  intro cs
  induction cs with
  | nil => unfold familyKeyChecks; dkA
  | cons c cs ih => unfold familyKeyChecks; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_familyKeyChecks)

theorem dk_nestResHead (e : Handle) : DK (@nestResHead RState T.I e) := by unfold nestResHead; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestResHead)

theorem dk_nestCtorEntry (C : Handle) (ci : CInfoH) : DK (@nestCtorEntry RState T.I C ci) := by
  unfold nestCtorEntry; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestCtorEntry)

theorem dk_nestContainer (fe : EnvV) (C : Handle) : DK (@nestContainer RState T.I fe C) := by
  unfold nestContainer; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestContainer)

theorem dk_nestGroupCtors (fe : EnvV) (nPc : Nat) :
    ∀ (cs : List Handle) (out : List (CValH × Nat)), DK (@nestGroupCtors RState T.I fe nPc cs out) := by
  intro cs
  induction cs with
  | nil => intro out; unfold nestGroupCtors; dkA
  | cons c cs ih => intro out; unfold nestGroupCtors; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestGroupCtors)

theorem dk_nestFrameSorts (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (sort : Handle)
    (hi : Nat) : ∀ (cs : List (CValH × Nat)) (os : List (List NestFieldKind × Handle)),
    DK (@nestFrameSorts RState T.I mode fe sort hi cs os) := by
  intro cs
  induction cs with
  | nil => intro os; unfold nestFrameSorts; dkA
  | cons c cs ih =>
    intro os
    cases os with
    | nil => unfold nestFrameSorts; dkA
    | cons o os => unfold nestFrameSorts; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestFrameSorts)

theorem dk_nestBlockOf (fe : EnvV) (C : Handle) : DK (@nestBlockOf RState T.I fe C) := by
  unfold nestBlockOf; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestBlockOf)

theorem dk_nestFrameMates (fe : EnvV) (C : Handle) : DK (@nestFrameMates RState T.I fe C) := by
  unfold nestFrameMates; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestFrameMates)

theorem dk_nestWalkStack (ctx : NestCtx) (prog : List NestHole) (ds : List Handle) :
    DK (@nestWalkStack RState T.I ctx prog ds) := by
  unfold nestWalkStack; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestWalkStack)

theorem dk_nestInstType (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (hi : Nat) (key : NestKey) : DK (@nestInstType RState T.I mode fe ctx hi key) := by
  unfold nestInstType; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestInstType)

theorem dk_nestGrowGroup (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (hi : Nat) (us : Handle) (ds : List Handle) :
    ∀ (cs : List Handle) (grp : List (Handle × Handle)),
    DK (@nestGrowGroup RState T.I mode fe ctx hi us ds cs grp) := by
  intro cs
  induction cs with
  | nil => intro grp; unfold nestGrowGroup; dkA
  | cons c cs ih => intro grp; unfold nestGrowGroup; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestGrowGroup)

theorem dk_nestPhs (n : Nat) : DK (@nestPhs RState T.I n) := by unfold nestPhs; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestPhs)

theorem dk_nestCanonCrest (names : List Handle) (us : Handle) (n : Nat) (cty : Handle) :
    DK (@nestCanonCrest RState T.I names us n cty) := by unfold nestCanonCrest; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestCanonCrest)

theorem dk_nestCrest (names : List Handle) (us : Handle) (ds holes : List Handle) (cty : Handle) :
    DK (@nestCrest RState T.I names us ds holes cty) := by unfold nestCrest; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestCrest)

theorem dk_nestCtorNf (ctx : NestCtx) (prog : List NestHole) (us : Handle) (ds : List Handle) (cv : CValH)
    (closed : Handle) : DK (@nestCtorNf RState T.I ctx prog us ds cv closed) := by unfold nestCtorNf; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestCtorNf)

/-! ## The walk's mutual block, at a fixed fuel from `nestPos` at that fuel -/

section Block

variable (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)

theorem dk_nestFields_of (fuel : Nat)
    (hP : ∀ prog dep kb e ns, DK (@nestPos RState T.I mode fe ctx fuel prog dep kb e ns)) :
    ∀ (nF : Nat) (prog : List NestHole) (base j : Nat) (cur : Handle) (ns : NestState)
      (ks : List NestFieldKind) (nds : List Handle),
    DK (@nestFields RState T.I mode fe ctx fuel prog base nF j cur ns ks nds) := by
  intro nF
  induction nF with
  | zero => intro prog base j cur ns ks nds; unfold nestFields; dkA
  | succ nF ih => intro prog base j cur ns ks nds; unfold nestFields; dkA

include hT in
theorem dk_nestCtors_of (root : Bool) (fuel : Nat)
    (hF : ∀ nF prog base j cur ns ks nds,
      DK (@nestFields RState T.I mode fe ctx fuel prog base nF j cur ns ks nds))
    (hFr : root = true → ∀ fuel' nF prog base j cur ns ks nds,
      DK (@nestFields RState T.I mode fe ctx fuel' prog base nF j cur ns ks nds)) :
    ∀ (cs : List (CValH × Nat)) (prog : List NestHole) (hi : Nat) (us : Handle) (ds names holes : List Handle)
      (ns : NestState) (outs : List (List NestFieldKind × Handle)),
    DK (@nestCtors RState T.I mode fe ctx root fuel prog hi us ds names holes cs ns outs) := by
  intro cs
  induction cs with
  | nil => intro prog hi us ds names holes ns outs; unfold nestCtors; dkA
  | cons c cs ih => intro prog hi us ds names holes ns outs; unfold nestCtors; dkA

include hT in
theorem dk_nestFrame_of (fuel : Nat)
    (hC : ∀ cs prog hi us ds names holes ns outs,
      DK (@nestCtors RState T.I mode fe ctx false fuel prog hi us ds names holes cs ns outs)) :
    ∀ (prog : List NestHole) (hi : Nat) (us : Handle) (ds : List Handle) (nPc : Nat)
      (grp : List (Handle × Handle)) (ns : NestState),
    DK (@nestFrame RState T.I mode fe ctx fuel prog hi us ds nPc grp ns) := by
  intro prog hi us ds nPc grp ns
  unfold nestFrame; dkA

include hT in
theorem dk_nestContNew_of (fuel : Nat)
    (hR : ∀ prog hi us ds nPc grp ns, DK (@nestFrame RState T.I mode fe ctx fuel prog hi us ds nPc grp ns)) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    DK (@nestContNew RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) := by
  intro prog kb n us ds nPc cty ns
  unfold nestContNew; dkA

theorem dk_nestContKey_of (fuel : Nat)
    (hN : ∀ prog kb n us ds nPc cty ns,
      DK (@nestContNew RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns)) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    DK (@nestContKey RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) := by
  intro prog kb n us ds nPc cty ns
  unfold nestContKey; dkA

include hT in
theorem dk_nestCont_of (fuel : Nat)
    (hK : ∀ prog kb n us ds nPc cty ns,
      DK (@nestContKey RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns)) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (args : List Handle) (ns : NestState),
    DK (@nestCont RState T.I mode fe ctx fuel prog kb n us args ns) := by
  intro prog kb n us args ns
  unfold nestCont; dkA

/-! ## The block at every fuel -/

include hT in
/-- **`nestPos` keeps the declaration words**, at every fuel: the induction over the block's measure. -/
theorem dk_nestPos : ∀ (fuel : Nat) (prog : List NestHole) (dep kb : Nat) (e : Handle) (ns : NestState),
    DK (@nestPos RState T.I mode fe ctx fuel prog dep kb e ns) := by
  intro fuel
  induction fuel with
  | zero => intro prog dep kb e ns; unfold nestPos; dkA
  | succ fuel ih =>
    have hF := dk_nestFields_of T mode fe ctx fuel ih
    have hC := dk_nestCtors_of T hT mode fe ctx false fuel hF (fun h => absurd h (by decide))
    have hR := dk_nestFrame_of T hT mode fe ctx fuel hC
    have hN := dk_nestContNew_of T hT mode fe ctx fuel hR
    have hK := dk_nestContKey_of T mode fe ctx fuel hN
    have hO := dk_nestCont_of T hT mode fe ctx fuel hK
    intro prog dep kb e ns
    unfold nestPos; dkA

include hT in
theorem dk_nestFields : ∀ (fuel nF : Nat) (prog : List NestHole) (base j : Nat) (cur : Handle) (ns : NestState)
      (ks : List NestFieldKind) (nds : List Handle),
    DK (@nestFields RState T.I mode fe ctx fuel prog base nF j cur ns ks nds) :=
  fun fuel => dk_nestFields_of T mode fe ctx fuel (dk_nestPos T hT mode fe ctx fuel)

include hT in
/-- **`nestCtors` keeps the declaration words**, the root frame's (`root = true`, each constructor at its own
fuel) and a container frame's alike. -/
theorem dk_nestCtors (root : Bool) (fuel : Nat) :
    ∀ (cs : List (CValH × Nat)) (prog : List NestHole) (hi : Nat) (us : Handle) (ds names holes : List Handle)
      (ns : NestState) (outs : List (List NestFieldKind × Handle)),
    DK (@nestCtors RState T.I mode fe ctx root fuel prog hi us ds names holes cs ns outs) :=
  dk_nestCtors_of T hT mode fe ctx root fuel
    (dk_nestFields T hT mode fe ctx fuel) (fun _ fuel' => dk_nestFields T hT mode fe ctx fuel')

include hT in
theorem dk_nestFrame (fuel : Nat) :
    ∀ (prog : List NestHole) (hi : Nat) (us : Handle) (ds : List Handle) (nPc : Nat)
      (grp : List (Handle × Handle)) (ns : NestState),
    DK (@nestFrame RState T.I mode fe ctx fuel prog hi us ds nPc grp ns) :=
  dk_nestFrame_of T hT mode fe ctx fuel (dk_nestCtors T hT mode fe ctx false fuel)

include hT in
theorem dk_nestContNew (fuel : Nat) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    DK (@nestContNew RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) :=
  dk_nestContNew_of T hT mode fe ctx fuel (dk_nestFrame T hT mode fe ctx fuel)

include hT in
theorem dk_nestContKey (fuel : Nat) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (ds : List Handle) (nPc : Nat) (cty : Handle)
      (ns : NestState),
    DK (@nestContKey RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) :=
  dk_nestContKey_of T mode fe ctx fuel (dk_nestContNew T hT mode fe ctx fuel)

include hT in
theorem dk_nestCont (fuel : Nat) :
    ∀ (prog : List NestHole) (kb : Nat) (n us : Handle) (args : List Handle) (ns : NestState),
    DK (@nestCont RState T.I mode fe ctx fuel prog kb n us args ns) :=
  dk_nestCont_of T hT mode fe ctx fuel (dk_nestContKey T hT mode fe ctx fuel)

/-! ## `nestSeeds`, the row's clause -/

include hT in
/-- **`nestSeeds` keeps the declaration words** (`h_nest` of `dk_checkBlockPass`, at every argument the pass
calls it with): each seed's container instance walked through `nestContKey` at the empty frame stack. -/
theorem dk_nestSeeds : ∀ (seeds : List (NestKey × Nat)) (ns : NestState),
    DK (@nestSeeds RState T.I mode fe ctx seeds ns) := by
  have hK := dk_nestContKey T hT mode fe ctx
  intro seeds
  induction seeds with
  | nil => intro ns; unfold nestSeeds; dkA
  | cons s seeds ih => obtain ⟨key, nPc⟩ := s; intro ns; unfold nestSeeds; dkA

end Block

end ConLecheX86.Prove.F11.Drv.NestWalkDK
