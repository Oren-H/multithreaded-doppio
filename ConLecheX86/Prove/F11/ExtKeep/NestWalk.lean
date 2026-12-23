import ConLecheX86.Prove.F11.ExtKeep.Replace
import ConLecheX86.Prove.F11.ExtKeep.M3c
import ConLecheX86.M4b.Positivity

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.ExtKeep.NestWalk

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace

variable (T : TierI)

/-! ## Combinators of `List` in the monad -/

theorem dkx_anyM {α : Type} {f : α → AM RState Bool} (hf : ∀ a, DKX (f a)) :
    ∀ l : List α, DKX (l.anyM f) := by
  intro l
  induction l with
  | nil => exact DKX.pure _
  | cons a l ih =>
    unfold List.anyM
    exact DKX.bind (hf a) fun b => by split <;> first | exact DKX.pure _ | exact ih

theorem dkx_allM {α : Type} {f : α → AM RState Bool} (hf : ∀ a, DKX (f a)) :
    ∀ l : List α, DKX (l.allM f) := by
  intro l
  induction l with
  | nil => exact DKX.pure _
  | cons a l ih =>
    unfold List.allM
    exact DKX.bind (hf a) fun b => by split <;> first | exact DKX.pure _ | exact ih

theorem dkx_filterMapM_loop {α β : Type} {f : α → AM RState (Option β)} (hf : ∀ a, DKX (f a)) :
    ∀ (l : List α) (bs : List β), DKX (List.filterMapM.loop f l bs) := by
  intro l
  induction l with
  | nil => intro bs; exact DKX.pure _
  | cons a l ih =>
    intro bs
    unfold List.filterMapM.loop
    exact DKX.bind (hf a) fun b => by split <;> exact ih _

theorem dkx_filterMapM {α β : Type} {f : α → AM RState (Option β)} (hf : ∀ a, DKX (f a))
    (l : List α) : DKX (l.filterMapM f) := by
  unfold List.filterMapM
  exact dkx_filterMapM_loop hf l []

theorem dkx_foldlM {α β : Type} {f : β → α → AM RState β} (hf : ∀ b a, DKX (f b a)) :
    ∀ (l : List α) (b : β), DKX (l.foldlM f b) := by
  intro l
  induction l with
  | nil => intro b; exact DKX.pure _
  | cons a l ih =>
    intro b
    rw [List.foldlM_cons]
    exact DKX.bind (hf b a) fun b' => ih b'

scoped macro_rules | `(tactic| dkY_known) => `(tactic| (apply dkx_anyM; intro _))
scoped macro_rules | `(tactic| dkY_known) => `(tactic| (apply dkx_allM; intro _))
scoped macro_rules | `(tactic| dkY_known) => `(tactic| (apply dkx_filterMapM; intro _))
scoped macro_rules | `(tactic| dkY_known) => `(tactic| (apply dkx_foldlM; intro _ _))
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.ExtKeep.Replace.dkx_viewLsLen)

/-! ## The leaves -/

theorem dkx_abstract1Fast (fuel : Nat) (e : Handle) (d k : Nat) :
    DKX (@abstract1Fast RState T.I fuel e d k) :=
  dkx_storeW T _ fun _ _ _ hr => ConLecheX86.Prove.F11.ExtKeep.M3c.abs1W_decl hr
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

theorem dkx_pinQuot : DKX (@pinQuot RState T.I) := by unfold pinQuot; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinQuot)

theorem dkx_checkSpineAt (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) :
    ∀ (as : List Handle) (t : Handle), DKX (@checkSpineAt RState T.I mode fe d t as) := by
  intro as
  induction as with
  | nil => intro t; unfold checkSpineAt; dkY
  | cons a as ih => intro t; unfold checkSpineAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkSpineAt)

theorem dkx_familyKeyCheck (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat)
    (c us : Handle) (ds : List Handle) : DKX (@familyKeyCheck RState T.I mode fe d c us ds) := by
  unfold familyKeyCheck; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_familyKeyCheck)

theorem dkx_familyKeyChecks (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat)
    (us : Handle) (ds : List Handle) : ∀ cs : List Handle,
    DKX (@familyKeyChecks RState T.I mode fe d us ds cs) := by
  intro cs
  induction cs with
  | nil => unfold familyKeyChecks; dkY
  | cons c cs ih => unfold familyKeyChecks; dkY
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
    DKX (@nestFrameSorts RState T.I mode fe sort hi cs os) := by
  intro cs
  induction cs with
  | nil => intro os; unfold nestFrameSorts; dkY
  | cons c cs ih =>
    intro os
    cases os with
    | nil => unfold nestFrameSorts; dkY
    | cons o os => unfold nestFrameSorts; dkY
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
    (hi : Nat) (key : NestKey) : DKX (@nestInstType RState T.I mode fe ctx hi key) := by
  unfold nestInstType; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestInstType)

theorem dkx_nestGrowGroup (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (hi : Nat) (us : Handle) (ds : List Handle) :
    ∀ (cs : List Handle) (grp : List (Handle × Handle)),
    DKX (@nestGrowGroup RState T.I mode fe ctx hi us ds cs grp) := by
  intro cs
  induction cs with
  | nil => intro grp; unfold nestGrowGroup; dkY
  | cons c cs ih => intro grp; unfold nestGrowGroup; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestGrowGroup)

theorem dkx_nestPhs (n : Nat) : DKX (@nestPhs RState T.I n) := by unfold nestPhs; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestPhs)

theorem dkx_nestCanonCrest (names : List Handle) (us : Handle) (n : Nat) (cty : Handle) :
    DKX (@nestCanonCrest RState T.I names us n cty) := by unfold nestCanonCrest; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCanonCrest)

theorem dkx_nestCrest (names : List Handle) (us : Handle) (ds holes : List Handle) (cty : Handle) :
    DKX (@nestCrest RState T.I names us ds holes cty) := by unfold nestCrest; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCrest)

theorem dkx_nestCtorNf (ctx : NestCtx) (prog : List NestHole) (us : Handle) (ds : List Handle) (cv : CValH)
    (closed : Handle) : DKX (@nestCtorNf RState T.I ctx prog us ds cv closed) := by unfold nestCtorNf; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestCtorNf)

/-! ## The walk's mutual block, at a fixed fuel from `nestPos` at that fuel -/

section Block

variable (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)

/-! ## The block at every fuel -/

/-! ## `nestSeeds`, the row's clause -/

end Block

end ConLecheX86.Prove.F11.ExtKeep.NestWalk
