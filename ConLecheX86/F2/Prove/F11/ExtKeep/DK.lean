import ConLecheX86.Prove.F11.ExtKeep.DK
import ConLecheX86.Prove.F11.ExtKeep.Tier
import ConLecheX86.F2.Prove.F11.ExtKeep.Tier
import ConLecheX86.Prove.F11.ExtKeep.Levels
import ConLecheX86.F2.Prove.F11.ExtKeep.Levels
import ConLecheX86.Prove.F11.ExtKeep.Infer
import ConLecheX86.F2.Prove.F11.ExtKeep.Infer
import ConLecheX86.Prove.F11.DgenDeclKeepA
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
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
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
import ConLecheX86.F2.Model2.Spine

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.ExtKeep
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)

namespace ConLecheX86.F2.Prove.F11.ExtKeep.DKA
open_if_ns ConLecheX86.Prove.F11.ExtKeep.DKA
open_if_ns ConLecheX86.Prove

/-! ## The walks of the shared layer, from the store the walk started at -/

/-! ## Runs of the tier's monad that keep `decl` -/

variable (T : TierI)

theorem dkA_getStore_ok {σ σ1 : RState} {st : Store} (h : (@getStore RState T.I) σ = .ok (st, σ1)) :
    st = σ.store ∧ σ1 = σ := by
  have h' : (Except.ok (T.I.store σ, σ) : Except Exit (Store × RState)) = .ok (st, σ1) := h
  cases h'
  exact ⟨T.store_eq σ, rfl⟩

theorem dkA_setStore_ok {σ σ1 : RState} {st : Store} {u : Unit}
    (h : (@setStore RState T.I st) σ = .ok (u, σ1)) : σ1 = { σ with store := st } := by
  have h' : (Except.ok ((), T.I.setStore σ st) : Except Exit (Unit × RState)) = .ok (u, σ1) := h
  cases h'
  exact T.setStore_eq σ st

theorem dkx_getStore : DKX (@getStore RState T.I) := by
  intro σ v σ' h
  rw [(dkA_getStore_ok T h).2]

/-- A store write of a walk that keeps `decl`, run at the store just read (`runStoreW`). -/
theorem dkx_storeW {α : Type} (f : Store → Option (α × Store))
    (hf : ∀ st a st', f st = some (a, st') → ExtTop st st') : DKX (@runStoreW RState T.I α f) := by
  intro σ v σ' h
  unfold runStoreW at h
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok h
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  try dsimp only at h2
  cases hfs : f σ.store with
  | none => rw [hfs] at h2; exact nomatch h2
  | some q =>
    rw [hfs] at h2
    obtain ⟨a, st'⟩ := q
    try dsimp only at h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e2 := dkA_setStore_ok T h3
    obtain ⟨-, e3⟩ := dkA_pure_ok h4
    rw [e3, e2]
    exact hf _ _ _ hfs

theorem dkx_intern (v : Node) : DKX (@Ind.internF2 RState T.I v) := by
  intro σ r σ' h
  unfold Ind.internF2 at h
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok h
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  try dsimp only at h2
  cases hfs : σ.store.intern2 v with
  | none => rw [hfs] at h2; exact nomatch h2
  | some q =>
    rw [hfs] at h2
    obtain ⟨a, st'⟩ := q
    try dsimp only at h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e2 := dkA_setStore_ok T h3
    obtain ⟨-, e3⟩ := dkA_pure_ok h4
    rw [e3, e2]
    exact intern_extTop hfs

/-! ### The search -/

macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_getStore)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_intern)
/-! ### The reads and makers -/

theorem dkx_internE (v : NodeE) : DKX (@internEF2 RState T.I v) := dkx_intern T _
theorem dkx_internNNode (v : NodeN) : DKX (@internNNodeF2 RState T.I v) := dkx_intern T _
theorem dkx_internS (x : String) : DKX (@Ind.internSF2 RState T.I x) := dkx_intern T _

theorem dkx_internMk (v : Node) : DKX (@Ind.internMkF2 RState T.I v) := by
  intro σ r σ' h
  unfold Ind.internMkF2 at h
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok h
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  try dsimp only at h2
  cases hfs : σ.store.internC2 v with
  | none => rw [hfs] at h2; exact nomatch h2
  | some q =>
    rw [hfs] at h2
    obtain ⟨a, st'⟩ := q
    try dsimp only at h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e2 := dkA_setStore_ok T h3
    obtain ⟨-, e3⟩ := dkA_pure_ok h4
    rw [e3, e2]
    exact intern_extTopC2 hfs
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internMk)

/-- `Ind.internSMk`, the string intern through the alias (new: no record counterpart). -/
theorem dkx_internSMk (x : String) : DKX (@Ind.internSMkF2 RState T.I x) := dkx_internMk T _
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internSMk)

/-- `Ind.internLsNodeMk`, the level-list intern through the alias (new: no record counterpart). -/
theorem dkx_internLsNodeMk (us : List Handle) : DKX (@Ind.internLsNodeMkF2 RState T.I us) := dkx_internMk T _
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internLsNodeMk)
theorem dkx_internBVarE (i : Nat) : DKX (@internBVarEF2 RState T.I i) := dkx_intern T _
theorem dkx_internFVarE (idx : Nat) (ty : Handle) : DKX (@internFVarEF2 RState T.I idx ty) := by
  intro σ r σ' h
  unfold Ind.internFVarEF2 at h
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok h
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  subst e1; subst σ1
  try dsimp only at h2
  cases hfs : σ.store.mkFVar2 idx ty with
  | none => rw [hfs] at h2; exact nomatch h2
  | some q =>
    rw [hfs] at h2
    obtain ⟨a, st'⟩ := q
    try dsimp only at h2
    obtain ⟨u, σ2, h3, h4⟩ := dkA_bind_ok h2
    have e2 := dkA_setStore_ok T h3
    obtain ⟨-, e3⟩ := dkA_pure_ok h4
    rw [e3, e2]
    exact intern_extTop (ConLecheX86.Link.mkFVar2_ok hfs).2
theorem dkx_internSortE (u : Handle) : DKX (@internSortEF2 RState T.I u) := dkx_intern T _
theorem dkx_internConstE (n us : Handle) : DKX (@internConstEF2 RState T.I n us) := dkx_intern T _
theorem dkx_internAppE (f a : Handle) : DKX (@internAppEF2 RState T.I f a) := dkx_intern T _
theorem dkx_internLamE (ty b : Handle) : DKX (@internLamEF2 RState T.I ty b) := dkx_intern T _
theorem dkx_internForallEE (ty b : Handle) : DKX (@internForallEEF2 RState T.I ty b) := dkx_intern T _
theorem dkx_internLNode (v : NodeL) : DKX (@internLNodeF2 RState T.I v) := dkx_intern T _
theorem dkx_internLsNode (us : List Handle) : DKX (@internLsNodeF2 RState T.I us) := dkx_intern T _
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internBVarE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internFVarE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internSortE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internConstE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internAppE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internLamE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internForallEE)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internLNode)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internLsNode)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internNNode)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internS)

theorem dkx_view (h : Handle) : DKX (@Ind.view RState T.I h) := by unfold Ind.view; dkY
theorem dkx_viewBind (h : Handle) : DKX (@Ind.viewBind RState T.I h) := by unfold Ind.viewBind; dkY
theorem dkx_viewSort (h : Handle) : DKX (@Ind.viewSort RState T.I h) := by unfold Ind.viewSort; dkY
theorem dkx_viewLs (h : Handle) : DKX (@Ind.viewLs RState T.I h) := by unfold Ind.viewLs; dkY
theorem dkx_tagOf (h : Handle) : DKX (@Ind.tagOf RState T.I h) := by unfold Ind.tagOf; dkY
theorem dkx_readLevelM (h : Handle) : DKX (@Ind.readLevelM RState T.I h) := by unfold Ind.readLevelM; dkY
theorem dkx_find (fe : EnvV) (n : Handle) : DKX (@EnvV.find? RState T.I fe n) := by unfold EnvV.find?; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_view)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewBind)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewSort)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewLs)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_tagOf)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_readLevelM)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_find)

/-! ## `ib_large_elim_allowed`: `blockLargeElimAllowed` -/

/-! ## `ib_target_pins`: `targetRecPins` -/

theorem dkx_internName (n : ConLeche.Name) : DKX (@internNameF2 RState T.I n) := by
  induction n with
  | anonymous => unfold Ind.internNameF2; dkY
  | str pre s ih => unfold Ind.internNameF2; dkY
  | num pre k ih => unfold Ind.internNameF2; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_internName)

theorem dkx_pinBool : DKX (@pinBoolF2 RState T.I) := by unfold pinBoolF2; dkY
theorem dkx_pinBoolTrue : DKX (@pinBoolTrueF2 RState T.I) := by unfold pinBoolTrueF2; dkY
theorem dkx_pinBoolFalse : DKX (@pinBoolFalseF2 RState T.I) := by unfold pinBoolFalseF2; dkY
theorem dkx_litGuardNamesSh : DKX (@litGuardNamesShF2 RState T.I) := by unfold litGuardNamesShF2; dkY
theorem dkx_natOpNamesSh : DKX (@natOpNamesShF2 RState T.I) := by unfold natOpNamesShF2; dkY
theorem dkx_natDivModNamesSh : DKX (@natDivModNamesShF2 RState T.I) := by unfold natDivModNamesShF2; dkY
theorem dkx_byteOpNamesSh : DKX (@byteOpNamesShF2 RState T.I) := by unfold byteOpNamesShF2; dkY
theorem dkx_ofListGateNamesSh : DKX (@ofListGateNamesShF2 RState T.I) := by unfold ofListGateNamesShF2; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinBool)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinBoolTrue)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinBoolFalse)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_litGuardNamesSh)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_natOpNamesSh)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_natDivModNamesSh)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_byteOpNamesSh)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_ofListGateNamesSh)

theorem dkx_reservedRecBoolSh (n : Handle) : DKX (@reservedRecBoolShF2 RState T.I n) := by
  unfold reservedRecBoolShF2; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_reservedRecBoolSh)

theorem dkx_reservedRecName (n : Handle) : DKX (@reservedRecNameF2 RState T.I n) := by
  unfold reservedRecNameF2; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_reservedRecName)

theorem dkx_blockRecNamesUnreserved (l : List RecShape) : DKX (@blockRecNamesUnreservedF2 RState T.I l) := by
  induction l with
  | nil => rw [@blockRecNamesUnreservedF2.eq_1 RState T.I]; dkY
  | cons rc rest ih => rw [@blockRecNamesUnreservedF2.eq_2 RState T.I]; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockRecNamesUnreserved)

theorem dkx_blockRecNameSetOk (ms : List MemberShape) (recs : List RecShape) :
    DKX (@blockRecNameSetOkMkF2 RState T.I ms recs) := by
  unfold blockRecNameSetOkMkF2; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockRecNameSetOk)

theorem dkx_checkConstantVal (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH)
    (a b c : Bool) : DKX (@Ind.checkConstantVal RState T.I mode fe cv a b c) := by
  intro σ v σ' h
  exact hT.2 fe cv a b c σ v σ' h
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkConstantVal)

/-! ## `ib_class_former_ty`: `classFormerTy` -/

theorem dkx_whnf (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat) (e : Handle) :
    DKX (@Ind.whnf RState T.I mode fe fuel d e) := by
  intro σ v σ' h
  have h' : (T.K fe fuelTop false).whnf d e σ = .ok (v, σ') := by
    rw [← T.whnf_eq]; exact h
  exact (hT.1 fe fuelTop false).2.2.1 d e σ v σ' h'
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_whnf)

theorem dkx_instantiate1Fast (fuel : Nat) (e v : Handle) (d : Nat) :
    DKX (@instantiate1FastF2 RState T.I fuel e v d) :=
  dkx_storeW T _ fun _ _ _ hr => inst1W_ext hr
theorem dkx_abstractRangeFast (fuel : Nat) (e : Handle) (d k c : Nat) :
    DKX (@abstractRangeFastF2 RState T.I fuel e d k c) :=
  dkx_storeW T _ fun _ _ _ hr => ConLecheX86.F2.Prove.F11.ExtKeep.Infer.absRangeW_decl hr
theorem dkx_instLPFast (fuel : Nat) (ks : List Handle) (us e : Handle) :
    DKX (@instLPFastF2 RState T.I fuel ks us e) := by
  unfold instLPFastF2
  exact DKX.bind (dkx_viewLs T us) fun usL => dkx_storeW T _ fun _ _ _ hr => Levels.instLPW_ext hr
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_instantiate1Fast)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_abstractRangeFast)
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_instLPFast)

theorem dkx_piResult (fuel : Nat) (h : Handle) : DKX (@piResult RState T.I fuel h) := by
  induction fuel generalizing h with
  | zero => unfold piResult; dkY
  | succ n ih => unfold piResult; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_piResult)

theorem dkx_formerResSortSh (ty : Handle) : DKX (@formerResSortSh RState T.I ty) := by
  unfold formerResSortSh; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_formerResSortSh)

theorem dkx_formerDefHeaded (cv : CValH) : DKX (@formerDefHeaded RState T.I cv) := by
  unfold formerDefHeaded; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_formerDefHeaded)

theorem dkx_whnfTelescope (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) :
    ∀ (n i : Nat) (e : Handle) (out : List Handle), DKX (@whnfTelescopeF2 RState T.I mode fe i n e out) := by
  intro n
  induction n with
  | zero => intro i e out; unfold whnfTelescopeF2; dkY
  | succ n ih => intro i e out; unfold whnfTelescopeF2; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_whnfTelescope)

theorem dkx_closeTelescopeGo (i : Nat) : ∀ (bs : List Handle) (k : Nat) (body : Handle),
    DKX (@closeTelescopeGoF2 RState T.I i k bs body) := by
  intro bs
  induction bs with
  | nil => intro k body; rw [@closeTelescopeGoF2.eq_1 RState T.I]; dkY
  | cons d bs ih => intro k body; rw [@closeTelescopeGoF2.eq_2 RState T.I]; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_closeTelescopeGo)

theorem dkx_closeTelescope (bs : List Handle) (i : Nat) (body : Handle) :
    DKX (@closeTelescopeF2 RState T.I bs i body) := by
  unfold closeTelescopeF2; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_closeTelescope)

theorem dkx_reducedFormer (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH) (n : Nat) :
    DKX (@reducedFormerF2 RState T.I mode fe cv n) := by
  unfold reducedFormerF2; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_reducedFormer)

theorem dkx_familyTelescope (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH)
    (caps : IndCapsH) : DKX (@familyTelescopeF2 RState T.I mode fe cv caps) := by
  unfold familyTelescopeF2; dkY
macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_familyTelescope)

end ConLecheX86.F2.Prove.F11.ExtKeep.DKA
