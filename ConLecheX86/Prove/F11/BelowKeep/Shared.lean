import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.Prove.F11.Drv.BlockDeclKeepShared

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.BelowKeep.Shared

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Levels
open scoped ConLecheX86.Prove.F11.BelowKeep.Levels

variable (T : TierI)

/-- **The knot's `defeq` extends the store**, from the tier law's second clause. -/
theorem dkx_isDefEqCore (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat)
    (a b : Handle) : DKX (@Ind.isDefEqCore RState T.I mode fe fuel d a b) := by
  intro σ v σ' h
  have h' : (T.K fe fuelTop false).defeq d a b σ = .ok (v, σ') := by
    rw [← T.defeq_eq]; exact h
  exact (hT.1 fe fuelTop false).2.1 d a b σ v σ' h'
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_isDefEqCore)

theorem dkx_viewFVarTy (h : Handle) : DKX (@viewFVarTy RState T.I h) := by
  unfold viewFVarTy; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewFVarTy)

theorem dkx_zeroLevel : DKX (@zeroLevel RState T.I) := by
  unfold zeroLevel; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_zeroLevel)

theorem dkx_fvarTypeD (h : Handle) : DKX (@fvarTypeD RState T.I h) := by
  unfold fvarTypeD; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvarTypeD)

/-- A run that does not touch the state extends the store (the identity). -/
theorem dkx_of_stateSame {α : Type} {m : AM RState α}
    (h : @EnvKeepRead.StateSame RState α m) : DKX m := fun σ v σ' hr => by
  obtain rfl := h σ σ' v hr
  exact ExtTop.refl _

/-- `ExtKeep.Levels.DKX` at the tier's own store read is this file's `DKX`. -/
theorem dkx_of_dkxL {α : Type} {m : AM RState α}
    (h : @Levels.DKX RState α (@IndCtx.store RState T.I) m) : DKX m := fun σ v σ' hr => by
  have := h σ v σ' hr
  rwa [T.store_eq, T.store_eq] at this

theorem dkx_unwrapOr {α : Type} (o : Option α) (e : CheckError) :
    DKX (unwrapOr (σ := RState) o e) := by
  unfold unwrapOr
  cases o with
  | none => exact DKX.fail _
  | some a => exact DKX.pure _
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_unwrapOr)

/-! ## The arena reads -/

theorem dkx_readLevelsM (h : Handle) : DKX (@Ind.readLevelsM RState T.I h) := by
  unfold Ind.readLevelsM; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_readLevelsM)

theorem dkx_readNameM (h : Handle) : DKX (@Ind.readNameM RState T.I h) := by
  unfold Ind.readNameM; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_readNameM)

theorem dkx_inferTypeCore (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat)
    (e : Handle) : DKX (@Ind.inferTypeCore RState T.I mode fe fuel d e) := by
  intro σ v σ' h
  have h' : (T.K fe fuelTop false).infer d e σ = .ok (v, σ') := by
    rw [← T.infer_eq]; exact h
  exact (hT.1 fe fuelTop false).1 d e σ v σ' h'
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_inferTypeCore)

theorem dkx_viewApp (h : Handle) : DKX (@Ind.viewApp RState T.I h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_viewApp RState T.I h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewApp)

theorem dkx_viewBVar (h : Handle) : DKX (@Ind.viewBVar RState T.I h) := by
  unfold Ind.viewBVar; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewBVar)

theorem dkx_viewConst (h : Handle) : DKX (@Ind.viewConst RState T.I h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_viewConst RState T.I h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewConst)

theorem dkx_viewFVarIdx (h : Handle) : DKX (@Ind.viewFVarIdx RState T.I h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_viewFVarIdx RState T.I h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewFVarIdx)

theorem dkx_viewLet (h : Handle) : DKX (@Ind.viewLet RState T.I h) := by
  unfold Ind.viewLet; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewLet)

theorem dkx_viewProj (h : Handle) : DKX (@Ind.viewProj RState T.I h) := by
  unfold Ind.viewProj; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_viewProj)

/-! ## The read-only walks -/

theorem dkx_getAppFn (fuel : Nat) (h : Handle) : DKX (@getAppFn RState T.I fuel h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_getAppFn RState T.I fuel h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_getAppFn)

theorem dkx_getAppArgs (fuel : Nat) (h : Handle) : DKX (@getAppArgs RState T.I fuel h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_getAppArgs RState T.I fuel h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_getAppArgs)

theorem dkx_stripPis : ∀ (fuel : Nat) (h : Handle), DKX (@stripPis RState T.I fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; unfold stripPis; dkY
  | succ fuel ih => intro h; unfold stripPis; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_stripPis)

theorem dkx_bvarBoundGoSh : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle),
    DKX (@bvarBoundGoSh RState T.I memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold bvarBoundGoSh; dkY
  | succ n ih => intro memo h; unfold bvarBoundGoSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_bvarBoundGoSh)

theorem dkx_fvarRangeGoSh : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle),
    DKX (@fvarRangeGoSh RState T.I memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold fvarRangeGoSh; dkY
  | succ n ih => intro memo h; unfold fvarRangeGoSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvarRangeGoSh)

theorem dkx_bvarB (fuel : Nat) (e : Handle) : DKX (@bvarB RState T.I fuel e) := by
  unfold bvarB; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_bvarB)

theorem dkx_fvarB (fuel : Nat) (e : Handle) : DKX (@fvarB RState T.I fuel e) := by
  unfold fvarB; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvarB)

/-! ## The binder walks -/

theorem dkx_piBinders (fuel : Nat) (h : Handle) : DKX (@piBinders RState T.I fuel h) :=
  dkx_of_stateSame (@EnvKeepRead.stateSame_piBinders RState T.I fuel h)
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_piBinders)

theorem dkx_pinStringOfByteArray : DKX (@pinStringOfByteArray RState T.I) := by
  unfold pinStringOfByteArray; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinStringOfByteArray)

theorem dkx_pinByteArrayMk : DKX (@pinByteArrayMk RState T.I) := by
  unfold pinByteArrayMk; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinByteArrayMk)

theorem dkx_pinArrayMk : DKX (@pinArrayMk RState T.I) := by
  unfold pinArrayMk; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinArrayMk)

theorem dkx_pinUInt8OfNat : DKX (@pinUInt8OfNat RState T.I) := by
  unfold pinUInt8OfNat; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinUInt8OfNat)

theorem dkx_pinListNil : DKX (@pinListNil RState T.I) := by
  unfold pinListNil; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinListNil)

theorem dkx_pinListCons : DKX (@pinListCons RState T.I) := by
  unfold pinListCons; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_pinListCons)

/-! ## The level and constant walks -/

theorem dkx_allLevelParamsDefinedGoSh (params : List ConLeche.Name) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DKX (@allLevelParamsDefinedGoSh RState T.I params memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold allLevelParamsDefinedGoSh; dkY
  | succ fuel ih => intro memo h; unfold allLevelParamsDefinedGoSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_allLevelParamsDefinedGoSh)

theorem dkx_allLevelParamsDefined (lps : List Handle) (e : Handle) :
    DKX (@allLevelParamsDefined RState T.I lps e) := by
  unfold allLevelParamsDefined; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_allLevelParamsDefined)

theorem dkx_constsResolveSh (fe : EnvV) :
    ∀ (fuel : Nat) (h : Handle), DKX (@constsResolveSh RState T.I fe fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; unfold constsResolveSh; dkY
  | succ fuel ih => intro h; unfold constsResolveSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_constsResolveSh)

theorem dkx_constsResolveFGoSh (fe : EnvV) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DKX (@constsResolveFGoSh RState T.I fe memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold constsResolveFGoSh; dkY
  | succ fuel ih => intro memo h; unfold constsResolveFGoSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_constsResolveFGoSh)

theorem dkx_constsResolveFFast (fe : EnvV) (e : Handle) :
    DKX (@constsResolveFFast RState T.I fe e) := by
  unfold constsResolveFFast; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_constsResolveFFast)

theorem dkx_fvarTypeDs : ∀ l : List Handle, DKX (@fvarTypeDs RState T.I l) := by
  intro l
  induction l with
  | nil => unfold fvarTypeDs; dkY
  | cons h hs ih => unfold fvarTypeDs; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fvarTypeDs)

theorem instList_keepsDecl (p : MemoPolicy) (args : Array Handle) : ∀ (k : Nat) (h : Handle),
    (∀ (d : Nat) (s : WS) (r : Handle) (s' : WS) (D : Store),
      instListGo p args k h d s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) ∧
    (∀ (d : Nat) (s : WS) (r : Handle) (s' : WS) (D : Store),
      instListEnter p args k h d s = some (r, s') → ExtTop D s.st → ExtTop D s'.st) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | ind h ihh =>
  have ihk' : ∀ {j m d s r s' D}, instListGo p args j m d s = some (r, s') → j < k →
      ExtTop D s.st → ExtTop D s'.st :=
    fun hr hj hD => (ihk _ hj _).1 _ _ _ _ _ hr hD
  have ihh' : ∀ {m d s r s' D}, instListEnter p args k m d s = some (r, s') → m < h →
      ExtTop D s.st → ExtTop D s'.st :=
    fun hr hm hD => (ihh _ hm).2 _ _ _ _ _ hr hD
  have ihb : ∀ {m d s r s' D},
      (if d < satLbr then instListEnter p args k m (d + 1) s else some (m, s)) = some (r, s') → m < h →
      ExtTop D s.st → ExtTop D s'.st := by
    intro m d s r s' D hr hm hD
    split at hr
    · exact ihh' hr hm hD
    · cases hr; exact hD
  have hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS) (D : Store),
      instListGo p args k h d s = some (r, s') → ExtTop D s.st → ExtTop D s'.st := by
    intro d s r s' D hr hD
    rw [instListGo] at hr
    repeat' (first
      | (refine wM hr hD ?_; intro _ _ hr; try dsimp only at hr)
      | (cases hr; done)
      | (split at hr)
      | (dsimp only at hr))
    all_goals (try cases hr)
    all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wI, wB, wR, sI, sLs, sLm, sLi, sLl])
  refine ⟨hgo, ?_⟩
  intro d s r s' D hr hD
  rw [instListEnter] at hr
  split at hr
  · cases hr; exact hD
  · exact hgo _ _ _ _ _ hr hD

theorem instListW_keepsDecl {p : MemoPolicy} {st st' : Store} {e r : Handle} {vs : Array Handle}
    {d : Nat} (hr : instListW p st e vs d = some (r, st')) : ExtTop st st' := by
  unfold instListW at hr
  repeat' (first | (cases hr; done) | (split at hr))
  all_goals (try cases hr)
  all_goals (first | exact ExtTop.refl _ | exact (instList_keepsDecl p vs vs.size e).1 _ _ _ _ _ (by assumption) (ExtTop.refl _))

theorem dkx_instantiateListFastSh (fuel : Nat) (e : Handle) (vs : Array Handle) (d : Nat) :
    DKX (@instantiateListFastSh RState T.I fuel e vs d) :=
  dkx_storeW T _ fun _ _ _ hr => instListW_keepsDecl hr
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_instantiateListFastSh)

/-! ## The `Π` openers -/

theorem dkx_openPisRawGoSh : ∀ (n : Nat) (acc : Array Handle) (h i : Nat),
    DKX (@openPisRawGoSh RState T.I acc n h i) := by
  intro n
  induction n with
  | zero => intro acc h i; unfold openPisRawGoSh; dkY
  | succ n ih => intro acc h i; unfold openPisRawGoSh; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_openPisRawGoSh)

/-- The wrapper: the raw
loop, then a pure answer. -/
theorem dkx_openPisAtFvarsF (n : Nat) (e : Handle) (i : Nat) :
    DKX (@openPisAtFvarsF RState T.I n e i) := by
  unfold openPisAtFvarsF; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_openPisAtFvarsF)

theorem dkx_instPisWith : ∀ (args : List Handle) (e : Handle),
    DKX (@instPisWith RState T.I args e) := by
  intro args
  induction args with
  | nil => intro e; unfold instPisWith; dkY
  | cons a args ih => intro e; unfold instPisWith; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_instPisWith)

/-! ## The nesting occurrence walk -/

theorem dkx_nestOccGo (names : List Handle) (lo hi : Nat) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DKX (@nestOccGo RState T.I names lo hi memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold nestOccGo; dkY
  | succ fuel ih => intro memo h; unfold nestOccGo; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestOccGo)

theorem dkx_nestOcc (names : List Handle) (lo hi : Nat) (e : Handle) :
    DKX (@nestOcc RState T.I names lo hi e) := by
  unfold nestOcc; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_nestOcc)

theorem dkx_leqLH (u v : Handle) : DKX (leqLH u v) := by
  unfold leqLH
  exact DKX.bind (Levels.simplifyLH_dkX u) fun u' =>
    DKX.bind (Levels.simplifyLH_dkX v) fun v' => Levels.leqSplit_dkX _ _ _

theorem dkx_lvlEqQ (u v : Handle) : DKX (@Ind.lvlEq? RState T.I u v) := by
  unfold Ind.lvlEq?
  rw [T.isEquivL_eq]
  exact Levels.isEquivLH_dkX u v
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_lvlEqQ)

theorem dkx_lvlLeqQ (u v : Handle) : DKX (@Ind.lvlLeq? RState T.I u v) := by
  unfold Ind.lvlLeq?
  rw [T.leqL_eq]
  exact dkx_leqLH u v
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_lvlLeqQ)

theorem dkx_liftFueled {α : Type} (what : String) (o : Option α) :
    DKX (Ind.liftFueled (σ := RState) what o) := by
  unfold Ind.liftFueled; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_liftFueled)

/-- The tier's level comparison is M3k's `isEquivLH` (`TierI.isEquivL_eq`), which extends the store
(`Levels.isEquivLH_dkX`). -/
theorem dkx_isEquivL (u v : Handle) : DKX (@IndCtx.isEquivL RState T.I u v) := by
  rw [show (@IndCtx.isEquivL RState T.I u v) = isEquivLH u v from T.isEquivL_eq u v]
  exact Levels.isEquivLH_dkX u v

/-- `lvlsEqH?`: the list walk over the tier's comparison. -/
theorem dkx_lvlsEqH : ∀ (us vs : List Handle), DKX (@Ind.lvlsEqH? RState T.I us vs) := by
  intro us
  induction us with
  | nil => intro vs; cases vs <;> (unfold Ind.lvlsEqH?; dkY)
  | cons u us ih =>
    intro vs
    cases vs <;> (unfold Ind.lvlsEqH?; dkY)
    all_goals first | exact dkx_isEquivL T _ _ | exact ih _
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_lvlsEqH)

/-- `lvlsEq?`: a list view, then `lvlsEqH?`. -/
theorem dkx_lvlsEqQ (hT : KeepsExtTop T) (us vs : Handle) : DKX (@Ind.lvlsEq? RState T.I us vs) := by
  unfold Ind.lvlsEq?; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_lvlsEqQ)

theorem dkx_lvlEq (hT : KeepsExtTop T) : ∀ (fuel : Nat) (a b : Handle),
    DKX (@lvlEq RState T.I fuel a b) := by
  intro fuel
  induction fuel with
  | zero => intro a b; unfold lvlEq; dkY
  | succ fuel ih => intro a b; unfold lvlEq; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_lvlEq)

/-! ## The structure spines -/

theorem dkx_paramLevels_go : ∀ (lps : List Handle), DKX (@paramLevels.go RState T.I lps) := by
  intro lps
  induction lps with
  | nil => unfold paramLevels.go; dkY
  | cons n ns ih => unfold paramLevels.go; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_paramLevels_go)

theorem dkx_paramLevels (hT : KeepsExtTop T) (lps : List Handle) : DKX (@paramLevels RState T.I lps) := by
  unfold paramLevels; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_paramLevels)

theorem dkx_structPsAt_go (o nP : Nat) : ∀ (n k : Nat),
    DKX (@structPsAt.go RState T.I o nP n k) := by
  intro n
  induction n with
  | zero => intro k; unfold structPsAt.go; dkY
  | succ n ih => intro k; unfold structPsAt.go; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structPsAt_go)

theorem dkx_structPsAt (o nP : Nat) : DKX (@structPsAt RState T.I o nP) := by
  unfold structPsAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structPsAt)

theorem dkx_structCtorResidOk (hT : KeepsExtTop T) (Ty : Handle) (lps : List Handle)
    (nP o nIdx : Nat) (cbody : Handle) :
    DKX (@structCtorResidOk RState T.I Ty lps nP o nIdx cbody) := by
  unfold structCtorResidOk; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structCtorResidOk)

/-! ## The pre-block resolution checks -/

theorem dkx_fieldDomsResolve (fe₀ : EnvV) : ∀ l : List Handle,
    DKX (@fieldDomsResolve RState T.I fe₀ l) := by
  intro l
  induction l with
  | nil => unfold fieldDomsResolve; dkY
  | cons x xs ih => unfold fieldDomsResolve; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_fieldDomsResolve)

theorem dkx_idxArgsResolve (fe₀ : EnvV) : ∀ l : List Handle,
    DKX (@idxArgsResolve RState T.I fe₀ l) := by
  intro l
  induction l with
  | nil => unfold idxArgsResolve; dkY
  | cons e es ih => unfold idxArgsResolve; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_idxArgsResolve)

theorem dkx_throwE {α : Type} (e : Exit) : DKX (throw e : StateT RState (Except Exit) α) :=
  Levels.DKX_throw (st := RState.store) e

theorem dkx_ensureSortK (hT : KeepsExtTop T) (fe : EnvV) (d : Nat) (i : Handle) :
    DKX (ensureSortK (T.K fe ConLecheX86.Prove.F7.fuelTop false) d i) := by
  unfold ensureSortK
  refine DKX.bind (fun σ v σ' h => (hT.1 fe ConLecheX86.Prove.F7.fuelTop false).2.2.1 d i σ v σ' h)
    (fun w => ?_)
  refine DKX.bind (Levels.DKX_get (st := RState.store)) (fun s => ?_)
  split
  · exact DKX.pure _
  · exact dkx_throwE _
  · exact dkx_throwE _

theorem dkx_ensureSortCore (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat)
    (e : Handle) : DKX (@Ind.ensureSortCore RState T.I mode fe fuel d e) := by
  unfold Ind.ensureSortCore
  rw [T.ensureSort_eq]
  exact dkx_ensureSortK T hT fe d e
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_ensureSortCore)

/-! ## The field and constructor stages -/

theorem dkx_checkStructDomsAt (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (off : Nat)
    (fvs doms : List Handle) : ∀ j : Nat,
    DKX (@checkStructDomsAt RState T.I mode fe off fvs doms j) := by
  intro j
  induction j with
  | zero => unfold checkStructDomsAt; dkY
  | succ j ih => unfold checkStructDomsAt; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkStructDomsAt)

theorem dkx_checkStructFieldSortsI (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV)
    (isProp large : Bool) (sh : Handle) (nP : Nat) (fvs idxArgs : List Handle) : ∀ j : Nat,
    DKX (@checkStructFieldSortsI RState T.I mode fe isProp large sh nP fvs idxArgs j) := by
  intro j
  induction j with
  | zero => unfold checkStructFieldSortsI; dkY
  | succ j ih => unfold checkStructFieldSortsI; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkStructFieldSortsI)

theorem dkx_checkSumCtor (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (Ty : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool) (cvC : CValH)
    (nF : Nat) (cvTa : CValH) :
    DKX (@checkSumCtor RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvC nF cvTa) := by
  unfold checkSumCtor; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkSumCtor)

theorem dkx_checkSumCtors (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (Ty : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool) (cvTa : CValH) :
    ∀ cs : List (CValH × Nat),
    DKX (@checkSumCtors RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvTa cs) := by
  intro cs
  induction cs with
  | nil => unfold checkSumCtors; dkY
  | cons c cs ih => unfold checkSumCtors; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkSumCtors)

theorem dkx_checkBlockCtors (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV)
    (p : BlockShape) : ∀ ms : List MemberShape,
    DKX (@checkBlockCtors RState T.I mode fe₀ fe p ms) := by
  intro ms
  induction ms with
  | nil => unfold checkBlockCtors; dkY
  | cons m rest ih => unfold checkBlockCtors; dkY
scoped macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_checkBlockCtors)
