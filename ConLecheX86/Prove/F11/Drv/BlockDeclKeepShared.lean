import ConLecheX86.Prove.F11.Drv.ReduceMembersDeclKeep
import ConLecheX86.Prove.F11.DgenDeclKeepB
import ConLecheX86.Prove.F11.Blk.ReadBlockDecl
import ConLecheX86.Prove.F11.Drv.PrefixBindersDeclKeep
import ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Drv.DeclKeepShared

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA
open ConLecheX86.Prove.F11.Drv.DeclKeepRM

variable (T : TierI)

theorem dk_of_declKeep {α : Type} {m : AM RState α} (h : @EnvKeepRead.DeclKeep RState T.I α m) : DK m :=
  fun s s' a hr => by
    have := h s a s' hr
    rwa [T.store_eq, T.store_eq] at this

theorem dk_of_dkp {α : Type} {m : AM RState α}
    (h : @DgenDeclKeepB.DKP RState α (@IndCtx.store RState T.I) m) : DK m :=
  fun σ v σ' hr => DgenDeclKeepB.dk_of_T T h hr

theorem tierStLaws : @ConLecheX86.Link.Rerun.StLaws RState T.I :=
  ConLecheX86.Prove.F11.Blk.ReadBlockDecl.stLaws_T T

include T in
/-- A run that does not touch the state at all keeps the three numbers: `EnvKeepRead.declKeep_of_stateSame`
through the bridge. Used for every reader `EnvKeepRead` states as `StateSame`. -/
theorem dk_of_stateSame {α : Type} {m : AM RState α}
    (h : @EnvKeepRead.StateSame RState α m) : DK m :=
  dk_of_declKeep T (@EnvKeepRead.declKeep_of_stateSame RState T.I α m h)

theorem dk_unwrapOr {α : Type} (o : Option α) (e : CheckError) :
    DK (unwrapOr (σ := RState) o e) := by
  unfold unwrapOr
  cases o with
  | none => exact DK.fail _
  | some a => exact DK.pure _
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_unwrapOr)

/-! ## The arena reads -/

theorem dk_readLevelsM (h : Handle) : DK (@Ind.readLevelsM RState T.I h) := by
  unfold Ind.readLevelsM; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_readLevelsM)

theorem dk_readNameM (h : Handle) : DK (@Ind.readNameM RState T.I h) := by
  unfold Ind.readNameM; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_readNameM)

theorem dk_inferTypeCore (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat)
    (e : Handle) : DK (@Ind.inferTypeCore RState T.I mode fe fuel d e) := by
  intro σ v σ' h
  have h' : (T.K fe fuelTop false).infer d e σ = .ok (v, σ') := by
    rw [← T.infer_eq]; exact h
  exact (hT.1 fe fuelTop false).1 d e σ v σ' h'
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_inferTypeCore)

theorem dk_viewApp (h : Handle) : DK (@Ind.viewApp RState T.I h) :=
  dk_of_stateSame T (@EnvKeepRead.stateSame_viewApp RState T.I h)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewApp)

theorem dk_viewBVar (h : Handle) : DK (@Ind.viewBVar RState T.I h) := by
  unfold Ind.viewBVar; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewBVar)

theorem dk_viewConst (h : Handle) : DK (@Ind.viewConst RState T.I h) :=
  dk_of_stateSame T (@EnvKeepRead.stateSame_viewConst RState T.I h)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewConst)

theorem dk_viewFVarIdx (h : Handle) : DK (@Ind.viewFVarIdx RState T.I h) :=
  dk_of_stateSame T (@EnvKeepRead.stateSame_viewFVarIdx RState T.I h)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewFVarIdx)

theorem dk_viewFVarTy (h : Handle) : DK (@Ind.viewFVarTy RState T.I h) :=
  DeclKeepPB.dk_viewFVarTy T h
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewFVarTy)

theorem dk_viewLet (h : Handle) : DK (@Ind.viewLet RState T.I h) := by
  unfold Ind.viewLet; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewLet)

theorem dk_viewProj (h : Handle) : DK (@Ind.viewProj RState T.I h) := by
  unfold Ind.viewProj; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_viewProj)

/-! ## The read-only walks -/

theorem dk_getAppFn (fuel : Nat) (h : Handle) : DK (@getAppFn RState T.I fuel h) :=
  dk_of_stateSame T (@EnvKeepRead.stateSame_getAppFn RState T.I fuel h)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_getAppFn)

theorem dk_getAppArgs (fuel : Nat) (h : Handle) : DK (@getAppArgs RState T.I fuel h) :=
  dk_of_stateSame T (@EnvKeepRead.stateSame_getAppArgs RState T.I fuel h)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_getAppArgs)

theorem dk_stripPis : ∀ (fuel : Nat) (h : Handle), DK (@stripPis RState T.I fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; unfold stripPis; dkA
  | succ fuel ih => intro h; unfold stripPis; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_stripPis)

theorem dk_fvarTypeD (h : Handle) : DK (@fvarTypeD RState T.I h) :=
  DeclKeepPB.dk_fvarTypeD T h
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_fvarTypeD)

theorem dk_bvarBoundGoSh (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle) :
    DK (@bvarBoundGoSh RState T.I memo fuel h) :=
  dk_of_dkp T (@DgenDeclKeepB.bvarBoundGoSh_dk RState T.I fuel memo h)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_bvarBoundGoSh)

theorem dk_fvarRangeGoSh (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle) :
    DK (@fvarRangeGoSh RState T.I memo fuel h) :=
  dk_of_dkp T (@DgenDeclKeepB.fvarRangeGoSh_dk RState T.I fuel memo h)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_fvarRangeGoSh)

theorem dk_bvarB (fuel : Nat) (e : Handle) : DK (@bvarB RState T.I fuel e) :=
  dk_of_dkp T (@DgenDeclKeepB.bvarB_dk RState T.I fuel e)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_bvarB)

theorem dk_fvarB (fuel : Nat) (e : Handle) : DK (@fvarB RState T.I fuel e) :=
  dk_of_dkp T (@DgenDeclKeepB.fvarB_dk RState T.I fuel e)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_fvarB)

theorem dk_zeroLevel : DK (@zeroLevel RState T.I) :=
  DeclKeepPB.dk_zeroLevel T
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_zeroLevel)

/-! ## The binder walks -/

theorem dk_piBinders (fuel : Nat) (h : Handle) : DK (@piBinders RState T.I fuel h) :=
  dk_of_stateSame T (@EnvKeepRead.stateSame_piBinders RState T.I fuel h)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_piBinders)

theorem dk_pinStringOfByteArray : DK (@pinStringOfByteArray RState T.I) := by
  unfold pinStringOfByteArray; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinStringOfByteArray)

theorem dk_pinByteArrayMk : DK (@pinByteArrayMk RState T.I) := by
  unfold pinByteArrayMk; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinByteArrayMk)

theorem dk_pinArrayMk : DK (@pinArrayMk RState T.I) := by
  unfold pinArrayMk; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinArrayMk)

theorem dk_pinUInt8OfNat : DK (@pinUInt8OfNat RState T.I) := by
  unfold pinUInt8OfNat; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinUInt8OfNat)

theorem dk_pinListNil : DK (@pinListNil RState T.I) := by
  unfold pinListNil; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinListNil)

theorem dk_pinListCons : DK (@pinListCons RState T.I) := by
  unfold pinListCons; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_pinListCons)

/-! ## The level and constant walks -/

theorem dk_allLevelParamsDefinedGoSh (params : List ConLeche.Name) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DK (@allLevelParamsDefinedGoSh RState T.I params memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold allLevelParamsDefinedGoSh; dkA
  | succ fuel ih => intro memo h; unfold allLevelParamsDefinedGoSh; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_allLevelParamsDefinedGoSh)

theorem dk_allLevelParamsDefined (lps : List Handle) (e : Handle) :
    DK (@allLevelParamsDefined RState T.I lps e) := by
  unfold allLevelParamsDefined; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_allLevelParamsDefined)

theorem dk_constsResolveSh (fe : EnvV) :
    ∀ (fuel : Nat) (h : Handle), DK (@constsResolveSh RState T.I fe fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro h; unfold constsResolveSh; dkA
  | succ fuel ih => intro h; unfold constsResolveSh; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_constsResolveSh)

theorem dk_constsResolveFGoSh (fe : EnvV) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DK (@constsResolveFGoSh RState T.I fe memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold constsResolveFGoSh; dkA
  | succ fuel ih => intro memo h; unfold constsResolveFGoSh; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_constsResolveFGoSh)

theorem dk_constsResolveFFast (fe : EnvV) (e : Handle) :
    DK (@constsResolveFFast RState T.I fe e) := by
  unfold constsResolveFFast; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_constsResolveFFast)

theorem dk_fvarTypeDs : ∀ l : List Handle, DK (@fvarTypeDs RState T.I l) := by
  intro l
  induction l with
  | nil => unfold fvarTypeDs; dkA
  | cons h hs ih => unfold fvarTypeDs; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_fvarTypeDs)

theorem instList_keepsDecl (p : MemoPolicy) (args : Array Handle) : ∀ (k : Nat) (h : Handle),
    (∀ (d : Nat) (s : WS) (r : Handle) (s' : WS) (D : Flags),
      instListGo p args k h d s = some (r, s') → flags s.st = D → flags s'.st = D) ∧
    (∀ (d : Nat) (s : WS) (r : Handle) (s' : WS) (D : Flags),
      instListEnter p args k h d s = some (r, s') → flags s.st = D → flags s'.st = D) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | ind h ihh =>
  have ihk' : ∀ {j m d s r s' D}, instListGo p args j m d s = some (r, s') → j < k →
      flags s.st = D → flags s'.st = D :=
    fun hr hj hD => (ihk _ hj _).1 _ _ _ _ _ hr hD
  have ihh' : ∀ {m d s r s' D}, instListEnter p args k m d s = some (r, s') → m < h →
      flags s.st = D → flags s'.st = D :=
    fun hr hm hD => (ihh _ hm).2 _ _ _ _ _ hr hD
  have ihb : ∀ {m d s r s' D},
      (if d < satLbr then instListEnter p args k m (d + 1) s else some (m, s)) = some (r, s') → m < h →
      flags s.st = D → flags s'.st = D := by
    intro m d s r s' D hr hm hD
    split at hr
    · exact ihh' hr hm hD
    · cases hr; exact hD
  have hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS) (D : Flags),
      instListGo p args k h d s = some (r, s') → flags s.st = D → flags s'.st = D := by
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
    {d : Nat} (hr : instListW p st e vs d = some (r, st')) : DeclFlags st st' := by
  unfold instListW at hr
  repeat' (first | (cases hr; done) | (split at hr))
  all_goals (try cases hr)
  all_goals (first | rfl | exact (instList_keepsDecl p vs vs.size e).1 _ _ _ _ _ (by assumption) rfl)

theorem dk_instantiateListFastSh (fuel : Nat) (e : Handle) (vs : Array Handle) (d : Nat) :
    DK (@instantiateListFastSh RState T.I fuel e vs d) :=
  dk_storeW T _ fun _ _ _ hr => instListW_keepsDecl hr
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_instantiateListFastSh)

/-! ## The `Π` openers -/

theorem dk_openPisRawGoSh (n : Nat) (acc : Array Handle) (h i : Nat) :
    DK (@openPisRawGoSh RState T.I acc n h i) :=
  dk_of_declKeep T (@EnvKeepRead.declKeep_openPisRawGoSh RState T.I (tierStLaws T) n acc h i)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_openPisRawGoSh)

theorem dk_openPisAtFvarsF (n : Nat) (e : Handle) (i : Nat) :
    DK (@openPisAtFvarsF RState T.I n e i) :=
  ConLecheX86.Prove.F11.Drv.OpenPisDeclKeep.dk_openPisAtFvarsF T n e i
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_openPisAtFvarsF)

theorem dk_instPisWith : ∀ (args : List Handle) (e : Handle),
    DK (@instPisWith RState T.I args e) := by
  intro args
  induction args with
  | nil => intro e; unfold instPisWith; dkA
  | cons a args ih => intro e; unfold instPisWith; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_instPisWith)

/-! ## The nesting occurrence walk -/

theorem dk_nestOccGo (names : List Handle) (lo hi : Nat) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Bool) (h : Handle),
      DK (@nestOccGo RState T.I names lo hi memo fuel h) := by
  intro fuel
  induction fuel with
  | zero => intro memo h; unfold nestOccGo; dkA
  | succ fuel ih => intro memo h; unfold nestOccGo; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestOccGo)

theorem dk_nestOcc (names : List Handle) (lo hi : Nat) (e : Handle) :
    DK (@nestOcc RState T.I names lo hi e) := by
  unfold nestOcc; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_nestOcc)

theorem dk_leqLH (u v : Handle) : DK (leqLH u v) := by
  unfold leqLH
  exact DK.bind (DgenDeclKeepB.simplifyLH_dk u) fun u' =>
    DK.bind (DgenDeclKeepB.simplifyLH_dk v) fun v' =>
      DK.bind (fun _ _ _ h => by cases h; rfl) fun _ => DK.ite (DK.pure _) (DgenDeclKeepB.leqSplit_dk _ _ _)

theorem dk_lvlEqQ (u v : Handle) : DK (@Ind.lvlEq? RState T.I u v) := by
  unfold Ind.lvlEq?
  rw [T.isEquivL_eq]
  exact DgenDeclKeepB.isEquivLH_dk u v
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_lvlEqQ)

theorem dk_lvlLeqQ (u v : Handle) : DK (@Ind.lvlLeq? RState T.I u v) := by
  unfold Ind.lvlLeq?
  rw [T.leqL_eq]
  exact dk_leqLH u v
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_lvlLeqQ)

theorem dk_liftFueled {α : Type} (what : String) (o : Option α) :
    DK (Ind.liftFueled (σ := RState) what o) := by
  unfold Ind.liftFueled; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_liftFueled)

theorem dk_lvlsEqQ (hT : KeepsFlags T) (us vs : Handle) : DK (@Ind.lvlsEq? RState T.I us vs) :=
  dk_of_dkp T (@DgenDeclKeepB.lvlsEq_dk RState T.I (DgenDeclKeepB.law_T T hT) us vs)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_lvlsEqQ)

theorem dk_lvlEq (hT : KeepsFlags T) : ∀ (fuel : Nat) (a b : Handle),
    DK (@lvlEq RState T.I fuel a b) := by
  intro fuel
  induction fuel with
  | zero => intro a b; unfold lvlEq; dkA
  | succ fuel ih => intro a b; unfold lvlEq; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_lvlEq)

/-! ## The structure spines -/

theorem dk_paramLevels (hT : KeepsFlags T) (lps : List Handle) : DK (@paramLevels RState T.I lps) :=
  dk_of_dkp T (@DgenDeclKeepB.paramLevels_dk RState T.I (DgenDeclKeepB.law_T T hT) lps)
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_paramLevels)

theorem dk_structPsAt_go (o nP : Nat) : ∀ (n k : Nat),
    DK (@structPsAt.go RState T.I o nP n k) := by
  intro n
  induction n with
  | zero => intro k; unfold structPsAt.go; dkA
  | succ n ih => intro k; unfold structPsAt.go; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_structPsAt_go)

theorem dk_structPsAt (o nP : Nat) : DK (@structPsAt RState T.I o nP) := by
  unfold structPsAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_structPsAt)

theorem dk_structCtorResidOk (hT : KeepsFlags T) (Ty : Handle) (lps : List Handle)
    (nP o nIdx : Nat) (cbody : Handle) :
    DK (@structCtorResidOk RState T.I Ty lps nP o nIdx cbody) := by
  unfold structCtorResidOk; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_structCtorResidOk)

/-! ## The pre-block resolution checks -/

theorem dk_fieldDomsResolve (fe₀ : EnvV) : ∀ l : List Handle,
    DK (@fieldDomsResolve RState T.I fe₀ l) := by
  intro l
  induction l with
  | nil => unfold fieldDomsResolve; dkA
  | cons x xs ih => unfold fieldDomsResolve; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_fieldDomsResolve)

theorem dk_idxArgsResolve (fe₀ : EnvV) : ∀ l : List Handle,
    DK (@idxArgsResolve RState T.I fe₀ l) := by
  intro l
  induction l with
  | nil => unfold idxArgsResolve; dkA
  | cons e es ih => unfold idxArgsResolve; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_idxArgsResolve)

theorem dk_throwE {α : Type} (e : Exit) : DK (throw e : StateT RState (Except Exit) α) :=
  DgenDeclKeepB.DKP_throw (st := RState.store) e

theorem dk_ensureSortK (hT : KeepsFlags T) (fe : EnvV) (d : Nat) (i : Handle) :
    DK (ensureSortK (T.K fe ConLecheX86.Prove.F7.fuelTop false) d i) := by
  unfold ensureSortK
  refine DK.bind (fun σ v σ' h => (hT.1 fe ConLecheX86.Prove.F7.fuelTop false).2.2 d i σ v σ' h)
    (fun w => ?_)
  refine DK.bind (DgenDeclKeepB.DKP_get (st := RState.store)) (fun s => ?_)
  split
  · exact DK.pure _
  · exact dk_throwE _
  · exact dk_throwE _

theorem dk_ensureSortCore (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (fuel d : Nat)
    (e : Handle) : DK (@Ind.ensureSortCore RState T.I mode fe fuel d e) := by
  unfold Ind.ensureSortCore
  rw [T.ensureSort_eq]
  exact dk_ensureSortK T hT fe d e
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_ensureSortCore)

/-! ## The field and constructor stages -/

theorem dk_checkStructDomsAt (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV) (off : Nat)
    (fvs doms : List Handle) : ∀ j : Nat,
    DK (@checkStructDomsAt RState T.I mode fe off fvs doms j) := by
  intro j
  induction j with
  | zero => unfold checkStructDomsAt; dkA
  | succ j ih => unfold checkStructDomsAt; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkStructDomsAt)

theorem dk_checkStructFieldSortsI (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe : EnvV)
    (isProp large : Bool) (sh : Handle) (nP : Nat) (fvs idxArgs : List Handle) : ∀ j : Nat,
    DK (@checkStructFieldSortsI RState T.I mode fe isProp large sh nP fvs idxArgs j) := by
  intro j
  induction j with
  | zero => unfold checkStructFieldSortsI; dkA
  | succ j ih => unfold checkStructFieldSortsI; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkStructFieldSortsI)

theorem dk_checkSumCtor (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (Ty : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool) (cvC : CValH)
    (nF : Nat) (cvTa : CValH) :
    DK (@checkSumCtor RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvC nF cvTa) := by
  unfold checkSumCtor; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkSumCtor)

theorem dk_checkSumCtors (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (Ty : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool) (cvTa : CValH) :
    ∀ cs : List (CValH × Nat),
    DK (@checkSumCtors RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvTa cs) := by
  intro cs
  induction cs with
  | nil => unfold checkSumCtors; dkA
  | cons c cs ih => unfold checkSumCtors; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkSumCtors)

theorem dk_checkBlockCtors (hT : KeepsFlags T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV)
    (p : BlockShape) : ∀ ms : List MemberShape,
    DK (@checkBlockCtors RState T.I mode fe₀ fe p ms) := by
  intro ms
  induction ms with
  | nil => unfold checkBlockCtors; dkA
  | cons m rest ih => unfold checkBlockCtors; dkA
scoped macro_rules | `(tactic| dkA_known) => `(tactic| apply dk_checkBlockCtors)

end ConLecheX86.Prove.F11.Drv.DeclKeepShared
