import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Prove.F11.KnotKeepBodies
import ConLecheX86.Prove.F11.KnotKeepM3a
import ConLecheX86.Prove.F11.KnotKeepIota
import ConLecheX86.Compose.Values.StepKeepsDecl
import ConLecheX86.F2.Models.Strict
import ConLecheX86.F2.Models.Bodies
import ConLecheX86.Hand.Prove.F11.KnotKeepWhnfCoreP
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepM3a
open ConLecheX86.Prove.F11.KnotKeepM3aShared
open ConLecheX86.Prove.F11.KnotKeepPropPW
open ConLecheX86.Prove.F11.KnotKeepIota
open ConLecheX86.Prove.F11.KnotKeepWhnfCore
open ConLecheX86.Prove.F11.KnotKeepDefeq

namespace ConLecheX86.F2.Compose.Values.KeepsU5

theorem kDeclKeep_lamDomSH (d : Nat) (fvs : Array H) (a : H) (j : Nat) : KDeclKeep (lamDomSH d fvs a j) := by
  unfold lamDomSH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · exact kDeclKeep_pure _
  · split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun v => ?_)
      split
      · exact kDeclKeep_closeH _ _ _ _
      · exact kDeclKeep_throw _
    · exact kDeclKeep_throw _

theorem kDeclKeep_inferLamsOutSH (d : Nat) (fvs : Array H) :
    ∀ (stk : List H) (j : Nat) (cur : H), KDeclKeep (inferLamsOutSH d fvs stk j cur)
  | [], _, _ => by unfold inferLamsOutSH; exact kDeclKeep_pure _
  | _ :: rest, j, _ => by
    unfold inferLamsOutSH
    refine kDeclKeep_bind (kDeclKeep_lamDomSH _ _ _ _) (fun tyAbs => ?_)
    refine kDeclKeep_bind (kDeclKeep_mkE _) (fun node => ?_)
    exact kDeclKeep_inferLamsOutSH d fvs rest (j - 1) node

theorem kDeclKeep_inferLamsLeafSH {K : KnotH} (hK : KnotKeeps K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : KDeclKeep (inferLamsLeafSH K d t n fvs stk) := by
  unfold inferLamsLeafSH
  refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kDeclKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine kDeclKeep_bind (kDeclKeep_closeH _ _ _ _) (fun cur => ?_)
  exact kDeclKeep_inferLamsOutSH d fvs stk (n - 1) cur

theorem kDeclKeep_inferLamsSH {K : KnotH} (hK : KnotKeeps K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      KDeclKeep (inferLamsSH K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    unfold inferLamsSH; exact kDeclKeep_inferLamsLeafSH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    unfold inferLamsSH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kDeclKeep_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine kDeclKeep_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
      split
      · refine kDeclKeep_withOpen (fun fv => ?_)
        exact kDeclKeep_inferLamsSH hK d fuel _ _ _ _
      · exact kDeclKeep_failE _
    · exact kDeclKeep_inferLamsLeafSH hK d t n fvs stk

/-- The domain match reads the state and changes nothing. -/
theorem kStateSame_domMatchH (e : H) (vs : Array H) (t : H) : KStateSame (domMatchH e vs t) := by
  unfold domMatchH; exact kStateSame_get_pure _

/-- **The spine walk with the domain match declares nothing**, given the knot one level down. -/
theorem kDeclKeep_inferSpineDH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat)
    (as : List H) : ∀ (ty : H) (acc : Array H), KDeclKeep (inferSpineDH K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineDH]; exact kDeclKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineDH]
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (hK.infer depth a) (fun ta => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_domMatchH _ _ _)) (fun m => ?_)
      by_cases hm : m = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
        exact ih _ _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
        refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun dom' => ?_)
        refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
        by_cases hb : b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
          exact ih _ _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
          exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ty' => ?_)
      refine kDeclKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · refine kDeclKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a ta _) (fun b => ?_)
        by_cases hb : b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
          exact ih _ _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
          exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
      · exact kDeclKeep_failE _

/-- The count of a nest's binders only reads. -/
theorem kStateSame_nestLenH {pk : H → RM (Option H)} (hpk : ∀ a, KStateSame (pk a)) {pi : Bool} (fuel : Nat) (t : H) (n : Nat) : KStateSame (nestLenH pk pi fuel t n) :=
  fun _ _ _ h => ConLecheX86.Link.nestLenH_read (fun a s o s' h => hpk a s s' o h) fuel h

theorem kDeclKeep_inferBodySH {pk : H → RM (Option H)} (hpk : ∀ a, KStateSame (pk a)) {K : KnotH} (hK : KnotKeeps K) (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (depth : Nat) (e : H) :
    KDeclKeep (inferBodySH pk K fe depth e) := by
  unfold inferBodySH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kDeclKeep_bind (kDeclKeep_mkL _) (fun _ => kDeclKeep_mkE _)
  · split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_failE _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_unknownConstErrorH fe _))
        (fun err => ?_)
      exact kDeclKeep_failE _
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_lsLen _)) (fun usl => ?_)
      refine kDeclKeep_guard (fun _ => ?_)
      exact kDeclKeep_constTyAtFH fe (fun _ => kDeclKeep_constTyOfH fe hinst _ _) e
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_natLitH fe)) (fun b => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_get_pure _)) (fun m => ?_)
      split
      · exact kDeclKeep_failE _
      · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_nameNat fe)) (fun ni => ?_)
        refine kDeclKeep_bind kDeclKeep_lsNil (fun nil => ?_)
        exact kDeclKeep_mkE _
    · exact kDeclKeep_failE _
  · exact kDeclKeep_litTypeH fe _
  · refine kDeclKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kDeclKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kDeclKeep_withOpen (fun fv => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_nestLenH hpk _ _ _)) (fun n => ?_)
      exact kDeclKeep_inferPisH hK depth _ _ _ _ _
    · exact kDeclKeep_failE _
  · refine kDeclKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kDeclKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kDeclKeep_withOpen (fun fv => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_nestLenH hpk _ _ _)) (fun n => ?_)
      exact kDeclKeep_inferLamsSH hK depth _ _ _ _ _
    · exact kDeclKeep_failE _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kDeclKeep_bind (hK.infer depth hd) (fun tf => ?_)
    exact kDeclKeep_inferSpineDH hK fe depth _ _ _
  · exact kDeclKeep_inferProjH hK fe hinst depth _ _ _
  · refine kDeclKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kDeclKeep_bind (kDeclKeep_ensureSortH hK depth tty) (fun _ => ?_)
    refine kDeclKeep_bind (hK.infer depth _) (fun tv => ?_)
    refine kDeclKeep_bind (hK.defeq depth tv _) (fun b => ?_)
    refine kDeclKeep_guard (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_inst1H _ _ _) (fun ob => ?_)
    exact hK.infer depth ob
  · exact kDeclKeep_failE _

/-! ## The lambda with a wanted type, and the spine with its case -/

theorem kDeclKeep_lamWalkH (L : List H) : ∀ p : H, KDeclKeep (lamWalkH p L) := by
  induction L with
  | nil => intro p; rw [lamWalkH]; exact kDeclKeep_pure _
  | cons ty rest ih =>
    intro p
    rw [lamWalkH]
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE p)) (fun v => ?_)
    split
    · split
      · exact ih _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _

theorem kDeclKeep_lamCloseWH (d : Nat) (n : Nat) (fvs : Array H) (stk : List H) (bt : H) : KDeclKeep (lamCloseWH d n fvs stk bt) := by
  unfold lamCloseWH
  refine kDeclKeep_bind (kDeclKeep_closeH _ _ _ _) (fun cur => ?_)
  exact kDeclKeep_bind (kDeclKeep_inferLamsOutSH d fvs stk (n - 1) cur) (fun _ => kDeclKeep_pure _)

theorem kDeclKeep_lamWantH {K : KnotH} (hK : KnotKeeps K) (d : Nat) (P : H) (n : Nat) (fvs : Array H) (stk : List H) (bt p : H) :
    KDeclKeep (lamWantH K d P n fvs stk bt p) := by
  unfold lamWantH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (by unfold domMatchCallH; exact kStateSame_get_pure _)) (fun m => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun p' => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (hK.defeq (d + n) bt p') (fun b => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_lamCloseWH d n fvs stk bt

theorem kDeclKeep_inferLamsLeafWH {K : KnotH} (hK : KnotKeeps K) (d : Nat) (P t : H) (n : Nat) (fvs : Array H) (stk : List H) :
    KDeclKeep (inferLamsLeafWH K d P t n fvs stk) := by
  unfold inferLamsLeafWH
  refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kDeclKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  unfold lamLeafTailWH
  split
  · exact kDeclKeep_lamCloseWH d n fvs stk bt
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (by unfold noLooseH; exact kStateSame_get_pure _)) (fun m => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_lamWalkH _ _) (fun o => ?_)
      split
      · exact kDeclKeep_lamCloseWH d n fvs stk bt
      · exact kDeclKeep_lamWantH hK d P n fvs stk bt _
    · exact kDeclKeep_lamCloseWH d n fvs stk bt

theorem kDeclKeep_inferLamsWH {K : KnotH} (hK : KnotKeeps K) (d : Nat) (P : H) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H), KDeclKeep (inferLamsWH K d P fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    rw [inferLamsWH]; exact kDeclKeep_inferLamsLeafWH hK d P t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    rw [inferLamsWH]
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kDeclKeep_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine kDeclKeep_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
      split
      · refine kDeclKeep_withOpen (fun fv => ?_)
        exact kDeclKeep_inferLamsWH hK d P fuel _ _ _ _
      · exact kDeclKeep_failE _
    · exact kDeclKeep_inferLamsLeafWH hK d P t n fvs stk

/-- The kept type that a term was accepted at: its put. -/
theorem kDeclKeep_wantPutH (eager : Bool) (fe : EnvV) (a W : H) : KDeclKeep (wantPutH eager fe a W) := by
  unfold wantPutH wantPut1H
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_freshH fe a) (fun _ => kDeclKeep_modify (fun s => ?_))
      split
      · rw [show (RState.putWRaw s a W).store = s.store from ConLecheX86.Prove.F11.EnvKeepRead.Knot.store_xPut _ _ _]
      · rfl
  · exact kDeclKeep_pure _

theorem kDeclKeep_inferLamKH {eager : Bool} {fe : EnvV} {bodyW : Nat → H → H → RM (H × Bool)} (hb : ∀ d W a, KDeclKeep (bodyW d W a)) (d : Nat) (W a : H) :
    KDeclKeep (inferLamKH eager fe bodyW d W a) := by
  unfold inferLamKH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (by unfold wantGetH; exact kStateSame_get_pure _)) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (hb d W a) (fun r => ?_)
    split
    · exact kDeclKeep_bind (kDeclKeep_wantPutH _ _ _ _) (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_pure _

/-- `Bodies.inferW`: the lambda with a wanted type. -/
theorem kDeclKeep_inferLamWH {pk : H → RM (Option H)} (hpk : ∀ a, KStateSame (pk a)) {K : KnotH} (hK : KnotKeeps K) (d : Nat) (P e : H) :
    KDeclKeep (inferLamWH pk K d P e) := by
  unfold inferLamWH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (hK.infer d _) (fun tty => ?_)
    refine kDeclKeep_bind (hK.whnf d tty) (fun wtty => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kDeclKeep_withOpen (fun fv => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_nestLenH hpk _ _ _)) (fun n => ?_)
      exact kDeclKeep_inferLamsWH hK d P _ _ _ _ _
    · exact kDeclKeep_failE _
  · exact kDeclKeep_failE _

theorem kDeclKeep_lamArgH {probe : H → RM (Option H)} (hp : ∀ a, KDeclKeep (probe a)) (dom a : H) : KDeclKeep (lamArgH probe dom a) := by
  unfold lamArgH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE a)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (hp a) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE dom)) (fun w => ?_)
      split <;> exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

/-- The spine walk without the short ways. -/
theorem kDeclKeep_inferSpineEH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (as : List H) :
    ∀ (ty : H) (acc : Array H), KDeclKeep (inferSpineEH K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineEH]; exact kDeclKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineEH]
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (hK.infer depth a) (fun ta => ?_)
      refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun dom' => ?_)
      refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
      split
      · exact ih _ _
      · exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ty' => ?_)
      refine kDeclKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · refine kDeclKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun dom' => ?_)
        refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
        split
        · exact ih _ _
        · exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
      · exact kDeclKeep_failE _

/-- **The spine walk with the lambda's case**, given the knot one level down, the probe, the put and the body. -/
theorem kDeclKeep_inferSpineWH {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit} {bodyW : Nat → H → H → RM (H × Bool)}
    (hp : ∀ a, KDeclKeep (probe a)) (hq : ∀ a t, KDeclKeep (put a t)) (hb : ∀ d W a, KDeclKeep (bodyW d W a))
    {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (as : List H) :
    ∀ (ty : H) (acc : Array H), KDeclKeep (inferSpineWH on probe put bodyW K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineWH]; exact kDeclKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineWH]
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (by split <;> first | exact kDeclKeep_lamArgH hp _ _ | exact kDeclKeep_pure _) (fun w => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun dom' => ?_)
        refine kDeclKeep_bind (hb depth dom' a) (fun r => ?_)
        split
        · split
          · exact ih _ _
          · exact kDeclKeep_bind (hq _ _) (fun _ => ih _ _)
        · refine kDeclKeep_bind (hq _ _) (fun _ => ?_)
          refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a _ dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
      · refine kDeclKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_domMatchH _ _ _)) (fun m => ?_)
        split
        · exact ih _ _
        · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun dom' => ?_)
          refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ty' => ?_)
      refine kDeclKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_of_stateSame (by unfold noVarH; exact kStateSame_get_pure _)) (fun c => ?_)
        split
        case isFalse => exact kDeclKeep_inferSpineEH hK fe depth (a :: rest) _ _
        refine kDeclKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a ta _) (fun b => ?_)
        split
        · exact ih _ _
        · exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
      · exact kDeclKeep_failE _

/-- The arguments behind the head's type, by either walk. -/
theorem kDeclKeep_inferSpineAH {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit} {bodyW : Nat → H → H → RM (H × Bool)}
    (hp : ∀ a, KDeclKeep (probe a)) (hq : ∀ a t, KDeclKeep (put a t)) (hb : ∀ d W a, KDeclKeep (bodyW d W a))
    {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (e tf : H) (as : List H) :
    KDeclKeep (inferSpineAH on probe put bodyW K fe depth e tf as) := by
  unfold inferSpineAH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · exact kDeclKeep_inferSpineWH hp hq hb hK fe depth as tf _
  · exact kDeclKeep_inferSpineEH hK fe depth as tf _

/-- The nest of lets (`inferLetsH`). -/
theorem kDeclKeep_inferLetsH {K : KnotH} (hK : KnotKeeps K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (vs : Array H), KDeclKeep (inferLetsH K d fuel t vs)
  | 0, t, vs => by
    rw [inferLetsH]; unfold inferLetsLeafH
    exact kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ob => hK.infer d ob)
  | fuel + 1, t, vs => by
    rw [inferLetsH]
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kDeclKeep_bind (hK.infer d tyo) (fun tty => ?_)
      refine kDeclKeep_bind (kDeclKeep_ensureSortH hK d tty) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun vo => ?_)
      refine kDeclKeep_bind (hK.infer d vo) (fun tv => ?_)
      refine kDeclKeep_bind (hK.defeq d tv tyo) (fun b => ?_)
      split
      · exact kDeclKeep_inferLetsH hK d fuel _ _
      · exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => kDeclKeep_inferLetsH hK d fuel _ _)
    · unfold inferLetsLeafH
      exact kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ob => hK.infer d ob)

/-- The inference body at a let (`inferLetH`). -/
theorem kDeclKeep_inferLetH {K : KnotH} (hK : KnotKeeps K) (d : Nat) (ty v b : H) : KDeclKeep (inferLetH K d ty v b) := by
  have hr : KDeclKeep (viewE b >>= fun x => match x with
      | .letE _ _ _ => inferLetsH K d ConLeche.Cached.peelFuel b #[v]
      | _ => inst1H b v >>= fun ob => K.infer d ob) := by
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE b)) (fun x => ?_)
    split
    · exact kDeclKeep_inferLetsH hK d _ _ _
    · exact kDeclKeep_bind (kDeclKeep_inst1H _ _ _) (fun ob => hK.infer d ob)
  unfold inferLetH
  refine kDeclKeep_bind (hK.infer d ty) (fun tty => ?_)
  refine kDeclKeep_bind (kDeclKeep_ensureSortH hK d tty) (fun _ => ?_)
  refine kDeclKeep_bind (hK.infer d v) (fun tv => ?_)
  refine kDeclKeep_bind (hK.defeq d tv ty) (fun c => ?_)
  split
  · exact hr
  · exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => hr)

/-- `Bodies.infer` with the lambda's case (`inferSWB`). -/
theorem kDeclKeep_inferSWB (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeeps K) (d : Nat) (e : H) : KDeclKeep (inferSWB fe eager K d e) := by
  unfold inferSWB inferBodyWH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kDeclKeep_bind (hK.infer d hd) (fun tf => ?_)
    exact kDeclKeep_inferSpineAH (fun a => kDeclKeep_of_stateSame (by unfold keptTypeH; exact kStateSame_get_pure _))
      (fun a t => kDeclKeep_putUM fe eager .infer a t) (fun d W a => kDeclKeep_inferLamKH (fun d W a => kDeclKeep_inferLamWH (kStateSame_probeU _ _ _) hK d W a) d W a) hK fe d _ _ _
  · exact kDeclKeep_inferLetH hK d _ _ _
  · exact kDeclKeep_inferBodySH (kStateSame_probeU _ _ _) hK fe hinst d e

/-! ## The generic chain, for any proof-irrelevance test and lazy-delta step that declare nothing -/

section Generic

variable {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
variable {PI : Nat → H → H → RM Bool} {LDS : Nat → H → H → RM DeltaStepH}
include hK

theorem kDeclKeep_lazyDeltaReductionGH (hLDS : ∀ d a b, KDeclKeep (LDS d a b)) (depth : Nat) : ∀ (n : Nat) (a b : H),
    KDeclKeep (lazyDeltaReductionGH eager K fe LDS depth n a b) := by
  intro n
  induction n with
  | zero => intro a b; unfold lazyDeltaReductionGH; exact kDeclKeep_throw _
  | succ n ih =>
    intro a b
    unfold lazyDeltaReductionGH
    refine kDeclKeep_bind (kDeclKeep_defeqOffsetH hK fe depth a b) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_hasFvarH a)) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_hasFvarH b)) (fun _ => ?_)
      refine kDeclKeep_bind ?_ (fun o₁ => ?_)
      · refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
        exact kDeclKeep_reduceNatH hK _ _ _
      · split
        · exact kDeclKeep_bind (hK.defeq _ _ _) (fun _ => kDeclKeep_pure _)
        · refine kDeclKeep_bind ?_ (fun o₂ => ?_)
          · refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
            exact kDeclKeep_reduceNatH hK _ _ _
          · split
            · exact kDeclKeep_bind (hK.defeq _ _ _) (fun _ => kDeclKeep_pure _)
            · refine kDeclKeep_bind (hLDS depth _ _) (fun st => ?_)
              split
              · exact ih _ _
              · exact kDeclKeep_pure _
              · exact kDeclKeep_pure _
              · exact kDeclKeep_pure _

theorem kDeclKeep_lazyDeltaProjReductionGH (hLDS : ∀ d a b, KDeclKeep (LDS d a b)) (depth : Nat) (sn : H) (i : Nat) : ∀ (n : Nat) (a b : H),
    KDeclKeep (lazyDeltaProjReductionGH K fe LDS depth sn i n a b) := by
  intro n
  induction n with
  | zero => intro a b; unfold lazyDeltaProjReductionGH; exact kDeclKeep_throw _
  | succ n ih =>
    intro a b
    unfold lazyDeltaProjReductionGH
    refine kDeclKeep_bind (hLDS depth a b) (fun st => ?_)
    split
    · exact ih _ _
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_reduceProjCoreH _ _ _ _) (fun o => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_reduceProjCoreH _ _ _ _) (fun o' => ?_)
        split
        · exact hK.defeq _ _ _
        · exact hK.defeq _ _ _
      · exact hK.defeq _ _ _
    · refine kDeclKeep_bind (kDeclKeep_reduceProjCoreH _ _ _ _) (fun o => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_reduceProjCoreH _ _ _ _) (fun o' => ?_)
        split
        · exact hK.defeq _ _ _
        · exact hK.defeq _ _ _
      · exact hK.defeq _ _ _

theorem kDeclKeep_defeqProjPairGH (hLDS : ∀ d a b, KDeclKeep (LDS d a b)) (depth : Nat) (a b : H) :
    KDeclKeep (defeqProjPairGH K fe LDS depth a b) := by
  unfold defeqProjPairGH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  split
  · refine kDeclKeep_ite ?_ (kDeclKeep_pure _)
    exact kDeclKeep_lazyDeltaProjReductionGH hK fe hLDS depth _ _ _ _ _
  · exact kDeclKeep_pure _

theorem kDeclKeep_defeqLazyGH (hPI : ∀ d a b, KDeclKeep (PI d a b)) (hLDS : ∀ d a b, KDeclKeep (LDS d a b)) (depth : Nat) (a b : H) :
    KDeclKeep (defeqLazyGH eager K fe PI LDS depth a b) := by
  unfold defeqLazyGH
  refine kDeclKeep_bind (kDeclKeep_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (hPI depth a b) (fun _ => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun a' => ?_)
    refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun b' => ?_)
    refine kDeclKeep_bind (kDeclKeep_quickDefEqH hK depth a' b') (fun o' => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_lazyDeltaReductionGH hK eager fe hLDS depth _ a' b') (fun r => ?_)
      split
      · exact kDeclKeep_pure _
      · refine kDeclKeep_bind (kDeclKeep_defeqProjPairGH hK fe hLDS depth _ _) (fun _ => ?_)
        refine kDeclKeep_ite (kDeclKeep_pure _) ?_
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kDeclKeep_ite (kDeclKeep_defeqStuckH hK eager fe depth _ _) ?_
        refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun a₂ => ?_)
        refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun b₂ => ?_)
        refine kDeclKeep_ite (kDeclKeep_defeqStuckH hK eager fe depth _ _) ?_
        exact hK.defeq _ _ _

theorem kDeclKeep_defeqBodyGH (hPI : ∀ d a b, KDeclKeep (PI d a b)) (hLDS : ∀ d a b, KDeclKeep (LDS d a b)) (depth : Nat) (a b : H) :
    KDeclKeep (defeqBodyGH eager K fe PI LDS depth a b) := by
  unfold defeqBodyGH
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorTargetForH fe eager a b))
    (fun o => ?_)
  split
  · refine kDeclKeep_bind (hK.whnf _ _) (fun w => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
      (fun o' => ?_)
    split
    · exact kDeclKeep_defeqLazyGH hK eager fe hPI hLDS depth _ _
    · exact kDeclKeep_pure _
    · exact kDeclKeep_defeqLazyGH hK eager fe hPI hLDS depth a b
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorTargetForH fe eager b a))
      (fun o => ?_)
    split
    · refine kDeclKeep_bind (hK.whnf _ _) (fun w => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
        (fun o' => ?_)
      split
      · exact kDeclKeep_defeqLazyGH hK eager fe hPI hLDS depth _ _
      · exact kDeclKeep_pure _
      · exact kDeclKeep_defeqLazyGH hK eager fe hPI hLDS depth a b
    · exact kDeclKeep_defeqLazyGH hK eager fe hPI hLDS depth a b

end Generic

theorem kDeclKeep_propIrrelSH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (a b : H) :
    KDeclKeep (propIrrelSH K fe depth a b) := by
  unfold propIrrelSH
  refine kDeclKeep_bind (kDeclKeep_proofPWLH fe a) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_proofPWLH fe b) (fun _ => ?_)
  dcone hK

/-- `fusedTermH`: `v` itself, the λ body peeled against the arguments (`betaPeelH`), or `v a1 .. ak`
(`Red.mkAppN`). -/
theorem kDeclKeep_fusedTermH (e v : H) (args : List H) : KDeclKeep (fusedTermH e v args) := by
  unfold fusedTermH
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE v)) (fun w => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_betaPeelH _ _ _ _) (fun st => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_Red_mkAppN _ _

theorem kDeclKeep_unfoldWhnfCH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (e : H) :
    KDeclKeep (unfoldWhnfCH K fe depth e) := by
  unfold unfoldWhnfCH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn e)) (fun hd => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (by first
      | exact kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kDeclKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_lsLen _)) (fun n => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_constValH fe kDeclKeep_instLevelParamsH hd) (fun v' => ?_)
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs e)) (fun args => ?_)
        refine kDeclKeep_bind (kDeclKeep_fusedTermH e v' args) (fun a => ?_)
        exact kDeclKeep_bind (hK.whnfCore _ _ _) (fun _ => kDeclKeep_pure _)
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kDeclKeep_askConstValH (fe : EnvV) (h : H) : KDeclKeep (askConstValH fe h) := by
  unfold askConstValH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeConstVal _)) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_asks (kDeclKeep_constValH fe kDeclKeep_instLevelParamsH h)

theorem kDeclKeep_unfoldFusedH (fe : EnvV) (e : H) :
    KDeclKeep (unfoldFusedH fe e) := by
  unfold unfoldFusedH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn e)) (fun hd => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (by first
      | exact kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)
      | exact kDeclKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_lsLen _)) (fun n => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_askConstValH fe hd) (fun v' => ?_)
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs e)) (fun args => ?_)
        refine kDeclKeep_bind (kDeclKeep_fusedTermH e v' args) (fun a => ?_)
        exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kDeclKeep_whnfLoopFH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) :
    ∀ (n : Nat) (e : H), KDeclKeep (whnfLoopFH K fe depth n e)
  | 0, _ => by unfold whnfLoopFH; exact kDeclKeep_throw _
  | n + 1, e => by
    unfold whnfLoopFH
    refine kDeclKeep_bind (hK.whnfCore false depth e) (fun e1 => ?_)
    refine kDeclKeep_bind (kDeclKeep_reduceNatH hK fe depth e1) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_isLitH _)) (fun b => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_whnfLoopFH hK fe depth n _
    · refine kDeclKeep_bind (kDeclKeep_unfoldFusedH fe e1) (fun o2 => ?_)
      split
      · exact kDeclKeep_whnfLoopFH hK fe depth n _
      · exact kDeclKeep_pure _

/-- **The body of `whnf`** with the fused unfolding, given the knot one level down. -/
theorem kDeclKeep_whnfBodyFH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool)
    (depth : Nat) (e : H) : KDeclKeep (whnfBodyFH fe eager K depth e) := by
  unfold whnfBodyFH
  exact kDeclKeep_whnfLoopFH hK fe depth _ e

theorem kDeclKeep_lazyDeltaStepFH {K : KnotH} (hK : KnotKeeps K) (eager : Bool) (fe : EnvV)
    (depth : Nat) (a b : H) : KDeclKeep (lazyDeltaStepFH eager K fe depth a b) := by
  unfold lazyDeltaStepFH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_unfoldableHeadH fe a)) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_unfoldableHeadH fe b)) (fun _ => ?_)
  repeat' (first
    | dleaf
    | with_reducible (first
       | exact kDeclKeep_unfoldWhnfCH hK _ _ _
       | exact kDeclKeep_Red_strOfListExpandH _ _ _
       | exact kDeclKeep_tryUnfoldProjAppH hK _ _
       | exact kDeclKeep_deltaQuickH hK _ _ _
       | exact kDeclKeep_defeqSpineH hK _ _ _ _ _)
    | with_reducible (refine kDeclKeep_ite ?_ ?_)
    | with_reducible (refine kDeclKeep_bind ?_ (fun _ => ?_))
    | split)

/-! ## The `defeq` field, the bodies, the knot -/

/-- **The U5 defeq body declares nothing**, given the knot one level down. -/
theorem kDeclKeep_defeqU5 (fe : EnvV) :
    ∀ e K, KnotKeeps K → ∀ d a b, KDeclKeep ((m3BodiesU5 fe).defeq e K d a b) := by
  intro e K hK d a b
  show KDeclKeep (defeqBodyBG (fun _ k => propIrrelSH k fe) (fun eager k => lazyDeltaStepFH eager k fe) fe e K d a b)
  unfold defeqBodyBG
  exact kDeclKeep_defeqBodyGH hK e fe (fun d a b => kDeclKeep_propIrrelSH hK fe d a b)
    (fun d a b => kDeclKeep_lazyDeltaStepFH hK e fe d a b) d a b

theorem bodiesKeep_m3BodiesU5 (fe : EnvV) : BodiesKeep (m3BodiesU5 fe) where
  whnfCore := fun e _ hK c d i =>
    ConLecheX86.Hand.Prove.F11.KnotKeepWhnfCoreP.kDeclKeep_whnfCoreBodyP hK fe e c d i
  whnf := fun e _ hK d i => kDeclKeep_whnfBodyFH hK fe e d i
  infer := fun e _ hK d i => kDeclKeep_inferSWB fe kDeclKeep_instLevelParamsH e hK d i
  inferIO := fun e _ hK d i => kDeclKeep_inferIOB fe kDeclKeep_instLevelParamsH e hK d i
  defeq := kDeclKeep_defeqU5 fe
  inferW := fun _ _ hK d i P => kDeclKeep_inferLamWH (kStateSame_probeU _ _ _) hK d P i

end ConLecheX86.F2.Compose.Values.KeepsU5
