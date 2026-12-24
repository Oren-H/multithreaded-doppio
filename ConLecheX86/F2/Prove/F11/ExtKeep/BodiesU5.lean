import ConLecheX86.Prove.F11.ExtKeep.Defeq
import ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
import ConLecheX86.F2.Model2.U5
import ConLecheX86.Hand.F2.Prove.F11.ExtKeep.WhnfCoreP
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

/-! ## The strict infer body -/

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.M3c
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.M3c

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Infer
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Infer
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-- `lamDomSH`: the raw domain on the short path, else the fvar's type abstracted over the range. -/
theorem kExtKeep_lamDomSH (d : Nat) (fvs : Array H) (a : H) (j : Nat) :
    KExtKeep (lamDomSHF2 d fvs a j) := by
  unfold lamDomSHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · exact kExtKeep_pure _
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun v => ?_)
    split
    · exact kExtKeep_closeHF2 _ _ _ _
    · exact kExtKeep_throw _
  · exact kExtKeep_throw _

theorem kExtKeep_inferLamsOutSH (d : Nat) (fvs : Array H) :
    ∀ (stk : List H) (j : Nat) (cur : H), KExtKeep (inferLamsOutSHF2 d fvs stk j cur)
  | [], _, _ => by rw [inferLamsOutSHF2]; exact kExtKeep_pure _
  | _ :: rest, j, _ => by
    rw [inferLamsOutSHF2]
    refine kExtKeep_bind (kExtKeep_lamDomSH _ _ _ _) (fun tyAbs => ?_)
    refine kExtKeep_bind (M3c.kExtKeep_mkE _) (fun node => ?_)
    exact kExtKeep_inferLamsOutSH d fvs rest (j - 1) node

theorem kExtKeep_inferLamsLeafSH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : KExtKeep (inferLamsLeafSHF2 K d t n fvs stk) := by
  unfold inferLamsLeafSHF2
  refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kExtKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine kExtKeep_bind (kExtKeep_closeHF2 _ _ _ _) (fun cur => ?_)
  exact kExtKeep_inferLamsOutSH d fvs stk (n - 1) cur

theorem kExtKeep_inferLamsSH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      KExtKeep (inferLamsSHF2 K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    rw [inferLamsSHF2]; exact kExtKeep_inferLamsLeafSH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    rw [inferLamsSHF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kExtKeep_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine kExtKeep_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
      split
      · refine kExtKeep_withOpenF2 (fun fv => ?_)
        exact kExtKeep_inferLamsSH hK d fuel _ _ _ _
      · exact kExtKeep_failE _
    · exact kExtKeep_inferLamsLeafSH hK d t n fvs stk

/-- The domain match reads the state and changes nothing. -/
theorem kStateSame_domMatchH (e : H) (vs : Array H) (t : H) : KStateSame (domMatchH e vs t) := by
  unfold domMatchH; exact kStateSame_get_pure _

/-- **The spine walk with the domain match extends the store**, given the knot one level down. -/
theorem kExtKeep_inferSpineDH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat)
    (as : List H) : ∀ (ty : H) (acc : Array H), KExtKeep (inferSpineDHF2 K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineDHF2]; exact kExtKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineDHF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_domMatchH _ _ _)) (fun m => ?_)
      by_cases hm : m = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
        exact ih _ _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
        refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun dom' => ?_)
        refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
        by_cases hb : b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
          exact ih _ _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
          exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ty' => ?_)
      refine kExtKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta _) (fun b => ?_)
        by_cases hb : b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
          exact ih _ _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
          exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
      · exact kExtKeep_failE _

/-- The count of a nest's binders only reads. -/
theorem kStateSame_nestLenH {pk : H → RM (Option H)} (hpk : ∀ a, KStateSame (pk a)) {pi : Bool} (fuel : Nat) (t : H) (n : Nat) : KStateSame (nestLenH pk pi fuel t n) :=
  fun _ _ _ h => ConLecheX86.Link.nestLenH_read (fun a s o s' h => hpk a s s' o h) fuel h

theorem kExtKeep_inferBodySH {pk : H → RM (Option H)} (hpk : ∀ a, KStateSame (pk a)) {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (depth : Nat) (e : H) :
    KExtKeep (inferBodySHF2 pk K fe depth e) := by
  unfold inferBodySHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kExtKeep_bind (kExtKeep_mkL _) (fun _ => kExtKeep_mkE _)
  · split
    · exact kExtKeep_pure _
    · exact kExtKeep_failE _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unknownConstErrorH fe _))
        (fun err => ?_)
      exact kExtKeep_failE _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_lsLen _)) (fun usl => ?_)
      refine kExtKeep_guard (fun _ => ?_)
      exact kExtKeep_constTyAtFH fe (fun _ => kExtKeep_constTyOfH fe hinst _ _) e
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_natLitH fe)) (fun b => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_get_pure _)) (fun m => ?_)
      split
      · exact kExtKeep_failE _
      · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_nameNat fe)) (fun ni => ?_)
        refine kExtKeep_bind kExtKeep_lsNil (fun nil => ?_)
        exact kExtKeep_mkE _
    · exact kExtKeep_failE _
  · exact kExtKeep_litTypeH fe _
  · refine kExtKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kExtKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kExtKeep_withOpenF2 (fun fv => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_nestLenH hpk _ _ _)) (fun n => ?_)
      exact kExtKeep_inferPisH hK depth _ _ _ _ _
    · exact kExtKeep_failE _
  · refine kExtKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kExtKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kExtKeep_withOpenF2 (fun fv => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_nestLenH hpk _ _ _)) (fun n => ?_)
      exact kExtKeep_inferLamsSH hK depth _ _ _ _ _
    · exact kExtKeep_failE _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kExtKeep_bind (hK.infer depth hd) (fun tf => ?_)
    exact kExtKeep_inferSpineDH hK fe depth _ _ _
  · exact kExtKeep_inferProjH hK fe hinst depth _ _ _
  · refine kExtKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kExtKeep_bind (kExtKeep_ensureSortH hK depth tty) (fun _ => ?_)
    refine kExtKeep_bind (hK.infer depth _) (fun tv => ?_)
    refine kExtKeep_bind (hK.defeq depth tv _) (fun b => ?_)
    refine kExtKeep_guard (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_inst1H _ _ _) (fun ob => ?_)
    exact hK.infer depth ob
  · exact kExtKeep_failE _

/-! ## The lambda with a wanted type, and the spine with its case -/

theorem kExtKeep_lamWalkH (L : List H) : ∀ p : H, KExtKeep (lamWalkH p L) := by
  induction L with
  | nil => intro p; rw [lamWalkH]; exact kExtKeep_pure _
  | cons ty rest ih =>
    intro p
    rw [lamWalkH]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE p)) (fun v => ?_)
    split
    · split
      · exact ih _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _

theorem kExtKeep_lamCloseWH (d : Nat) (n : Nat) (fvs : Array H) (stk : List H) (bt : H) : KExtKeep (lamCloseWHF2 d n fvs stk bt) := by
  unfold lamCloseWHF2
  refine kExtKeep_bind (kExtKeep_closeHF2 _ _ _ _) (fun cur => ?_)
  exact kExtKeep_bind (kExtKeep_inferLamsOutSH d fvs stk (n - 1) cur) (fun _ => kExtKeep_pure _)

theorem kExtKeep_lamWantH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (P : H) (n : Nat) (fvs : Array H) (stk : List H) (bt p : H) :
    KExtKeep (lamWantHF2 K d P n fvs stk bt p) := by
  unfold lamWantHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (by unfold domMatchCallH; exact kStateSame_get_pure _)) (fun m => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun p' => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (hK.defeq (d + n) bt p') (fun b => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_lamCloseWH d n fvs stk bt

theorem kExtKeep_inferLamsLeafWH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (P t : H) (n : Nat) (fvs : Array H) (stk : List H) :
    KExtKeep (inferLamsLeafWHF2 K d P t n fvs stk) := by
  unfold inferLamsLeafWHF2
  refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kExtKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  unfold lamLeafTailWHF2
  split
  · exact kExtKeep_lamCloseWH d n fvs stk bt
  · refine kExtKeep_bind (kExtKeep_of_stateSame (by unfold noLooseH; exact kStateSame_get_pure _)) (fun m => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_lamWalkH _ _) (fun o => ?_)
      split
      · exact kExtKeep_lamCloseWH d n fvs stk bt
      · exact kExtKeep_lamWantH hK d P n fvs stk bt _
    · exact kExtKeep_lamCloseWH d n fvs stk bt

theorem kExtKeep_inferLamsWH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (P : H) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H), KExtKeep (inferLamsWHF2 K d P fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    rw [inferLamsWHF2]; exact kExtKeep_inferLamsLeafWH hK d P t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    rw [inferLamsWHF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kExtKeep_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine kExtKeep_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
      split
      · refine kExtKeep_withOpenF2 (fun fv => ?_)
        exact kExtKeep_inferLamsWH hK d P fuel _ _ _ _
      · exact kExtKeep_failE _
    · exact kExtKeep_inferLamsLeafWH hK d P t n fvs stk

/-- The kept type that a term was accepted at: its put. -/
theorem kExtKeep_wantPutH (eager : Bool) (fe : EnvV) (a W : H) : KExtKeep (wantPutH eager fe a W) := by
  unfold wantPutH wantPut1H
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_freshH fe a) (fun _ => kExtKeep_modify (fun s => ?_))
      split
      · exact extTop_of_eq (ConLecheX86.Prove.F11.EnvKeepRead.Knot.store_xPut _ _ _)
      · exact extTop_of_eq rfl
  · exact kExtKeep_pure _

theorem kExtKeep_inferLamKH {eager : Bool} {fe : EnvV} {bodyW : Nat → H → H → RM (H × Bool)} (hb : ∀ d W a, KExtKeep (bodyW d W a)) (d : Nat) (W a : H) :
    KExtKeep (inferLamKH eager fe bodyW d W a) := by
  unfold inferLamKH
  refine kExtKeep_bind (kExtKeep_of_stateSame (by unfold wantGetH; exact kStateSame_get_pure _)) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (hb d W a) (fun r => ?_)
    split
    · exact kExtKeep_bind (kExtKeep_wantPutH _ _ _ _) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_pure _

/-- `Bodies.inferW`: the lambda with a wanted type. -/
theorem kExtKeep_inferLamWH {pk : H → RM (Option H)} (hpk : ∀ a, KStateSame (pk a)) {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (P e : H) :
    KExtKeep (inferLamWHF2 pk K d P e) := by
  unfold inferLamWHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kExtKeep_bind (hK.infer d _) (fun tty => ?_)
    refine kExtKeep_bind (hK.whnf d tty) (fun wtty => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kExtKeep_withOpenF2 (fun fv => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_nestLenH hpk _ _ _)) (fun n => ?_)
      exact kExtKeep_inferLamsWH hK d P _ _ _ _ _
    · exact kExtKeep_failE _
  · exact kExtKeep_failE _

theorem kExtKeep_lamArgH {probe : H → RM (Option H)} (hp : ∀ a, KExtKeep (probe a)) (dom a : H) : KExtKeep (lamArgH probe dom a) := by
  unfold lamArgH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE a)) (fun v => ?_)
  split
  · refine kExtKeep_bind (hp a) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE dom)) (fun w => ?_)
      split <;> exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- The spine walk without the short ways. -/
theorem kExtKeep_inferSpineEH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (as : List H) :
    ∀ (ty : H) (acc : Array H), KExtKeep (inferSpineEHF2 K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineEHF2]; exact kExtKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineEHF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
      refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun dom' => ?_)
      refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
      split
      · exact ih _ _
      · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ty' => ?_)
      refine kExtKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun dom' => ?_)
        refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
        split
        · exact ih _ _
        · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
      · exact kExtKeep_failE _

/-- **The spine walk with the lambda's case**, given the knot one level down, the probe, the put and the body. -/
theorem kExtKeep_inferSpineWH {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit} {bodyW : Nat → H → H → RM (H × Bool)}
    (hp : ∀ a, KExtKeep (probe a)) (hq : ∀ a t, KExtKeep (put a t)) (hb : ∀ d W a, KExtKeep (bodyW d W a))
    {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (as : List H) :
    ∀ (ty : H) (acc : Array H), KExtKeep (inferSpineWHF2 on probe put bodyW K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineWHF2]; exact kExtKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineWHF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · refine kExtKeep_bind (by split <;> first | exact kExtKeep_lamArgH hp _ _ | exact kExtKeep_pure _) (fun w => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun dom' => ?_)
        refine kExtKeep_bind (hb depth dom' a) (fun r => ?_)
        split
        · split
          · exact ih _ _
          · exact kExtKeep_bind (hq _ _) (fun _ => ih _ _)
        · refine kExtKeep_bind (hq _ _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a _ dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
      · refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_domMatchH _ _ _)) (fun m => ?_)
        split
        · exact ih _ _
        · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun dom' => ?_)
          refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ty' => ?_)
      refine kExtKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_of_stateSame (by unfold noVarH; exact kStateSame_get_pure _)) (fun c => ?_)
        split
        case isFalse => exact kExtKeep_inferSpineEH hK fe depth (a :: rest) _ _
        refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta _) (fun b => ?_)
        split
        · exact ih _ _
        · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
      · exact kExtKeep_failE _

/-- The arguments behind the head's type, by either walk. -/
theorem kExtKeep_inferSpineAH {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit} {bodyW : Nat → H → H → RM (H × Bool)}
    (hp : ∀ a, KExtKeep (probe a)) (hq : ∀ a t, KExtKeep (put a t)) (hb : ∀ d W a, KExtKeep (bodyW d W a))
    {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (e tf : H) (as : List H) :
    KExtKeep (inferSpineAHF2 on probe put bodyW K fe depth e tf as) := by
  unfold inferSpineAHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · exact kExtKeep_inferSpineWH hp hq hb hK fe depth as tf _
  · exact kExtKeep_inferSpineEH hK fe depth as tf _

/-- The nest of lets (`inferLetsH`). -/
theorem kExtKeep_inferLetsH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (vs : Array H), KExtKeep (inferLetsHF2 K d fuel t vs)
  | 0, t, vs => by
    rw [inferLetsHF2]; unfold inferLetsLeafHF2
    exact kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => hK.infer d ob)
  | fuel + 1, t, vs => by
    rw [inferLetsHF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kExtKeep_bind (hK.infer d tyo) (fun tty => ?_)
      refine kExtKeep_bind (kExtKeep_ensureSortH hK d tty) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun vo => ?_)
      refine kExtKeep_bind (hK.infer d vo) (fun tv => ?_)
      refine kExtKeep_bind (hK.defeq d tv tyo) (fun b => ?_)
      split
      · exact kExtKeep_inferLetsH hK d fuel _ _
      · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => kExtKeep_inferLetsH hK d fuel _ _)
    · unfold inferLetsLeafHF2
      exact kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => hK.infer d ob)

/-- The inference body at a let (`inferLetH`). -/
theorem kExtKeep_inferLetH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (ty v b : H) : KExtKeep (inferLetHF2 K d ty v b) := by
  have hr : KExtKeep (viewE b >>= fun x => match x with
      | .letE _ _ _ => inferLetsHF2 K d ConLeche.Cached.peelFuel b #[v]
      | _ => inst1HF2 b v >>= fun ob => K.infer d ob) := by
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE b)) (fun x => ?_)
    split
    · exact kExtKeep_inferLetsH hK d _ _ _
    · exact kExtKeep_bind (kExtKeep_inst1H _ _ _) (fun ob => hK.infer d ob)
  unfold inferLetHF2
  refine kExtKeep_bind (hK.infer d ty) (fun tty => ?_)
  refine kExtKeep_bind (kExtKeep_ensureSortH hK d tty) (fun _ => ?_)
  refine kExtKeep_bind (hK.infer d v) (fun tv => ?_)
  refine kExtKeep_bind (hK.defeq d tv ty) (fun c => ?_)
  split
  · exact hr
  · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => hr)

/-- `Bodies.infer` with the lambda's case (`inferSWB`). -/
theorem kExtKeep_inferSWB (L : Lim2) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeepsX K) (d : Nat) (e : H) : KExtKeep (inferSWBF2 L fe eager K d e) := by
  unfold inferSWBF2 inferBodyWHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kExtKeep_bind (hK.infer d hd) (fun tf => ?_)
    exact kExtKeep_inferSpineAH (fun a => kExtKeep_of_stateSame (by unfold keptTypeH; exact kStateSame_get_pure _))
      (fun a t => kExtKeep_putUM L fe eager .infer a t) (fun d W a => kExtKeep_inferLamKH (fun d W a => kExtKeep_inferLamWH (kStateSame_probeU _ _ _) hK d W a) d W a) hK fe d _ _ _
  · exact kExtKeep_inferLetH hK d _ _ _
  · exact kExtKeep_inferBodySH (kStateSame_probeU _ _ _) hK fe hinst d e

end ConLecheX86.F2.Prove.F11.ExtKeep.Infer

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.ExtKeep.Infer
open ConLecheX86.Prove.F11.ExtKeep.M3a
open ConLecheX86.Prove.F11.ExtKeep.M3aShared
open ConLecheX86.Prove.F11.ExtKeep.PropPW
open ConLecheX86.Prove.F11.ExtKeep.Iota
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Iota

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

set_option maxHeartbeats 2000000 in
/-- `lazyDeltaReductionGH`: `lazyDeltaReductionH`'s proof, the lazy-delta step `LDS` given. -/
theorem kExtKeep_lazyDeltaReductionGH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (LDS : Nat → H → H → RM DeltaStepH) (hLDS : ∀ d a b, KExtKeep (LDS d a b))
    (depth : Nat) : ∀ (n : Nat) (a b : H),
    KExtKeep (lazyDeltaReductionGHF2 eager K fe LDS depth n a b) := by
  intro n
  induction n with
  | zero => intro a b; rw [lazyDeltaReductionGHF2]; exact kExtKeep_throw _
  | succ n ih =>
    intro a b
    rw [lazyDeltaReductionGHF2]
    refine kExtKeep_bind (kExtKeep_defeqOffsetH hK fe depth a b) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_hasFvarH a)) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_hasFvarH b)) (fun _ => ?_)
      refine kExtKeep_bind ?_ (fun o₁ => ?_)
      · refine kExtKeep_ite ?_ (kExtKeep_pure _)
        exact M3c.kExtKeep_reduceNatH hK _ _ _
      · split
        · exact kExtKeep_bind (hK.defeq _ _ _) (fun _ => kExtKeep_pure _)
        · refine kExtKeep_bind ?_ (fun o₂ => ?_)
          · refine kExtKeep_ite ?_ (kExtKeep_pure _)
            exact M3c.kExtKeep_reduceNatH hK _ _ _
          · split
            · exact kExtKeep_bind (hK.defeq _ _ _) (fun _ => kExtKeep_pure _)
            · refine kExtKeep_bind (hLDS depth _ _) (fun st => ?_)
              split
              · exact ih _ _
              · exact kExtKeep_pure _
              · exact kExtKeep_pure _
              · exact kExtKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `lazyDeltaProjReductionGH`: the same loop for two projections at one slot. -/
theorem kExtKeep_lazyDeltaProjReductionGH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (LDS : Nat → H → H → RM DeltaStepH) (hLDS : ∀ d a b, KExtKeep (LDS d a b))
    (depth : Nat) (sn : H) (i : Nat) : ∀ (n : Nat) (a b : H),
    KExtKeep (lazyDeltaProjReductionGHF2 K fe LDS depth sn i n a b) := by
  intro n
  induction n with
  | zero => intro a b; rw [lazyDeltaProjReductionGHF2]; exact kExtKeep_throw _
  | succ n ih =>
    intro a b
    rw [lazyDeltaProjReductionGHF2]
    refine kExtKeep_bind (hLDS depth a b) (fun st => ?_)
    split
    · exact ih _ _
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (M3a.kExtKeep_reduceProjCoreH _ _ _ _) (fun o => ?_)
      split
      · refine kExtKeep_bind (M3a.kExtKeep_reduceProjCoreH _ _ _ _) (fun o' => ?_)
        split
        · exact hK.defeq _ _ _
        · exact hK.defeq _ _ _
      · exact hK.defeq _ _ _
    · refine kExtKeep_bind (M3a.kExtKeep_reduceProjCoreH _ _ _ _) (fun o => ?_)
      split
      · refine kExtKeep_bind (M3a.kExtKeep_reduceProjCoreH _ _ _ _) (fun o' => ?_)
        split
        · exact hK.defeq _ _ _
        · exact hK.defeq _ _ _
      · exact hK.defeq _ _ _

set_option maxHeartbeats 1000000 in
/-- `defeqProjPairGH`: two projections at the same slot. -/
theorem kExtKeep_defeqProjPairGH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (LDS : Nat → H → H → RM DeltaStepH) (hLDS : ∀ d a b, KExtKeep (LDS d a b))
    (depth : Nat) (a b : H) : KExtKeep (defeqProjPairGHF2 K fe LDS depth a b) := by
  unfold defeqProjPairGHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE a)) (fun va => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE b)) (fun vb => ?_)
  split
  · refine kExtKeep_ite ?_ (kExtKeep_pure _)
    exact kExtKeep_lazyDeltaProjReductionGH hK fe LDS hLDS depth _ _ _ _ _
  · exact kExtKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `defeqLazyGH`: `defeqLazyH`'s proof, the proof-irrelevance test `PI` and the lazy-delta step `LDS` given. -/
theorem kExtKeep_defeqLazyGH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (PI : Nat → H → H → RM Bool) (LDS : Nat → H → H → RM DeltaStepH)
    (hPI : ∀ d a b, KExtKeep (PI d a b)) (hLDS : ∀ d a b, KExtKeep (LDS d a b))
    (depth : Nat) (a b : H) : KExtKeep (defeqLazyGHF2 eager K fe PI LDS depth a b) := by
  unfold defeqLazyGHF2
  refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (hPI depth a b) (fun _ => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (hK.whnfCore _ _ _) (fun a' => ?_)
    refine kExtKeep_bind (hK.whnfCore _ _ _) (fun b' => ?_)
    refine kExtKeep_bind (kExtKeep_quickDefEqH hK depth a' b') (fun o' => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_lazyDeltaReductionGH hK eager fe LDS hLDS depth _ a' b') (fun r => ?_)
      split
      · exact kExtKeep_pure _
      · refine kExtKeep_bind (kExtKeep_defeqProjPairGH hK fe LDS hLDS depth _ _) (fun _ => ?_)
        refine kExtKeep_ite (kExtKeep_pure _) ?_
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_headIsProjH _)) (fun _ => ?_)
        refine kExtKeep_ite (kExtKeep_defeqStuckH hK eager fe depth _ _) ?_
        refine kExtKeep_bind (hK.whnfCore _ _ _) (fun a₂ => ?_)
        refine kExtKeep_bind (hK.whnfCore _ _ _) (fun b₂ => ?_)
        refine kExtKeep_ite (kExtKeep_defeqStuckH hK eager fe depth _ _) ?_
        exact hK.defeq _ _ _

set_option maxHeartbeats 1000000 in
/-- `defeqBodyGH`: `defeqBodyH`'s proof on the generic lazy procedure. -/
theorem kExtKeep_defeqBodyGH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (PI : Nat → H → H → RM Bool) (LDS : Nat → H → H → RM DeltaStepH)
    (hPI : ∀ d a b, KExtKeep (PI d a b)) (hLDS : ∀ d a b, KExtKeep (LDS d a b))
    (depth : Nat) (a b : H) : KExtKeep (defeqBodyGHF2 eager K fe PI LDS depth a b) := by
  unfold defeqBodyGHF2
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorTargetForH fe eager a b))
    (fun o => ?_)
  split
  · refine kExtKeep_bind (hK.whnf _ _) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
      (fun o' => ?_)
    split
    · exact kExtKeep_defeqLazyGH hK eager fe PI LDS hPI hLDS depth _ _
    · exact kExtKeep_pure _
    · exact kExtKeep_defeqLazyGH hK eager fe PI LDS hPI hLDS depth a b
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorTargetForH fe eager b a))
      (fun o => ?_)
    split
    · refine kExtKeep_bind (hK.whnf _ _) (fun w => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorHeadAgainstH fe _ _))
        (fun o' => ?_)
      split
      · exact kExtKeep_defeqLazyGH hK eager fe PI LDS hPI hLDS depth _ _
      · exact kExtKeep_pure _
      · exact kExtKeep_defeqLazyGH hK eager fe PI LDS hPI hLDS depth a b
    · exact kExtKeep_defeqLazyGH hK eager fe PI LDS hPI hLDS depth a b

theorem kExtKeep_defeqBodyBG (PI : Bool → KnotH → Nat → H → H → RM Bool)
    (LDS : Bool → KnotH → Nat → H → H → RM DeltaStepH)
    (hPI : ∀ (eager : Bool) (K : KnotH), KnotKeepsX K → ∀ d a b, KExtKeep (PI eager K d a b))
    (hLDS : ∀ (eager : Bool) (K : KnotH), KnotKeepsX K → ∀ d a b, KExtKeep (LDS eager K d a b))
    {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    (depth : Nat) (a b : H) : KExtKeep (defeqBodyBGF2 PI LDS fe eager K depth a b) := by
  unfold defeqBodyBGF2
  exact kExtKeep_defeqBodyGH hK eager fe _ _ (hPI eager K hK) (hLDS eager K hK) depth a b

set_option maxHeartbeats 1000000 in
theorem kExtKeep_propIrrelSH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (a b : H) :
    KExtKeep (propIrrelSHF2 K fe depth a b) := by
  unfold propIrrelSHF2
  refine kExtKeep_bind (PropPW.kExtKeep_proofPWLH fe a) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (PropPW.kExtKeep_proofPWLH fe b) (fun _ => ?_)
  dcone2 hK

/-- `fusedTermH`: the value itself, a β peel of a λ's body against the arguments, or the interned spine. -/
theorem kExtKeep_fusedTermH (e v : H) (args : List H) : KExtKeep (fusedTermHF2 e v args) := by
  unfold fusedTermHF2
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE v)) (fun w => ?_)
    split
    · refine kExtKeep_bind (M3a.kExtKeep_betaPeelH _ _ _ _ _) (fun st => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact M3c.kExtKeep_Red_mkAppN _ _

set_option maxHeartbeats 1000000 in
/-- `unfoldWhnfCH`: `unfoldDefinitionH`'s tests, the stored value, the fused term, the cheap weak-head step. -/
theorem kExtKeep_unfoldWhnfCH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (depth : Nat) (e : H) :
    KExtKeep (unfoldWhnfCHF2 K fe depth e) := by
  unfold unfoldWhnfCHF2
  repeat' (first
    | dleaf2
    | with_reducible (first
       | exact kExtKeep_of_stateSame (kStateSame_Red_findC _ _)
       | exact M3c.kExtKeep_constValH _ hinst _
       | exact kExtKeep_fusedTermH _ _ _
       | exact KnotKeepsX.whnfCore hK _ _ _)
    | with_reducible (refine kExtKeep_ite ?_ ?_)
    | with_reducible (refine kExtKeep_bind ?_ (fun _ => ?_))
    | split)

theorem kExtKeep_askConstValH (fe : EnvV) (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (h : H) : KExtKeep (askConstValHF2 fe h) := by
  unfold askConstValHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeConstVal _)) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_asks (M3c.kExtKeep_constValH fe hinst h)

set_option maxHeartbeats 1000000 in
/-- `unfoldFusedH`: `unfoldDefinitionH`'s tests, the stored value, the fused term. -/
theorem kExtKeep_unfoldFusedH (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (e : H) :
    KExtKeep (unfoldFusedHF2 fe e) := by
  unfold unfoldFusedHF2
  repeat' (first
    | dleaf2
    | with_reducible (first
       | exact kExtKeep_of_stateSame (kStateSame_Red_findC _ _)
       | exact kExtKeep_askConstValH _ hinst _
       | exact kExtKeep_fusedTermH _ _ _)
    | with_reducible (refine kExtKeep_ite ?_ ?_)
    | with_reducible (refine kExtKeep_bind ?_ (fun _ => ?_))
    | split)

/-- `whnfLoopFH` (the loop of `whnf` with the fused unfolding): the proof of `kExtKeep_whnfLoopH`. -/
theorem kExtKeep_whnfLoopFH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (depth : Nat) :
    ∀ (n : Nat) (e : H), KExtKeep (whnfLoopFHF2 K fe depth n e)
  | 0, _ => by rw [whnfLoopFHF2.eq_1]; exact kExtKeep_throw _
  | n + 1, e => by
    rw [whnfLoopFHF2.eq_2]
    refine kExtKeep_bind (hK.whnfCore false depth e) (fun e1 => ?_)
    refine kExtKeep_bind (M3c.kExtKeep_reduceNatH hK fe depth e1) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_isLitH _)) (fun b => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_whnfLoopFH hK fe hinst depth n _
    · refine kExtKeep_bind (kExtKeep_unfoldFusedH fe hinst e1) (fun o2 => ?_)
      split
      · exact kExtKeep_whnfLoopFH hK fe hinst depth n _
      · exact kExtKeep_pure _

/-- **The body of `whnf`** with the fused unfolding, given the knot one level down. -/
theorem kExtKeep_whnfBodyFH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (eager : Bool)
    (depth : Nat) (e : H) : KExtKeep (whnfBodyFHF2 fe eager K depth e) := by
  unfold whnfBodyFHF2
  exact kExtKeep_whnfLoopFH hK fe hinst depth _ e

set_option maxHeartbeats 2000000 in
theorem kExtKeep_lazyDeltaStepFH {K : KnotH} (hK : KnotKeepsX K) (eager : Bool) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v))
    (depth : Nat) (a b : H) : KExtKeep (lazyDeltaStepFHF2 eager K fe depth a b) := by
  unfold lazyDeltaStepFHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unfoldableHeadH fe a)) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unfoldableHeadH fe b)) (fun _ => ?_)
  repeat' (first
    | dleaf2
    | with_reducible (first
       | exact kExtKeep_unfoldWhnfCH hK _ hinst _ _
       | exact kExtKeep_tryUnfoldProjAppH hK _ _
       | exact M3a.kExtKeep_Red_strOfListExpandH _ _ _
       | exact kExtKeep_deltaQuickH hK _ _ _
       | exact kExtKeep_defeqSpineH hK _ _ _ _ _)
    | with_reducible (refine kExtKeep_ite ?_ ?_)
    | with_reducible (refine kExtKeep_bind ?_ (fun _ => ?_))
    | split)

end ConLecheX86.F2.Prove.F11.ExtKeep.Defeq

/-! ## The five bodies -/

open ConLecheX86.Prove.F11.ExtKeep.Defeq
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Defeq

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Bodies
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Bodies
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

theorem bodiesKeepX_m3BodiesU5 (L : Lim2) (fe : EnvV) : BodiesKeepX (m3BodiesU5F2 L fe) where
  whnfCore := fun e _ hK c d i =>
    ConLecheX86.Hand.F2.Prove.F11.ExtKeep.WhnfCoreP.kExtKeep_whnfCoreBodyP hK L fe e c d i
  whnf := fun e _ hK d i => Defeq.kExtKeep_whnfBodyFH hK fe PropPW.kExtKeep_instLevelParamsH e d i
  infer := fun e _ hK d i => Infer.kExtKeep_inferSWB L fe PropPW.kExtKeep_instLevelParamsH e hK d i
  inferIO := fun e _ hK d i => Infer.kExtKeep_inferIOB fe PropPW.kExtKeep_instLevelParamsH e hK d i
  defeq := fun e _ hK d a b => Defeq.kExtKeep_defeqBodyBG _ _
    (fun _ _ hK' => Defeq.kExtKeep_propIrrelSH hK' fe)
    (fun eager _ hK' => Defeq.kExtKeep_lazyDeltaStepFH hK' eager fe PropPW.kExtKeep_instLevelParamsH)
    hK fe e d a b
  inferW := fun _ _ hK d i P => Infer.kExtKeep_inferLamWH (kStateSame_probeU _ _ _) hK d P i

end ConLecheX86.F2.Prove.F11.ExtKeep.Bodies
