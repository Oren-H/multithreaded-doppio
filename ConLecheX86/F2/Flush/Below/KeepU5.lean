import ConLecheX86.Prove.F11.BelowKeep.Bodies
import ConLecheX86.F2.Models.Strict
import ConLecheX86.F2.Models.Bodies
import ConLecheX86.F2.Flush.Below.KeepU5Defeq
import ConLecheX86.Hand.Prove.F11.BelowKeep.WhnfCoreP

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore
open ConLecheX86.Prove.F11.BelowKeep.Defeq

namespace ConLecheX86.F2.Prove.F11.KeepU5

theorem kExtKeep_lamDomSH (d : Nat) (fvs : Array H) (a : H) (j : Nat) : KExtKeep (lamDomSH d fvs a j) := by
  unfold lamDomSH
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · exact kExtKeep_pure _
  · split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun v => ?_)
      split
      · exact kExtKeep_abstractRangeH _ _ _ _
      · exact kExtKeep_throw _
    · exact kExtKeep_throw _

theorem kExtKeep_inferLamsOutSH (d : Nat) (fvs : Array H) :
    ∀ (stk : List H) (j : Nat) (cur : H), KExtKeep (inferLamsOutSH d fvs stk j cur)
  | [], _, _ => by unfold inferLamsOutSH; exact kExtKeep_pure _
  | _ :: rest, j, _ => by
    unfold inferLamsOutSH
    refine kExtKeep_bind (kExtKeep_lamDomSH _ _ _ _) (fun tyAbs => ?_)
    refine kExtKeep_bind (kExtKeep_mkE _) (fun node => ?_)
    exact kExtKeep_inferLamsOutSH d fvs rest (j - 1) node

theorem kExtKeep_inferLamsLeafSH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : KExtKeep (inferLamsLeafSH K d t n fvs stk) := by
  unfold inferLamsLeafSH
  refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kExtKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine kExtKeep_bind (kExtKeep_abstractRangeH _ _ _ _) (fun cur => ?_)
  exact kExtKeep_inferLamsOutSH d fvs stk (n - 1) cur

theorem kExtKeep_inferLamsSH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      KExtKeep (inferLamsSH K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    unfold inferLamsSH; exact kExtKeep_inferLamsLeafSH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    unfold inferLamsSH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kExtKeep_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine kExtKeep_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
        exact kExtKeep_inferLamsSH hK d fuel _ _ _ _
      · exact kExtKeep_failE _
    · exact kExtKeep_inferLamsLeafSH hK d t n fvs stk

/-- The domain match reads the state and changes nothing. -/
theorem kStateSame_domMatchH (e : H) (vs : Array H) (t : H) : KStateSame (domMatchH e vs t) := by
  unfold domMatchH; exact kStateSame_get_pure _

/-- **The spine walk with the domain match extends the store**, given the knot one level down. -/
theorem kExtKeep_inferSpineDH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat)
    (as : List H) : ∀ (ty : H) (acc : Array H), KExtKeep (inferSpineDH K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineDH]; exact kExtKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineDH]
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

theorem kExtKeep_inferBodySH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (depth : Nat) (e : H) :
    KExtKeep (inferBodySH K fe depth e) := by
  unfold inferBodySH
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
    · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
      exact kExtKeep_inferPisH hK depth _ _ _ _ _
    · exact kExtKeep_failE _
  · refine kExtKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kExtKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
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

/-- `Bodies.infer` of U5 (`inferSB`). -/
theorem kExtKeep_inferSB (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeepsX K) (d : Nat) (e : H) : KExtKeep (inferSB fe eager K d e) := by
  unfold inferSB; exact kExtKeep_inferBodySH hK fe hinst d e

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

theorem kExtKeep_lamCloseWH (d : Nat) (n : Nat) (fvs : Array H) (stk : List H) (bt : H) : KExtKeep (lamCloseWH d n fvs stk bt) := by
  unfold lamCloseWH
  refine kExtKeep_bind (kExtKeep_abstractRangeH _ _ _ _) (fun cur => ?_)
  exact kExtKeep_bind (kExtKeep_inferLamsOutSH d fvs stk (n - 1) cur) (fun _ => kExtKeep_pure _)

theorem kExtKeep_lamWantH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (P : H) (n : Nat) (fvs : Array H) (stk : List H) (bt p : H) :
    KExtKeep (lamWantH K d P n fvs stk bt p) := by
  unfold lamWantH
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
    KExtKeep (inferLamsLeafWH K d P t n fvs stk) := by
  unfold inferLamsLeafWH
  refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kExtKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  unfold lamLeafTailWH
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
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H), KExtKeep (inferLamsWH K d P fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    rw [inferLamsWH]; exact kExtKeep_inferLamsLeafWH hK d P t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    rw [inferLamsWH]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kExtKeep_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine kExtKeep_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
        exact kExtKeep_inferLamsWH hK d P fuel _ _ _ _
      · exact kExtKeep_failE _
    · exact kExtKeep_inferLamsLeafWH hK d P t n fvs stk

/-- `Bodies.inferW`: the lambda with a wanted type. -/
theorem kExtKeep_inferLamWH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (P e : H) : KExtKeep (inferLamWH K d P e) := by
  unfold inferLamWH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kExtKeep_bind (hK.infer d _) (fun tty => ?_)
    refine kExtKeep_bind (hK.whnf d tty) (fun wtty => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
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

/-- **The spine walk with the lambda's case**, given the knot one level down, the probe, the put and the body. -/
theorem kExtKeep_inferSpineWH {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit} {bodyW : Nat → H → H → RM (H × Bool)}
    (hp : ∀ a, KExtKeep (probe a)) (hq : ∀ a t, KExtKeep (put a t)) (hb : ∀ d W a, KExtKeep (bodyW d W a))
    {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (as : List H) :
    ∀ (ty : H) (acc : Array H), KExtKeep (inferSpineWH on probe put bodyW K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineWH]; exact kExtKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineWH]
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
      · refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta _) (fun b => ?_)
        split
        · exact ih _ _
        · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
      · exact kExtKeep_failE _

/-- The nest of lets (`inferLetsH`). -/
theorem kExtKeep_inferLetsH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (vs : Array H), KExtKeep (inferLetsH K d fuel t vs)
  | 0, t, vs => by
    rw [inferLetsH]; unfold inferLetsLeafH
    exact kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => hK.infer d ob)
  | fuel + 1, t, vs => by
    rw [inferLetsH]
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
    · unfold inferLetsLeafH
      exact kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => hK.infer d ob)

/-- The inference body at a let (`inferLetH`). -/
theorem kExtKeep_inferLetH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (ty v b : H) : KExtKeep (inferLetH K d ty v b) := by
  have hr : KExtKeep (viewE b >>= fun x => match x with
      | .letE _ _ _ => inferLetsH K d ConLeche.Cached.peelFuel b #[v]
      | _ => inst1H b v >>= fun ob => K.infer d ob) := by
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE b)) (fun x => ?_)
    split
    · exact kExtKeep_inferLetsH hK d _ _ _
    · exact kExtKeep_bind (kExtKeep_inst1H _ _ _) (fun ob => hK.infer d ob)
  unfold inferLetH
  refine kExtKeep_bind (hK.infer d ty) (fun tty => ?_)
  refine kExtKeep_bind (kExtKeep_ensureSortH hK d tty) (fun _ => ?_)
  refine kExtKeep_bind (hK.infer d v) (fun tv => ?_)
  refine kExtKeep_bind (hK.defeq d tv ty) (fun c => ?_)
  split
  · exact hr
  · exact kExtKeep_bind (kExtKeep_failE _) (fun _ => hr)

/-- `Bodies.infer` with the lambda's case (`inferSWB`). -/
theorem kExtKeep_inferSWB (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeepsX K) (d : Nat) (e : H) : KExtKeep (inferSWB fe eager K d e) := by
  unfold inferSWB inferBodyWH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kExtKeep_bind (hK.infer d hd) (fun tf => ?_)
    exact kExtKeep_inferSpineWH (fun a => kExtKeep_of_stateSame (by unfold keptTypeH; exact kStateSame_get_pure _))
      (fun a t => kExtKeep_putUM fe eager .infer a t) (fun d W a => kExtKeep_inferLamWH hK d W a) hK fe d _ _ _
  · exact kExtKeep_inferLetH hK d _ _ _
  · exact kExtKeep_inferBodySH hK fe hinst d e

theorem bodiesKeepX_m3BodiesU5_of (fe : EnvV)
    (hdefeq : ∀ e K, KnotKeepsX K → ∀ d a b, KExtKeep ((m3BodiesU5 fe).defeq e K d a b)) :
    BodiesKeepX (m3BodiesU5 fe) where
  whnfCore := fun e _ hK c d i =>
    ConLecheX86.Hand.Prove.F11.BelowKeep.WhnfCoreP.kExtKeep_whnfCoreBodyP hK fe e c d i
  whnf := fun e _ hK d i => kExtKeep_whnfBodyFH hK fe e d i
  infer := fun e _ hK d i => kExtKeep_inferSWB fe kExtKeep_instLevelParamsH e hK d i
  inferIO := fun e _ hK d i => kExtKeep_inferIOB fe kExtKeep_instLevelParamsH e hK d i
  defeq := hdefeq
  inferW := fun _ _ hK d i P => kExtKeep_inferLamWH hK d P i

/-- **The knot of U5's bodies keeps the store**, at every level and in both towers, given the defeq field. -/
theorem knotKeepsX_m3U5_of (fe : EnvV)
    (hdefeq : ∀ e K, KnotKeepsX K → ∀ d a b, KExtKeep ((m3BodiesU5 fe).defeq e K d a b)) (f : Nat) (e : Bool) :
    KnotKeepsX (knotH fe (m3BodiesU5 fe) f e) :=
  knotH_keepsX fe (bodiesKeepX_m3BodiesU5_of fe hdefeq) f e

end ConLecheX86.F2.Prove.F11.KeepU5
