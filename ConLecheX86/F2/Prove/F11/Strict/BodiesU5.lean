import ConLecheX86.F2.Model2.U5
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.ProjOne

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F11.Strict.M3c

namespace ConLecheX86.F2.Prove.F11.Strict.Infer

variable {dd : Nat}

open ConLecheX86.F2.Prove.F11.Strict.Infer

theorem st_lamDomSH (d : Nat) (fvs : Array H) (a : H) (j : Nat) :
    St dd (lamDomSHF2 d fvs a j) := by
  unfold lamDomSHF2
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  split
  · exact st_pure _
  split
  · refine st_bind (rd_viewE _) (fun v => ?_)
    split
    · exact Knot.st_closeH _ _ _ _
    · exact st_throw _
  · exact st_throw _

theorem st_inferLamsOutSH (d : Nat) (fvs : Array H) :
    ∀ (stk : List H) (j : Nat) (cur : H), St dd (inferLamsOutSHF2 d fvs stk j cur)
  | [], _, _ => by rw [inferLamsOutSHF2]; exact st_pure _
  | _ :: rest, j, _ => by
    rw [inferLamsOutSHF2]
    refine st_bind (st_lamDomSH _ _ _ _) (fun tyAbs => ?_)
    refine st_bind (M3c.st_mkE _) (fun node => ?_)
    exact st_inferLamsOutSH d fvs rest (j - 1) node

theorem st_inferLamsLeafSH {K : KnotH} (hK : StKnot K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : St (d + n) (inferLamsLeafSHF2 K d t n fvs stk) := by
  unfold inferLamsLeafSHF2
  refine st_bind (st_instListRevH _ _ _) (fun ob => ?_)
  refine st_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine st_bind (Knot.st_closeH _ _ _ _) (fun cur => ?_)
  exact st_inferLamsOutSH d fvs stk (n - 1) cur

theorem st_inferLamsSH {K : KnotH} (hK : StKnot K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      St (d + n) (inferLamsSHF2 K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    rw [inferLamsSHF2]; exact st_inferLamsLeafSH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    rw [inferLamsSHF2]
    refine st_bind (rd_viewE t) (fun v => ?_)
    split
    · refine st_bind (st_instListRevH _ _ _) (fun tyo => ?_)
      refine st_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine st_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine st_bind (rd_viewE wtty) (fun v2 => ?_)
      split
      · refine Knot.st_withOpen (fun fv => ?_)
        exact st_inferLamsSH hK d fuel _ _ _ _
      · exact st_failE _
    · exact st_inferLamsLeafSH hK d t n fvs stk

theorem rd_domMatchH (e : H) (vs : Array H) (t : H) : St dd (domMatchH e vs t) := by
  unfold domMatchH; exact st_get_pure (fun _ => rfl)

theorem st_inferSpineDH {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat)
    (as : List H) : ∀ (ty : H) (acc : Array H), St depth (inferSpineDHF2 K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineDHF2]; exact st_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineDHF2]
    refine st_bind (rd_viewE ty) (fun v => ?_)
    split
    · refine st_bind (hK.infer depth a) (fun ta => ?_)
      refine st_bind (rd_domMatchH _ _ _) (fun m => ?_)
      by_cases hm : m = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
        exact ih _ _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
        refine st_bind (st_instListRevH _ _ _) (fun dom' => ?_)
        refine st_bind (st_defeqArgH hK fe depth a ta dom') (fun b => ?_)
        by_cases hb : b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
          exact ih _ _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
          exact st_bind (st_failE _) (fun _ => ih _ _)
    · refine st_bind (st_instListRevH _ _ _) (fun ty' => ?_)
      refine st_bind (hK.whnf depth ty') (fun w => ?_)
      refine st_bind (rd_viewE w) (fun v2 => ?_)
      split
      · refine st_bind (hK.infer depth a) (fun ta => ?_)
        refine st_bind (st_defeqArgH hK fe depth a ta _) (fun b => ?_)
        by_cases hb : b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
          exact ih _ _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
          exact st_bind (st_failE _) (fun _ => ih _ _)
      · exact st_failE _

/-- The count of a nest's binders. -/
theorem st_nestLenH {pk : H → RM (Option H)} (hpk : ∀ {dp : Nat} a, St dp (pk a)) {pi : Bool} {dp : Nat} : ∀ (fuel : Nat) (t : H) (n : Nat), St dp (nestLenH pk pi fuel t n)
  | 0, _, _ => by unfold nestLenH; exact st_pure _
  | fuel + 1, t, n => by
    unfold nestLenH
    refine st_bind ?_ (fun o => ?_)
    · unfold nestNextH
      refine st_bind (rd_viewE t) (fun v => ?_)
      split <;> exact st_pure _
    split
    · exact st_pure _
    · refine st_bind ?_ (fun b => ?_)
      · unfold nestEndH
        split
        · exact st_pure _
        refine st_get_bind (fun _ => rfl) (fun s => ?_)
        split
        · exact st_pure _
        · exact st_bind (hpk _) (fun _ => st_pure _)
      split
      · exact st_pure _
      · exact st_nestLenH hpk fuel _ _

theorem st_inferBodySH {pk : H → RM (Option H)} (hpk : ∀ {dp : Nat} a, St dp (pk a)) {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (depth : Nat) (e : H) :
    St depth (inferBodySHF2 pk K fe depth e) := by
  unfold inferBodySHF2
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · exact st_bind (st_mkL _) (fun _ => st_mkE _)
  · split
    · exact st_pure _
    · exact st_failE _
  · refine st_bind (rd_findC fe _) (fun o => ?_)
    split
    · refine st_bind (rd_unknownConstErrorH fe _)
        (fun err => ?_)
      exact st_failE _
    · refine st_bind (rd_lsLen _) (fun usl => ?_)
      refine st_guard (fun _ => ?_)
      exact st_constTyAtFH fe (fun _ => st_constTyOfH fe hinst _ _) e
  · refine st_bind (rd_natLitH fe) (fun b => ?_)
    split
    · refine st_bind (st_get_pure (fun _ => rfl)) (fun m => ?_)
      split
      · exact st_failE _
      · refine st_bind (rd_nameNat fe) (fun ni => ?_)
        refine st_bind st_lsNil (fun nil => ?_)
        exact st_mkE _
    · exact st_failE _
  · exact st_litTypeH fe _
  · refine st_bind (hK.infer depth _) (fun tty => ?_)
    refine st_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine st_bind (rd_viewE wtty) (fun v2 => ?_)
    split
    · refine Knot.st_withOpen (fun fv => ?_)
      refine st_bind (st_nestLenH hpk _ _ _) (fun n => ?_)
      exact st_inferPisH hK depth _ _ _ _ _
    · exact st_failE _
  · refine st_bind (hK.infer depth _) (fun tty => ?_)
    refine st_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine st_bind (rd_viewE wtty) (fun v2 => ?_)
    split
    · refine Knot.st_withOpen (fun fv => ?_)
      refine st_bind (st_nestLenH hpk _ _ _) (fun n => ?_)
      exact st_inferLamsSH hK depth _ _ _ _ _
    · exact st_failE _
  · refine st_bind (rd_getAppFnH e) (fun hd => ?_)
    refine st_bind (rd_getAppArgsH e) (fun args => ?_)
    refine st_bind (hK.infer depth hd) (fun tf => ?_)
    exact st_inferSpineDH hK fe depth _ _ _
  · exact st_inferProjH hK fe hinst depth _ _ _
  · refine st_bind (hK.infer depth _) (fun tty => ?_)
    refine st_bind (st_ensureSortH hK depth tty) (fun _ => ?_)
    refine st_bind (hK.infer depth _) (fun tv => ?_)
    refine st_bind (hK.defeq depth tv _) (fun b => ?_)
    refine st_guard (fun _ => ?_)
    refine st_bind (st_inst1H _ _ _) (fun ob => ?_)
    exact hK.infer depth ob
  · exact st_failE _

theorem st_lamWalkH (L : List H) : ∀ p : H, St dd (lamWalkH p L) := by
  induction L with
  | nil => intro p; rw [lamWalkH]; exact st_pure _
  | cons ty rest ih =>
    intro p
    rw [lamWalkH]
    refine st_bind (rd_viewE p) (fun v => ?_)
    split
    · split
      · exact ih _
      · exact st_pure _
    · exact st_pure _

theorem st_lamCloseWH (d : Nat) (n : Nat) (fvs : Array H) (stk : List H) (bt : H) : St dd (lamCloseWHF2 d n fvs stk bt) := by
  unfold lamCloseWHF2
  refine st_bind (Knot.st_closeH _ _ _ _) (fun cur => ?_)
  exact st_bind (st_inferLamsOutSH d fvs stk (n - 1) cur) (fun _ => st_pure _)

theorem st_lamWantH {K : KnotH} (hK : StKnot K) (d : Nat) (P : H) (n : Nat) (fvs : Array H) (stk : List H) (bt p : H) :
    St (d + n) (lamWantHF2 K d P n fvs stk bt p) := by
  unfold lamWantHF2
  refine st_bind (by unfold domMatchCallH; exact st_get_pure (fun _ => rfl)) (fun m => ?_)
  split
  · exact st_pure _
  · refine st_bind (st_instListRevH _ _ _) (fun p' => ?_)
    split
    · exact st_pure _
    · refine st_bind (hK.defeq (d + n) bt p') (fun b => ?_)
      split
      · exact st_pure _
      · exact st_lamCloseWH d n fvs stk bt

theorem st_inferLamsLeafWH {K : KnotH} (hK : StKnot K) (d : Nat) (P t : H) (n : Nat) (fvs : Array H) (stk : List H) :
    St (d + n) (inferLamsLeafWHF2 K d P t n fvs stk) := by
  unfold inferLamsLeafWHF2
  refine st_bind (st_instListRevH _ _ _) (fun ob => ?_)
  refine st_bind (hK.infer (d + n) ob) (fun bt => ?_)
  unfold lamLeafTailWHF2
  split
  · exact st_lamCloseWH d n fvs stk bt
  · refine st_bind (by unfold noLooseH; exact st_get_pure (fun _ => rfl)) (fun m => ?_)
    split
    · refine st_bind (st_lamWalkH _ _) (fun o => ?_)
      split
      · exact st_lamCloseWH d n fvs stk bt
      · exact st_lamWantH hK d P n fvs stk bt _
    · exact st_lamCloseWH d n fvs stk bt

theorem st_inferLamsWH {K : KnotH} (hK : StKnot K) (d : Nat) (P : H) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H), St (d + n) (inferLamsWHF2 K d P fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    rw [inferLamsWHF2]; exact st_inferLamsLeafWH hK d P t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    rw [inferLamsWHF2]
    refine st_bind (rd_viewE t) (fun v => ?_)
    split
    · refine st_bind (st_instListRevH _ _ _) (fun tyo => ?_)
      refine st_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine st_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine st_bind (rd_viewE wtty) (fun v2 => ?_)
      split
      · refine Knot.st_withOpen (fun fv => ?_)
        exact st_inferLamsWH hK d P fuel _ _ _ _
      · exact st_failE _
    · exact st_inferLamsLeafWH hK d P t n fvs stk

theorem st_inferLamWH {pk : H → RM (Option H)} (hpk : ∀ {dp : Nat} a, St dp (pk a)) {K : KnotH} (hK : StKnot K) (d : Nat) (P e : H) :
    St d (inferLamWHF2 pk K d P e) := by
  unfold inferLamWHF2
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · refine st_bind (hK.infer d _) (fun tty => ?_)
    refine st_bind (hK.whnf d tty) (fun wtty => ?_)
    refine st_bind (rd_viewE wtty) (fun v2 => ?_)
    split
    · refine Knot.st_withOpen (fun fv => ?_)
      refine st_bind (st_nestLenH hpk _ _ _) (fun n => ?_)
      exact st_inferLamsWH hK d P _ _ _ _ _
    · exact st_failE _
  · exact st_failE _

theorem st_lamArgH {probe : H → RM (Option H)} (hp : ∀ {dp : Nat} a, St dp (probe a)) (dom a : H) : St dd (lamArgH probe dom a) := by
  unfold lamArgH
  refine st_bind (rd_viewE a) (fun v => ?_)
  split
  · refine st_bind (hp a) (fun o => ?_)
    split
    · exact st_pure _
    · refine st_bind (rd_viewE dom) (fun w => ?_)
      split <;> exact st_pure _
  · exact st_pure _

/-- The spine walk without the short ways. -/
theorem st_inferSpineEH {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat) (as : List H) :
    ∀ (ty : H) (acc : Array H), St depth (inferSpineEHF2 K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineEHF2]; exact st_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineEHF2]
    refine st_bind (rd_viewE ty) (fun v => ?_)
    split
    · refine st_bind (hK.infer depth a) (fun ta => ?_)
      refine st_bind (st_instListRevH _ _ _) (fun dom' => ?_)
      refine st_bind (st_defeqArgH hK fe depth a ta dom') (fun b => ?_)
      split
      · exact ih _ _
      · exact st_bind (st_failE _) (fun _ => ih _ _)
    · refine st_bind (st_instListRevH _ _ _) (fun ty' => ?_)
      refine st_bind (hK.whnf depth ty') (fun w => ?_)
      refine st_bind (rd_viewE w) (fun v2 => ?_)
      split
      · refine st_bind (hK.infer depth a) (fun ta => ?_)
        refine st_bind (st_instListRevH _ _ _) (fun dom' => ?_)
        refine st_bind (st_defeqArgH hK fe depth a ta dom') (fun b => ?_)
        split
        · exact ih _ _
        · exact st_bind (st_failE _) (fun _ => ih _ _)
      · exact st_failE _

theorem st_inferSpineWH {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit} {bodyW : Nat → H → H → RM (H × Bool)}
    (hp : ∀ {dp : Nat} a, St dp (probe a)) (hq : ∀ {dp : Nat} a t, St dp (put a t)) (hb : ∀ d W a, St d (bodyW d W a))
    {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat) (as : List H) :
    ∀ (ty : H) (acc : Array H), St depth (inferSpineWHF2 on probe put bodyW K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineWHF2]; exact st_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineWHF2]
    refine st_bind (rd_viewE ty) (fun v => ?_)
    split
    · refine st_bind (by split <;> first | exact st_lamArgH hp _ _ | exact st_pure _) (fun w => ?_)
      split
      · refine st_bind (st_instListRevH _ _ _) (fun dom' => ?_)
        refine st_bind (hb depth dom' a) (fun r => ?_)
        split
        · split
          · exact ih _ _
          · exact st_bind (hq _ _) (fun _ => ih _ _)
        · refine st_bind (hq _ _) (fun _ => ?_)
          refine st_bind (st_defeqArgH hK fe depth a _ dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact st_bind (st_failE _) (fun _ => ih _ _)
      · refine st_bind (hK.infer depth a) (fun ta => ?_)
        refine st_bind (rd_domMatchH _ _ _) (fun m => ?_)
        split
        · exact ih _ _
        · refine st_bind (st_instListRevH _ _ _) (fun dom' => ?_)
          refine st_bind (st_defeqArgH hK fe depth a ta dom') (fun b => ?_)
          split
          · exact ih _ _
          · exact st_bind (st_failE _) (fun _ => ih _ _)
    · refine st_bind (st_instListRevH _ _ _) (fun ty' => ?_)
      refine st_bind (hK.whnf depth ty') (fun w => ?_)
      refine st_bind (rd_viewE w) (fun v2 => ?_)
      split
      · refine st_bind ((by unfold noVarH; exact st_get_pure (fun _ => rfl))) (fun c => ?_)
        split
        case isFalse => exact st_inferSpineEH hK fe depth (a :: rest) _ _
        refine st_bind (hK.infer depth a) (fun ta => ?_)
        refine st_bind (st_defeqArgH hK fe depth a ta _) (fun b => ?_)
        split
        · exact ih _ _
        · exact st_bind (st_failE _) (fun _ => ih _ _)
      · exact st_failE _

/-- The arguments behind the head's type, by either walk. -/
theorem st_inferSpineAH {on : Bool} {probe : H → RM (Option H)} {put : H → H → RM Unit} {bodyW : Nat → H → H → RM (H × Bool)}
    (hp : ∀ {dp : Nat} a, St dp (probe a)) (hq : ∀ {dp : Nat} a t, St dp (put a t)) (hb : ∀ d W a, St d (bodyW d W a))
    {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat) (e tf : H) (as : List H) :
    St depth (inferSpineAHF2 on probe put bodyW K fe depth e tf as) := by
  unfold inferSpineAHF2
  exact st_get_bind (fun _ => rfl) (fun s => st_ite (st_inferSpineWH hp hq hb hK fe depth as tf _) (st_inferSpineEH hK fe depth as tf _))

theorem st_inferLetsH {K : KnotH} (hK : StKnot K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (vs : Array H), St d (inferLetsHF2 K d fuel t vs)
  | 0, t, vs => by
    rw [inferLetsHF2]; unfold inferLetsLeafHF2
    exact st_bind (st_instListRevH _ _ _) (fun ob => hK.infer d ob)
  | fuel + 1, t, vs => by
    rw [inferLetsHF2]
    refine st_bind (rd_viewE t) (fun v => ?_)
    split
    · refine st_bind (st_instListRevH _ _ _) (fun tyo => ?_)
      refine st_bind (hK.infer d tyo) (fun tty => ?_)
      refine st_bind (st_ensureSortH hK d tty) (fun _ => ?_)
      refine st_bind (st_instListRevH _ _ _) (fun vo => ?_)
      refine st_bind (hK.infer d vo) (fun tv => ?_)
      refine st_bind (hK.defeq d tv tyo) (fun b => ?_)
      split
      · exact st_inferLetsH hK d fuel _ _
      · exact st_bind (st_failE _) (fun _ => st_inferLetsH hK d fuel _ _)
    · unfold inferLetsLeafHF2
      exact st_bind (st_instListRevH _ _ _) (fun ob => hK.infer d ob)

theorem st_inferLetH {K : KnotH} (hK : StKnot K) (d : Nat) (ty v b : H) : St d (inferLetHF2 K d ty v b) := by
  have hr : St d (viewE b >>= fun x => match x with
      | .letE _ _ _ => inferLetsHF2 K d ConLeche.Cached.peelFuel b #[v]
      | _ => inst1HF2 b v >>= fun ob => K.infer d ob) := by
    refine st_bind (rd_viewE b) (fun x => ?_)
    split
    · exact st_inferLetsH hK d _ _ _
    · exact st_bind (st_inst1H _ _ _) (fun ob => hK.infer d ob)
  unfold inferLetHF2
  refine st_bind (hK.infer d ty) (fun tty => ?_)
  refine st_bind (st_ensureSortH hK d tty) (fun _ => ?_)
  refine st_bind (hK.infer d v) (fun tv => ?_)
  refine st_bind (hK.defeq d tv ty) (fun c => ?_)
  split
  · exact hr
  · exact st_bind (st_failE _) (fun _ => hr)

/-- The kept type that a term was accepted at: its put. -/
theorem st_wantPutH {d : Nat} (eager : Bool) (fe : EnvV) (a W : H) : St d (wantPutH eager fe a W) := by
  unfold wantPutH wantPut1H
  refine st_get_bind (fun _ => rfl) (fun s => st_ite (st_ite (st_pure _) ?_) (st_pure _))
  exact st_bind (ConLecheX86.Prove.F11.Strict.st_freshH fe a) (fun _ => ConLecheX86.Prove.F11.Strict.st_pass
    (ConLecheX86.Prove.F11.Strict.Pass.ite (p := fun s => s.store.resBit a = true) (fun _ => Iff.rfl) (ConLecheX86.Prove.F11.Strict.pass_xPut a _) .id))

theorem st_inferLamKH {eager : Bool} {fe : EnvV} {bodyW : Nat → H → H → RM (H × Bool)} (hb : ∀ d W a, St d (bodyW d W a)) (d : Nat) (W a : H) :
    St d (inferLamKH eager fe bodyW d W a) := by
  unfold inferLamKH
  refine st_bind (by unfold wantGetH; exact st_get_pure (fun _ => rfl)) (fun o => st_ite (st_pure _) ?_)
  refine st_bind (hb d W a) (fun r => ?_)
  split
  · exact st_bind (st_wantPutH _ _ _ _) (fun _ => st_pure _)
  · exact st_pure _

theorem st_inferSWB (L : Lim2) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (eager : Bool) {K : KnotH}
    (hK : StKnot K) (d : Nat) (e : H) : St d (inferSWBF2 L fe eager K d e) := by
  unfold inferSWBF2 inferBodyWHF2
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · refine st_bind (rd_getAppFnH e) (fun hd => ?_)
    refine st_bind (rd_getAppArgsH e) (fun args => ?_)
    refine st_bind (hK.infer d hd) (fun tf => ?_)
    exact st_inferSpineAH (fun a => (by unfold keptTypeH; exact st_get_pure (fun _ => rfl)))
      (fun a t => Knot.st_putUM L fe eager .infer a t) (fun d W a => st_inferLamKH (fun d W a => st_inferLamWH (st_probeU _ _ _) hK d W a) d W a) hK fe d _ _ _
  · exact st_inferLetH hK d _ _ _
  · exact st_inferBodySH (st_probeU _ _ _) hK fe hinst d e

end ConLecheX86.F2.Prove.F11.Strict.Infer

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.F2.Prove.F11.Strict.M3a
open ConLecheX86.F2.Prove.F11.Strict.M3aShared
open ConLecheX86.F2.Prove.F11.Strict.PropPW
open ConLecheX86.F2.Prove.F11.Strict.Iota
open ConLecheX86.F2.Prove.F11.Strict.WhnfCore

namespace ConLecheX86.F2.Prove.F11.Strict.Defeq

variable {dd : Nat}

open ConLecheX86.F2.Prove.F11.Strict.Defeq

set_option maxHeartbeats 2000000 in
theorem st_lazyDeltaReductionGH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (LDS : Nat → H → H → RM DeltaStepH) (hLDS : ∀ d a b, St d (LDS d a b))
    (depth : Nat) : ∀ (n : Nat) (a b : H),
    St depth (lazyDeltaReductionGHF2 eager K fe LDS depth n a b) := by
  intro n
  induction n with
  | zero => intro a b; rw [lazyDeltaReductionGHF2]; exact st_throw _
  | succ n ih =>
    intro a b
    rw [lazyDeltaReductionGHF2]
    refine st_bind (st_defeqOffsetH hK fe depth a b) (fun o => ?_)
    split
    · exact st_pure _
    · refine st_bind (rd_hasFvarH a) (fun _ => ?_)
      refine st_bind (rd_hasFvarH b) (fun _ => ?_)
      refine st_bind ?_ (fun o₁ => ?_)
      · refine st_ite ?_ (st_pure _)
        exact M3c.st_reduceNatH hK _ _ _
      · split
        · exact st_bind (hK.defeq _ _ _) (fun _ => st_pure _)
        · refine st_bind ?_ (fun o₂ => ?_)
          · refine st_ite ?_ (st_pure _)
            exact M3c.st_reduceNatH hK _ _ _
          · split
            · exact st_bind (hK.defeq _ _ _) (fun _ => st_pure _)
            · refine st_bind (hLDS depth _ _) (fun st => ?_)
              split
              · exact ih _ _
              · exact st_pure _
              · exact st_pure _
              · exact st_pure _

set_option maxHeartbeats 2000000 in
theorem st_lazyDeltaProjReductionGH {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (LDS : Nat → H → H → RM DeltaStepH) (hLDS : ∀ d a b, St d (LDS d a b))
    (depth : Nat) (sn : H) (i : Nat) : ∀ (n : Nat) (a b : H),
    St depth (lazyDeltaProjReductionGHF2 K fe LDS depth sn i n a b) := by
  intro n
  induction n with
  | zero => intro a b; rw [lazyDeltaProjReductionGHF2]; exact st_throw _
  | succ n ih =>
    intro a b
    rw [lazyDeltaProjReductionGHF2]
    refine st_bind (hLDS depth a b) (fun st => ?_)
    split
    · exact ih _ _
    · exact st_pure _
    · refine st_bind (M3a.st_reduceProjCoreH _ _ _ _) (fun o => ?_)
      split
      · refine st_bind (M3a.st_reduceProjCoreH _ _ _ _) (fun o' => ?_)
        split
        · exact hK.defeq _ _ _
        · exact hK.defeq _ _ _
      · exact hK.defeq _ _ _
    · refine st_bind (M3a.st_reduceProjCoreH _ _ _ _) (fun o => ?_)
      split
      · refine st_bind (M3a.st_reduceProjCoreH _ _ _ _) (fun o' => ?_)
        split
        · exact hK.defeq _ _ _
        · exact hK.defeq _ _ _
      · exact hK.defeq _ _ _

set_option maxHeartbeats 1000000 in
theorem st_defeqProjPairGH {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (LDS : Nat → H → H → RM DeltaStepH) (hLDS : ∀ d a b, St d (LDS d a b))
    (depth : Nat) (a b : H) : St depth (defeqProjPairGHF2 K fe LDS depth a b) := by
  unfold defeqProjPairGHF2
  refine st_bind (rd_viewE a) (fun va => ?_)
  refine st_bind (rd_viewE b) (fun vb => ?_)
  split
  · refine st_ite ?_ (st_pure _)
    exact st_lazyDeltaProjReductionGH hK fe LDS hLDS depth _ _ _ _ _
  · exact st_pure _

set_option maxHeartbeats 2000000 in
theorem st_defeqLazyGH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (PI : Nat → H → H → RM Bool) (LDS : Nat → H → H → RM DeltaStepH)
    (hPI : ∀ d a b, St d (PI d a b)) (hLDS : ∀ d a b, St d (LDS d a b))
    (depth : Nat) (a b : H) : St depth (defeqLazyGHF2 eager K fe PI LDS depth a b) := by
  unfold defeqLazyGHF2
  refine st_bind (st_quickDefEqH hK depth a b) (fun o => ?_)
  split
  · exact st_pure _
  · refine st_bind (hPI depth a b) (fun _ => ?_)
    refine st_ite (st_pure _) ?_
    refine st_bind (hK.whnfCore _ _ _) (fun a' => ?_)
    refine st_bind (hK.whnfCore _ _ _) (fun b' => ?_)
    refine st_bind (st_quickDefEqH hK depth a' b') (fun o' => ?_)
    split
    · exact st_pure _
    · refine st_bind (st_lazyDeltaReductionGH hK eager fe LDS hLDS depth _ a' b') (fun r => ?_)
      split
      · exact st_pure _
      · refine st_bind (st_defeqProjPairGH hK fe LDS hLDS depth _ _) (fun _ => ?_)
        refine st_ite (st_pure _) ?_
        refine st_bind (rd_headIsProjH _) (fun _ => ?_)
        refine st_bind (rd_headIsProjH _) (fun _ => ?_)
        refine st_ite (st_defeqStuckH hK eager fe depth _ _) ?_
        refine st_bind (hK.whnfCore _ _ _) (fun a₂ => ?_)
        refine st_bind (hK.whnfCore _ _ _) (fun b₂ => ?_)
        refine st_ite (st_defeqStuckH hK eager fe depth _ _) ?_
        exact hK.defeq _ _ _

set_option maxHeartbeats 1000000 in
theorem st_defeqBodyGH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (PI : Nat → H → H → RM Bool) (LDS : Nat → H → H → RM DeltaStepH)
    (hPI : ∀ d a b, St d (PI d a b)) (hLDS : ∀ d a b, St d (LDS d a b))
    (depth : Nat) (a b : H) : St depth (defeqBodyGHF2 eager K fe PI LDS depth a b) := by
  unfold defeqBodyGHF2
  refine st_ite (st_pure _) ?_
  refine st_bind (rd_ctorTargetForH fe eager a b)
    (fun o => ?_)
  split
  · refine st_bind (hK.whnf _ _) (fun w => ?_)
    refine st_bind (rd_ctorHeadAgainstH fe _ _)
      (fun o' => ?_)
    split
    · exact st_defeqLazyGH hK eager fe PI LDS hPI hLDS depth _ _
    · exact st_pure _
    · exact st_defeqLazyGH hK eager fe PI LDS hPI hLDS depth a b
  · refine st_bind (rd_ctorTargetForH fe eager b a)
      (fun o => ?_)
    split
    · refine st_bind (hK.whnf _ _) (fun w => ?_)
      refine st_bind (rd_ctorHeadAgainstH fe _ _)
        (fun o' => ?_)
      split
      · exact st_defeqLazyGH hK eager fe PI LDS hPI hLDS depth _ _
      · exact st_pure _
      · exact st_defeqLazyGH hK eager fe PI LDS hPI hLDS depth a b
    · exact st_defeqLazyGH hK eager fe PI LDS hPI hLDS depth a b

theorem st_defeqBodyBG (PI : Bool → KnotH → Nat → H → H → RM Bool)
    (LDS : Bool → KnotH → Nat → H → H → RM DeltaStepH)
    (hPI : ∀ (eager : Bool) (K : KnotH), StKnot K → ∀ d a b, St d (PI eager K d a b))
    (hLDS : ∀ (eager : Bool) (K : KnotH), StKnot K → ∀ d a b, St d (LDS eager K d a b))
    {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool)
    (depth : Nat) (a b : H) : St depth (defeqBodyBGF2 PI LDS fe eager K depth a b) := by
  unfold defeqBodyBGF2
  exact st_defeqBodyGH hK eager fe _ _ (hPI eager K hK) (hLDS eager K hK) depth a b

set_option maxHeartbeats 1000000 in
theorem st_propIrrelSH {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat) (a b : H) :
    St depth (propIrrelSHF2 K fe depth a b) := by
  unfold propIrrelSHF2
  refine st_bind (PropPW.st_proofPWLH fe a) (fun _ => ?_)
  refine st_ite (st_pure _) ?_
  refine st_bind (PropPW.st_proofPWLH fe b) (fun _ => ?_)
  (repeat' (first
       | with_reducible (first
           | exact st_pure _
           | exact st_throw _
           | with_reducible refine st_get_bind ?_ (fun _ => ?_)
           | exact fun _ => rfl
           | exact st_mkProjH _ _ _
           | exact st_M3cProjNodesH _ _ _
           | exact rd_viewE _
           | exact rd_viewS _
           | exact rd_levelsH _
           | exact rd_levelsNilQH _
           | exact rd_hasFvarH _
           | exact rd_headViewH _
           | exact rd_liftFueledH _
           | exact rd_headHintH _ _
           | exact rd_unfoldableHeadH _ _
           | exact rd_sameConstHeadsH _ _
           | exact rd_etaCtorShapeH _ _
           | exact rd_etaCtorPartialH _ _
           | exact rd_recEtaPartialH _ _
           | exact rd_ioNeutralH _
           | exact rd_isForallEH _
           | exact rd_isNatZeroH _ _
           | exact rd_headIsProjH _
           | exact rd_binderPairH? _ _ _
           | exact rd_ctorTargetForH _ _ _ _
           | exact rd_ctorHeadAgainstH _ _ _
           | exact rd_isLitH _
           | exact rd_findC _ _
           | exact rd_findTableC _ _
           | exact rd_lsLen _
           | exact rd_Red_appFn _
           | exact rd_Red_appArgs _
           | exact rd_Red_appArgsArr _
           | exact rd_Red_numArgs _
           | exact st_mkFVarH _ _
           | exact st_mkLamH _ _
           | exact M3c.st_mkAppH _ _
           | exact M3c.st_mkNatLitH _
           | exact Knot.st_closeH _ _ _ _
           | exact M3c.st_levelZeroH
           | exact M3c.st_Red_mkE _
           | exact M3c.st_Red_inst1 _ _ _
           | exact M3c.st_Red_instRev _ _ _
           | exact M3a.st_Red_strLitH _
           | exact M3a.st_Red_strLitToCtor _
           | exact st_isEquivLsH _ _
           | exact M3a.st_isEquivLH _ _
           | exact Iota.st_isEquivListLH _ _
           | exact st_natPredH? _ _
           | exact Iota.st_projNodesH _ _ _
           | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
       | with_reducible (first
          | exact StKnot.whnf hK _ _
          | exact StKnot.infer hK _ _
          | exact StKnot.inferIO hK _ _
          | exact StKnot.defeq hK _ _ _
          | exact StKnot.whnfCore hK _ _ _
          | exact st_defEqListH hK _ _ _ _ _
          | exact M3aShared.st_proofIrrelH hK _ _ _ _ _
          | exact M3aShared.st_unitLikeLoopH hK _ _ _ _ _
          | exact M3c.st_reduceNatH hK _ _ _
          | exact M3a.st_reduceProjCoreH _ _ _ _
          | exact Iota.st_iotaRecAtH hK _ _ _ _)
       | with_reducible (refine st_ite ?_ ?_)
       | with_reducible (refine Knot.st_withOpen (fun _ => ?_))
       | with_reducible (refine st_bind ?_ (fun _ => ?_))
       | split))

theorem st_fusedTermH (e v : H) (args : List H) : St dd (fusedTermHF2 e v args) := by
  unfold fusedTermHF2
  split
  · exact st_pure _
  · refine st_bind (rd_viewE v) (fun w => ?_)
    split
    · refine st_bind (M3a.st_betaPeelH _ _ _ _ _) (fun st => ?_)
      split
      · exact st_pure _
      · exact st_pure _
    · exact M3c.st_Red_mkAppN _ _

set_option maxHeartbeats 1000000 in
theorem st_unfoldWhnfCH {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (depth : Nat) (e : H) :
    St depth (unfoldWhnfCHF2 K fe depth e) := by
  unfold unfoldWhnfCHF2
  repeat' (first
    | with_reducible (first
        | exact st_pure _
        | exact st_throw _
        | with_reducible refine st_get_bind ?_ (fun _ => ?_)
        | exact fun _ => rfl
        | exact st_mkProjH _ _ _
        | exact st_M3cProjNodesH _ _ _
        | exact rd_viewE _
        | exact rd_viewS _
        | exact rd_levelsH _
        | exact rd_levelsNilQH _
        | exact rd_hasFvarH _
        | exact rd_headViewH _
        | exact rd_liftFueledH _
        | exact rd_headHintH _ _
        | exact rd_unfoldableHeadH _ _
        | exact rd_sameConstHeadsH _ _
        | exact rd_etaCtorShapeH _ _
        | exact rd_etaCtorPartialH _ _
        | exact rd_recEtaPartialH _ _
        | exact rd_ioNeutralH _
        | exact rd_isForallEH _
        | exact rd_isNatZeroH _ _
        | exact rd_headIsProjH _
        | exact rd_binderPairH? _ _ _
        | exact rd_ctorTargetForH _ _ _ _
        | exact rd_ctorHeadAgainstH _ _ _
        | exact rd_isLitH _
        | exact rd_findC _ _
        | exact rd_findTableC _ _
        | exact rd_lsLen _
        | exact rd_Red_appFn _
        | exact rd_Red_appArgs _
        | exact rd_Red_appArgsArr _
        | exact rd_Red_numArgs _
        | exact st_mkFVarH _ _
        | exact st_mkLamH _ _
        | exact M3c.st_mkAppH _ _
        | exact M3c.st_mkNatLitH _
        | exact Knot.st_closeH _ _ _ _
        | exact M3c.st_levelZeroH
        | exact M3c.st_Red_mkE _
        | exact M3c.st_Red_inst1 _ _ _
        | exact M3c.st_Red_instRev _ _ _
        | exact M3a.st_Red_strLitH _
        | exact M3a.st_Red_strLitToCtor _
        | exact st_isEquivLsH _ _
        | exact M3a.st_isEquivLH _ _
        | exact Iota.st_isEquivListLH _ _
        | exact st_natPredH? _ _
        | exact Iota.st_projNodesH _ _ _
        | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
    | with_reducible (first
       | exact rd_Red_findC _ _
       | exact M3c.st_constValH _ hinst _
       | exact st_fusedTermH _ _ _
       | exact StKnot.whnfCore hK _ _ _)
    | with_reducible (refine st_ite ?_ ?_)
    | with_reducible (refine st_bind ?_ (fun _ => ?_))
    | split)

theorem st_askConstValH (fe : EnvV) (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (h : H) : St dd (askConstValHF2 fe h) := by
  unfold askConstValHF2
  refine st_bind (st_probeConstVal _) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_asks (M3c.st_constValH fe hinst h)

set_option maxHeartbeats 1000000 in
theorem st_unfoldFusedH (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (e : H) :
    St dd (unfoldFusedHF2 fe e) := by
  unfold unfoldFusedHF2
  repeat' (first
    | with_reducible (first
        | exact st_pure _
        | exact st_throw _
        | with_reducible refine st_get_bind ?_ (fun _ => ?_)
        | exact fun _ => rfl
        | exact st_mkProjH _ _ _
        | exact st_M3cProjNodesH _ _ _
        | exact rd_viewE _
        | exact rd_viewS _
        | exact rd_levelsH _
        | exact rd_levelsNilQH _
        | exact rd_hasFvarH _
        | exact rd_headViewH _
        | exact rd_liftFueledH _
        | exact rd_headHintH _ _
        | exact rd_unfoldableHeadH _ _
        | exact rd_sameConstHeadsH _ _
        | exact rd_etaCtorShapeH _ _
        | exact rd_etaCtorPartialH _ _
        | exact rd_recEtaPartialH _ _
        | exact rd_ioNeutralH _
        | exact rd_isForallEH _
        | exact rd_isNatZeroH _ _
        | exact rd_headIsProjH _
        | exact rd_binderPairH? _ _ _
        | exact rd_ctorTargetForH _ _ _ _
        | exact rd_ctorHeadAgainstH _ _ _
        | exact rd_isLitH _
        | exact rd_findC _ _
        | exact rd_findTableC _ _
        | exact rd_lsLen _
        | exact rd_Red_appFn _
        | exact rd_Red_appArgs _
        | exact rd_Red_appArgsArr _
        | exact rd_Red_numArgs _
        | exact st_mkFVarH _ _
        | exact st_mkLamH _ _
        | exact M3c.st_mkAppH _ _
        | exact M3c.st_mkNatLitH _
        | exact Knot.st_closeH _ _ _ _
        | exact M3c.st_levelZeroH
        | exact M3c.st_Red_mkE _
        | exact M3c.st_Red_inst1 _ _ _
        | exact M3c.st_Red_instRev _ _ _
        | exact M3a.st_Red_strLitH _
        | exact M3a.st_Red_strLitToCtor _
        | exact st_isEquivLsH _ _
        | exact M3a.st_isEquivLH _ _
        | exact Iota.st_isEquivListLH _ _
        | exact st_natPredH? _ _
        | exact Iota.st_projNodesH _ _ _
        | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
    | with_reducible (first
       | exact rd_Red_findC _ _
       | exact st_askConstValH _ hinst _
       | exact st_fusedTermH _ _ _)
    | with_reducible (refine st_ite ?_ ?_)
    | with_reducible (refine st_bind ?_ (fun _ => ?_))
    | split)

theorem st_whnfLoopFH {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (depth : Nat) :
    ∀ (n : Nat) (e : H), St depth (whnfLoopFHF2 K fe depth n e)
  | 0, _ => by rw [whnfLoopFHF2.eq_1]; exact st_throw _
  | n + 1, e => by
    rw [whnfLoopFHF2.eq_2]
    refine st_bind (hK.whnfCore false depth e) (fun e1 => ?_)
    refine st_bind (M3c.st_reduceNatH hK fe depth e1) (fun o => ?_)
    split
    · refine st_bind (rd_isLitH _) (fun b => ?_)
      split
      · exact st_pure _
      · exact st_whnfLoopFH hK fe hinst depth n _
    · refine st_bind (st_unfoldFusedH fe hinst e1) (fun o2 => ?_)
      split
      · exact st_whnfLoopFH hK fe hinst depth n _
      · exact st_pure _

theorem st_whnfBodyFH {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (eager : Bool)
    (depth : Nat) (e : H) : St depth (whnfBodyFHF2 fe eager K depth e) := by
  unfold whnfBodyFHF2
  exact st_whnfLoopFH hK fe hinst depth _ e

set_option maxHeartbeats 2000000 in
theorem st_lazyDeltaStepFH {K : KnotH} (hK : StKnot K) (eager : Bool) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v))
    (depth : Nat) (a b : H) : St depth (lazyDeltaStepFHF2 eager K fe depth a b) := by
  unfold lazyDeltaStepFHF2
  refine st_bind (rd_unfoldableHeadH fe a) (fun _ => ?_)
  refine st_bind (rd_unfoldableHeadH fe b) (fun _ => ?_)
  repeat' (first
    | with_reducible (first
        | exact st_pure _
        | exact st_throw _
        | with_reducible refine st_get_bind ?_ (fun _ => ?_)
        | exact fun _ => rfl
        | exact st_mkProjH _ _ _
        | exact st_M3cProjNodesH _ _ _
        | exact rd_viewE _
        | exact rd_viewS _
        | exact rd_levelsH _
        | exact rd_levelsNilQH _
        | exact rd_hasFvarH _
        | exact rd_headViewH _
        | exact rd_liftFueledH _
        | exact rd_headHintH _ _
        | exact rd_unfoldableHeadH _ _
        | exact rd_sameConstHeadsH _ _
        | exact rd_etaCtorShapeH _ _
        | exact rd_etaCtorPartialH _ _
        | exact rd_recEtaPartialH _ _
        | exact rd_ioNeutralH _
        | exact rd_isForallEH _
        | exact rd_isNatZeroH _ _
        | exact rd_headIsProjH _
        | exact rd_binderPairH? _ _ _
        | exact rd_ctorTargetForH _ _ _ _
        | exact rd_ctorHeadAgainstH _ _ _
        | exact rd_isLitH _
        | exact rd_findC _ _
        | exact rd_findTableC _ _
        | exact rd_lsLen _
        | exact rd_Red_appFn _
        | exact rd_Red_appArgs _
        | exact rd_Red_appArgsArr _
        | exact rd_Red_numArgs _
        | exact st_mkFVarH _ _
        | exact st_mkLamH _ _
        | exact M3c.st_mkAppH _ _
        | exact M3c.st_mkNatLitH _
        | exact Knot.st_closeH _ _ _ _
        | exact M3c.st_levelZeroH
        | exact M3c.st_Red_mkE _
        | exact M3c.st_Red_inst1 _ _ _
        | exact M3c.st_Red_instRev _ _ _
        | exact M3a.st_Red_strLitH _
        | exact M3a.st_Red_strLitToCtor _
        | exact st_isEquivLsH _ _
        | exact M3a.st_isEquivLH _ _
        | exact Iota.st_isEquivListLH _ _
        | exact st_natPredH? _ _
        | exact Iota.st_projNodesH _ _ _
        | exact M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)
    | with_reducible (first
       | exact st_unfoldWhnfCH hK _ hinst _ _
       | exact st_tryUnfoldProjAppH hK _ _
       | exact M3a.st_Red_strOfListExpandH _ _ _
       | exact st_deltaQuickH hK _ _ _
       | exact st_defeqSpineH hK _ _ _ _ _)
    | with_reducible (refine st_ite ?_ ?_)
    | with_reducible (refine st_bind ?_ (fun _ => ?_))
    | split)

end ConLecheX86.F2.Prove.F11.Strict.Defeq

namespace ConLecheX86.F2.Prove.F11.Strict.Bodies

variable {dd : Nat}

theorem stBodies_m3BodiesU5 (L : Lim2) (fe : EnvV) : StBodies (m3BodiesU5F2 L fe) where
  whnfCore := fun e _ hK c d i =>
    ConLecheX86.F2.Prove.F11.Strict.WhnfCoreP.st_whnfCoreBodyP hK L fe e c d i
  whnf := fun e _ hK d i => Defeq.st_whnfBodyFH hK fe PropPW.st_instLevelParamsH e d i
  infer := fun e _ hK d i => Infer.st_inferSWB L fe PropPW.st_instLevelParamsH e hK d i
  inferIO := fun e _ hK d i => Infer.st_inferIOB fe PropPW.st_instLevelParamsH e hK d i
  defeq := fun e _ hK d a b => Defeq.st_defeqBodyBG _ _
    (fun _ _ hK' => Defeq.st_propIrrelSH hK' fe)
    (fun eager _ hK' => Defeq.st_lazyDeltaStepFH hK' eager fe PropPW.st_instLevelParamsH)
    hK fe e d a b
  inferW := fun _ _ hK d i P => Infer.st_inferLamWH (st_probeU _ _ _) hK d P i

end ConLecheX86.F2.Prove.F11.Strict.Bodies
