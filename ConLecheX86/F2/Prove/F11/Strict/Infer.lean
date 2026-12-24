import ConLecheX86.M3b.Infer
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.M3c

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F11.Strict.M3c

namespace ConLecheX86.F2.Prove.F11.Strict.Infer

variable {dd : Nat}

theorem st_inst1H (e v : Handle) (d : Nat) : St dd (inst1HF2 e v d) := by
  unfold inst1HF2; exact st_Red_inst1 _ _ _

theorem st_instListRevH (e : Handle) (vs : Array Handle) (d : Nat) :
    St dd (instListRevHF2 e vs d) := by
  unfold instListRevHF2; exact st_Red_instRev _ _ _

theorem st_instListH (e : Handle) (vs : List Handle) (d : Nat) :
    St dd (instListHF2 e vs d) := by
  unfold instListHF2
  refine st_get_bind (fun _ => rfl) (fun _ => ?_)
  split
  · exact st_pure _
  · exact st_runW (fun _ _ _ hg => DeclFlags.ctx (instListW_ext hg))

theorem st_constTyOfH (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (n us : H) :
    St dd (constTyOfHF2 fe n us) := by
  unfold constTyOfHF2
  refine st_bind (rd_findC fe n) (fun o => ?_)
  split
  · exact hinst _ _ _
  · exact st_failE _

theorem st_inferSpineH {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat)
    (as : List H) : ∀ (ty : H) (acc : Array H), St depth (inferSpineHF2 K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineHF2]; exact st_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineHF2]
    refine st_bind (rd_viewE ty) (fun v => ?_)
    split
    · refine st_bind (st_instListRevH _ _ _) (fun dom' => ?_)
      refine st_bind (hK.infer depth a) (fun ta => ?_)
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

theorem st_inferSpineIOH {K : KnotH} (hK : StKnot K) (depth : Nat) :
    ∀ (ty : H) (acc : Array H) (as : List H), St depth (inferSpineIOHF2 K depth ty acc as)
  | _, _, [] => by rw [inferSpineIOHF2]; exact st_instListRevH _ _ _
  | ty, acc, a :: rest => by
    rw [inferSpineIOHF2]
    refine st_bind (rd_viewE ty) (fun v => ?_)
    split
    · exact st_inferSpineIOH hK depth _ _ rest
    · refine st_bind (st_instListRevH _ _ _) (fun ty' => ?_)
      refine st_bind (hK.whnf depth ty') (fun w => ?_)
      refine st_bind (rd_viewE w) (fun v2 => ?_)
      split
      · exact st_inferSpineIOH hK depth _ _ rest
      · exact st_failE _

theorem st_inferLamsOutH (d : Nat) (vs : List H) :
    ∀ (stk : List H) (j : Nat) (cur : H), St dd (inferLamsOutHF2 d vs stk j cur)
  | [], _, _ => by rw [inferLamsOutHF2]; exact st_pure _
  | _ :: rest, j, _ => by
    rw [inferLamsOutHF2]
    refine st_bind (Knot.st_closeH _ _ _ _) (fun tyAbs => ?_)
    refine st_bind (M3c.st_mkE _) (fun node => ?_)
    exact st_inferLamsOutH d vs rest (j - 1) node

theorem st_inferPisOutH :
    ∀ (us : List H) (v : H), St dd (inferPisOutHF2 us v)
  | [], _ => by rw [inferPisOutHF2]; exact st_pure _
  | _ :: rest, _ => by
    rw [inferPisOutHF2]
    refine st_bind (st_mkL _) (fun v' => ?_)
    exact st_inferPisOutH rest v'

theorem st_inferLamsLeafH {K : KnotH} (hK : StKnot K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : St (d + n) (inferLamsLeafHF2 K d t n fvs stk) := by
  unfold inferLamsLeafHF2
  refine st_bind (st_instListRevH _ _ _) (fun ob => ?_)
  refine st_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine st_bind (Knot.st_closeH _ _ _ _) (fun cur => ?_)
  exact st_inferLamsOutH d _ stk (n - 1) cur

theorem st_inferLamsH {K : KnotH} (hK : StKnot K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      St (d + n) (inferLamsHF2 K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    rw [inferLamsHF2]; exact st_inferLamsLeafH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    rw [inferLamsHF2]
    refine st_bind (rd_viewE t) (fun v => ?_)
    split
    · refine st_bind (st_instListRevH _ _ _) (fun tyo => ?_)
      refine st_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine st_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine st_bind (rd_viewE wtty) (fun v2 => ?_)
      split
      · refine Knot.st_withOpen (fun fv => ?_)
        exact st_inferLamsH hK d fuel _ _ _ _
      · exact st_failE _
    · exact st_inferLamsLeafH hK d t n fvs stk

theorem st_inferPisLeafH {K : KnotH} (hK : StKnot K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : St (d + n) (inferPisLeafHF2 K d t n fvs stk) := by
  unfold inferPisLeafHF2
  refine st_bind (st_instListRevH _ _ _) (fun ob => ?_)
  refine st_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine st_bind (hK.whnf (d + n) bt) (fun wbt => ?_)
  refine st_bind (rd_viewE wbt) (fun v => ?_)
  split
  · refine st_bind (st_inferPisOutH stk _) (fun iv => ?_)
    exact st_mkE _
  · exact st_failE _

theorem st_inferPisH {K : KnotH} (hK : StKnot K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      St (d + n) (inferPisHF2 K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    rw [inferPisHF2]; exact st_inferPisLeafH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    rw [inferPisHF2]
    refine st_bind (rd_viewE t) (fun v => ?_)
    split
    · refine st_bind (st_instListRevH _ _ _) (fun tyo => ?_)
      refine st_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine st_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine st_bind (rd_viewE wtty) (fun v2 => ?_)
      split
      · refine Knot.st_withOpen (fun fv => ?_)
        exact st_inferPisH hK d fuel _ _ _ _
      · exact st_failE _
    · exact st_inferPisLeafH hK d t n fvs stk

theorem st_openPisH {cont : List H → H → RM Unit} : ∀ (acc : List H) (n : Nat) (e : H) (i : Nat), (∀ acc r, St (i + n) (cont acc r)) → St i (openPisHF2 cont acc n e i)
  | _, 0, _, _, hc => by rw [openPisHF2]; exact hc _ _
  | acc, n + 1, e, i, hc => by
    rw [openPisHF2]
    refine st_bind (rd_viewE e) (fun v => ?_)
    split
    · refine st_bind (st_instListH _ _ _) (fun t => ?_)
      exact Knot.st_withOpen (fun fv => st_openPisH (fv :: acc) n _ (i + 1) (fun a r => (hc a r).mono (by omega)))
    · exact st_guardFewH

theorem st_guardRowsH {cont : List H → RM Unit} : ∀ (rows : List H) (k d : Nat) (e : H), (∀ rows, St (d + k) (cont rows)) → St d (guardRowsHF2 cont rows k d e)
  | _, 0, _, e, hc => by
    rw [guardRowsHF2]
    refine st_bind (rd_viewE e) (fun v => ?_)
    split
    · exact hc _
    · exact st_guardFewH
  | rows, k + 1, d, e, hc => by
    have hc' : ∀ rows, St (d + 1 + k) (cont rows) := fun r => (hc r).mono (by omega)
    rw [guardRowsHF2]
    refine st_bind (rd_viewE e) (fun v => ?_)
    split
    · refine st_bind (rd_hasLooseBVarBH 0 _) (fun b => ?_)
      split
      · refine Knot.st_withOpen (fun fv => ?_)
        exact st_bind (st_inst1H _ _ _) (fun b' => st_guardRowsH _ k (d + 1) b' hc')
      · exact (st_guardRowsH rows k (d + 1) _ hc').mono (Nat.le_succ d)
    · exact st_guardFewH

theorem st_projGuardH {K : KnotH} (hK : StKnot K) (guardSort : ConLeche.Level) (D nP idx : Nat) (cty : H) :
    St D (projGuardHF2 K guardSort D nP idx cty) := by
  unfold projGuardHF2
  refine st_openPisH _ _ _ _ (fun acc r => ?_)
  refine st_bind (st_projGuardFastH idx 0 r) (fun o => ?_)
  split
  · exact st_bind (st_instListH _ _ _) (fun _ => (st_checkGuardRowsH hK guardSort _ _).mono (Nat.le_add_right _ _))
  · exact st_bind (st_instListH _ _ _) (fun _ => st_guardRowsH _ _ _ _ (fun rows => st_checkGuardRowsH hK guardSort _ rows))

theorem st_formerSortLoopH {K : KnotH} (hK : StKnot K) :
    ∀ (d n : Nat) (e : Handle), St d (formerSortLoopHF2 K d n e)
  | d, 0, e => by
    rw [formerSortLoopHF2]
    refine st_bind (hK.whnf d e) (fun w => ?_)
    refine st_bind (rd_Red_view w) (fun v => ?_)
    split
    · exact st_pure _
    · exact st_pure _
  | d, n + 1, e => by
    rw [formerSortLoopHF2]
    refine st_bind (hK.whnf d e) (fun w => ?_)
    refine st_bind (rd_Red_view w) (fun v => ?_)
    split
    · refine Knot.st_withOpen (fun fv => ?_)
      refine st_bind (st_Red_inst1 _ _ _) (fun b' => ?_)
      exact st_formerSortLoopH hK (d + 1) n b'
    · exact st_pure _

theorem st_projGuardSortH {K : KnotH} (hK : StKnot K)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (D : Nat) (cvT : CValH) (caps : IndCapsH)
    (us : H) : St D (projGuardSortHF2 K D cvT caps us) := by
  unfold projGuardSortHF2
  refine st_bind (rd_formerResSortH _) (fun o => ?_)
  split
  · exact st_bind (rd_levelOf _) (fun _ => st_pure _)
  · refine st_bind (hinst _ _ _) (fun ty => ?_)
    refine st_bind (st_formerSortLoopH hK D _ ty) (fun o2 => ?_)
    split
    · exact st_bind (rd_levelOf _)
        (fun _ => st_pure _)
    · exact st_failE _

theorem st_checkProjRowsH {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (D : Nat) (entry : ProjEntryH) (us : H)
    (guardSort : ConLeche.Level) : St D (checkProjRowsHF2 K fe D entry us guardSort) := by
  unfold checkProjRowsHF2
  refine st_bind (rd_findC fe entry.ctor) (fun o => ?_)
  split
  · refine st_bind (st_constTyOfH fe hinst _ _) (fun cty => ?_)
    exact st_projGuardH hK guardSort D _ _ cty
  · exact st_failE _

theorem st_checkProjGuardH {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (D : Nat) (entry : ProjEntryH) (us : H) :
    St D (checkProjGuardHF2 K fe D entry us) := by
  unfold checkProjGuardHF2
  refine st_bind (rd_findC fe entry.structName) (fun o => ?_)
  split
  · refine st_bind (st_projGuardSortH hK hinst D _ _ us) (fun b => ?_)
    split
    · exact st_pure _
    · exact st_checkProjRowsH hK fe hinst D entry us _
  · exact st_failE _

theorem st_projTypeAtH (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v))
    (entry : ProjEntryH) (us : H) (targs : List H) (pe : H) :
    St dd (projTypeAtHF2 entry us targs pe) := by
  unfold projTypeAtHF2
  exact st_bind (hinst _ _ _) (fun _ => st_instListRevH _ _ _)

theorem st_inferProjH {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (depth : Nat) (sn : H) (i : Nat)
    (pe : H) : St depth (inferProjHF2 K fe depth sn i pe) := by
  unfold inferProjHF2
  refine st_bind (hK.infer depth pe) (fun tpe => ?_)
  refine st_bind (hK.whnf depth tpe) (fun te => ?_)
  refine st_bind (rd_getAppFnH te) (fun hh => ?_)
  refine st_bind (rd_viewE hh) (fun v => ?_)
  split
  · refine st_bind (rd_findProjC fe _ i) (fun o => ?_)
    split
    · refine st_bind (rd_getAppArgsH te) (fun targs => ?_)
      refine st_guard (fun _ => ?_)
      refine st_guard (fun _ => ?_)
      refine st_bind (rd_lsLen _) (fun usl => ?_)
      split
      · refine st_bind (st_checkProjGuardH hK fe hinst _ _ _) (fun _ => ?_)
        exact st_projTypeAtH hinst _ _ _ _
      · exact st_failE _
    · refine st_bind (rd_getAppArgsH te) (fun targs => ?_)
      refine st_bind (rd_findTableC fe _) (fun tb => ?_)
      refine st_bind (rd_projMissErrorH fe _ _ sn i _)
        (fun err => ?_)
      exact st_failE _
  · exact st_failE _

theorem st_litTypeH (fe : EnvV) (w : Nat) : St dd (litTypeHF2 fe w) := by
  unfold litTypeHF2
  split
  · refine st_bind (rd_strLitH fe) (fun _ => ?_)
    split
    · refine st_bind (rd_strTableH fe) (fun _ => ?_)
      split
      · refine st_bind (rd_nameString fe) (fun _ => ?_)
        exact st_bind st_lsNil (fun _ => st_mkE _)
      · exact st_failE _
    · exact st_failE _
  · refine st_bind (rd_byteLitH fe) (fun _ => ?_)
    split
    · refine st_bind (rd_byteTableH fe) (fun _ => ?_)
      split
      · refine st_bind (rd_nameByteArray fe) (fun _ => ?_)
        exact st_bind st_lsNil (fun _ => st_mkE _)
      · exact st_failE _
    · exact st_failE _

theorem st_inferBodyH {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (depth : Nat) (e : H) :
    St depth (inferBodyHF2 K fe depth e) := by
  unfold inferBodyHF2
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
      exact st_inferPisH hK depth _ _ _ _ _
    · exact st_failE _
  · refine st_bind (hK.infer depth _) (fun tty => ?_)
    refine st_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine st_bind (rd_viewE wtty) (fun v2 => ?_)
    split
    · refine Knot.st_withOpen (fun fv => ?_)
      exact st_inferLamsH hK depth _ _ _ _ _
    · exact st_failE _
  · refine st_bind (rd_getAppFnH e) (fun hd => ?_)
    refine st_bind (rd_getAppArgsH e) (fun args => ?_)
    refine st_bind (hK.infer depth hd) (fun tf => ?_)
    exact st_inferSpineH hK fe depth _ _ _
  · exact st_inferProjH hK fe hinst depth _ _ _
  · refine st_bind (hK.infer depth _) (fun tty => ?_)
    refine st_bind (st_ensureSortH hK depth tty) (fun _ => ?_)
    refine st_bind (hK.infer depth _) (fun tv => ?_)
    refine st_bind (hK.defeq depth tv _) (fun b => ?_)
    refine st_guard (fun _ => ?_)
    refine st_bind (st_inst1H _ _ _) (fun ob => ?_)
    exact hK.infer depth ob
  · exact st_failE _

theorem st_inferBodyIOH {K : KnotH} (hK : StKnot K) (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (depth : Nat) (e : H) :
    St depth (inferBodyIOHF2 K fe depth e) := by
  unfold inferBodyIOHF2
  refine st_bind (rd_viewE e) (fun v => ?_)
  split
  · refine st_bind (rd_getAppFnH e) (fun hd => ?_)
    refine st_bind (rd_getAppArgsH e) (fun args => ?_)
    refine st_bind (hK.inferIO depth hd) (fun tf => ?_)
    exact st_inferSpineIOH hK depth _ _ _
  · refine st_bind (hK.inferIO depth _) (fun tty => ?_)
    refine st_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine st_bind (rd_viewE wtty) (fun v2 => ?_)
    split
    · refine st_bind (Knot.st_withOpen (fun fv => ?_)) (fun v3 => st_bind (st_mkL _) (fun _ => st_mkE _))
      refine st_bind (st_inst1H _ _ _) (fun ob => ?_)
      exact st_bind (hK.inferIO (depth + 1) ob) (fun bt => st_ensureSortH hK (depth + 1) bt)
    · exact st_failE _
  · refine st_bind (Knot.st_withOpen (fun fv => ?_)) (fun bAbs => M3c.st_mkE _)
    refine st_bind (st_inst1H _ _ _) (fun ob => ?_)
    exact st_bind (hK.inferIO (depth + 1) ob) (fun bt => Knot.st_closeH _ _ _ _)
  · refine st_bind (st_inst1H _ _ _) (fun ob => ?_)
    exact hK.inferIO depth ob
  · exact st_inferBodyH (stKnot_ioView hK) fe hinst depth e

theorem st_inferIOB (fe : EnvV)
    (hinst : ∀ {dp : Nat} ks us v, St dp (instLevelParamsHF2 ks us v)) (eager : Bool) {K : KnotH}
    (hK : StKnot K) (d : Nat) (e : H) : St d (inferIOBF2 fe eager K d e) := by
  unfold inferIOBF2; exact st_inferBodyIOH hK fe hinst d e

end ConLecheX86.F2.Prove.F11.Strict.Infer
