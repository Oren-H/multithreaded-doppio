import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.Kept.PutWhnf
import ConLecheX86.F2.Prove.F11.Strict.PropPW

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.F2.Prove.F11.Strict.M3c
open ConLecheX86.F2.Prove.F11.Strict.Infer
open ConLecheX86.F2.Prove.F11.Strict.M3a
open ConLecheX86.F2.Prove.F11.Strict.M3aShared
open ConLecheX86.F2.Prove.F11.Strict.PropPW

namespace ConLecheX86.F2.Prove.F11.Strict.Iota

variable {dd : Nat}

theorem st_isNatSuccAppH (e : Handle) : St dd (isNatSuccAppHF2 e) := by
  unfold isNatSuccAppHF2
  refine st_bind (rd_Red_view e) (fun v => ?_)
  split
  · refine st_bind (rd_Red_view _) (fun fv => ?_)
    split
    · refine st_bind (rd_Red_lsLen _) (fun n => ?_)
      refine st_ite ?_ (st_pure _)
      exact st_bind (M3a.st_Red_nameH _) (fun _ => st_pure _)
    · exact st_pure _
  · exact st_pure _

theorem st_spineArgH (args : Array Handle) (i : Nat) : St dd (spineArgHF2 args i) := by
  unfold spineArgHF2
  split
  · exact st_pure _
  · exact M3c.st_Red_mkE _

theorem st_projNodesH (T b : Handle) :
    ∀ (is : List Nat), St dd (ConLecheX86.Model.projNodesHF2 T b is) := by
  intro is
  induction is with
  | nil => rw [ConLecheX86.Model.projNodesHF2]; exact st_pure _
  | cons i rest ih =>
    rw [ConLecheX86.Model.projNodesHF2]
    refine st_bind (M3c.st_Red_mkE _) (fun _ => ?_)
    exact st_bind ih (fun _ => st_pure _)

theorem st_paramLs : ∀ (ps : List Handle), St dd (paramLsF2 ps) := by
  intro ps
  induction ps with
  | nil => rw [paramLsF2]; exact st_pure _
  | cons p rest ih =>
    rw [paramLsF2]
    refine st_bind (st_runW (fun _ _ _ hr => DeclFlags.ctx (intern_flags2 hr))) (fun _ => ?_)
    exact st_bind ih (fun _ => st_pure _)

theorem st_constTyCompute (fe : EnvV) (kh : Handle) :
    St dd (constTyComputeF2 fe kh) := by
  unfold constTyComputeF2
  refine st_bind (rd_Red_view kh) (fun v => ?_)
  split
  · refine st_bind (rd_Red_findC fe _) (fun ciF2 => ?_)
    split
    · refine st_bind (rd_Red_lsView _) (fun _ => ?_)
      exact M3aShared.st_Red_instLPH _ _ _
    · exact st_throw _
  · exact st_throw _

theorem st_ruleBodyCompute (fe : EnvV) (key : Handle × Handle × Handle) :
    St dd (ruleBodyComputeF2 fe key) := by
  unfold ruleBodyComputeF2
  refine st_bind (rd_Red_findC fe _) (fun ciF2 => ?_)
  split
  · split
    · refine st_bind (st_readS _) (fun _ => ?_)
      refine st_bind (rd_Red_lsView _) (fun _ => ?_)
      exact M3aShared.st_Red_instLPH _ _ _
    · exact st_throw _
  · exact st_throw _

theorem st_putWhnfM (fe : EnvV) (eager : Bool) (k v : Handle) : St dd (putWhnfM fe eager k v) := by
  rw [ConLecheX86.F2.Prove.Kept.putWhnfM_eq ⟨0, 0⟩]
  exact st_putUM _ _ _ _ _ _

theorem st_keepLongH (fe : EnvV) (eager : Bool) (n : Nat) (c e : Handle) : St dd (keepLongH fe eager n c e) := by
  unfold keepLongH
  exact st_get_bind (fun _ => rfl) (fun _ => st_ite (st_putWhnfM _ _ _ _) (st_pure _))

theorem st_litToCtorIfNatH (fe : EnvV) (eager : Bool) (e : Handle) :
    St dd (litToCtorIfNatHF2 fe eager e) := by
  unfold litToCtorIfNatHF2
  refine st_bind (rd_Red_view e) (fun v => ?_)
  split
  · refine st_bind (M3a.st_Red_natLitH fe) (fun b => ?_)
    exact st_ite (st_bind (M3a.st_Red_natLitToCtor _) (fun _ => st_bind (st_keepLongH _ _ _ _ _) (fun _ => st_pure _))) (st_pure _)
  · exact st_pure _

theorem st_iotaCertsFullHAux {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool)
    (d : Nat) : ∀ (args acc : List Handle) (ty : Handle),
    St d (iotaCertsFullHAuxF2 fe eager K d ty acc args) := by
  intro args
  induction args with
  | nil => intro acc ty; unfold iotaCertsFullHAuxF2; exact st_pure _
  | cons arg rest ih =>
    have base : ∀ ty : Handle, St d (iotaCertsFullHAuxF2 fe eager K d ty [] (arg :: rest)) := by
      intro ty
      unfold iotaCertsFullHAuxF2
      refine st_bind (rd_Red_view ty) (fun v => ?_)
      split
      · refine st_bind (Infer.st_instListH _ _ _) (fun dom' => ?_)
        refine st_bind (hK.infer d arg) (fun ta => ?_)
        refine st_bind (hK.defeq d ta dom') (fun ok => ?_)
        split
        · exact ih _ _
        · exact st_pure _
      · exact st_pure _
      · exact st_pure _
    intro acc
    induction acc with
    | nil => exact base
    | cons hd tl _ =>
      intro ty
      unfold iotaCertsFullHAuxF2
      refine st_bind (rd_Red_view ty) (fun v => ?_)
      split
      · refine st_bind (Infer.st_instListH _ _ _) (fun dom' => ?_)
        refine st_bind (hK.infer d arg) (fun ta => ?_)
        refine st_bind (hK.defeq d ta dom') (fun ok => ?_)
        split
        · exact ih _ _
        · exact st_pure _
      · exact st_bind (Infer.st_instListH _ _ _) (fun ty' => base ty')
      · exact st_pure _

theorem st_iotaCertsFullH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool)
    (d : Nat) (ty : Handle) (args : List Handle) :
    St d (iotaCertsFullHF2 fe eager K d ty args) := by
  unfold iotaCertsFullHF2
  exact st_iotaCertsFullHAux hK fe eager d args [] ty

theorem st_iotaIndexOkH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (mI rP cnP : Nat) (tyCtor : Handle) (margs idx : List Handle) :
    St d (iotaIndexOkHF2 fe eager K d mI rP cnP tyCtor margs idx) := by
  unfold iotaIndexOkHF2
  refine st_ite (st_pure _) ?_
  refine st_bind (M3aShared.st_Red_piResidualH _ _) (fun o => ?_)
  split
  · refine st_bind (rd_Red_appArgs _) (fun _ => ?_)
    exact st_defEqListH hK fe eager d _ _
  · exact st_pure _

theorem st_majorIsProofH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (rules : List RecRuleH) (m : Handle) :
    St d (majorIsProofHF2 fe eager K d rules m) := by
  unfold majorIsProofHF2
  refine st_bind (rd_rulesNeverZeroH fe rules) (fun b => ?_)
  split
  · exact st_pure _
  · refine st_bind (PropPW.st_proofPWLH fe m) (fun pw => ?_)
    refine st_ite (st_pure _) ?_
    refine st_ite (st_pure _) ?_
    exact st_bind (st_asks (hK.inferIO d m)) (fun t => M3aShared.st_isPropTypeH hK fe eager d t)

theorem st_formerNeverZeroH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool)
    (d : Nat) (cvT : CValH) (caps : IndCapsH) (us : List Handle) :
    St d (formerNeverZeroHF2 fe eager K d cvT caps us) := by
  unfold formerNeverZeroHF2
  refine st_bind (rd_formerResSortH _) (fun o => ?_)
  split
  · refine st_bind (M3aShared.st_Red_substLH _ _ _) (fun s' => ?_)
    exact rd_Red_zeronessNeverD s'
  · refine st_bind (M3aShared.st_Red_instLPH _ _ _) (fun ty => ?_)
    refine st_bind (Infer.st_formerSortLoopH hK _ _ _) (fun o2 => ?_)
    split
    · exact rd_Red_zeronessNeverD _
    · exact st_pure _

theorem st_iotaCase3H {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat) (isK : Bool)
    (induct : Handle) (us : List Handle) :
    St d (iotaCase3HF2 fe eager K d isK induct us) := by
  unfold iotaCase3HF2
  refine st_ite (st_pure _) ?_
  refine st_bind (rd_ctorFamilyH fe induct) (fun cf => ?_)
  split
  · refine st_ite ?_ (st_pure _)
    exact st_bind (st_formerNeverZeroH hK fe eager _ _ _ us) (fun _ =>
      st_pure _)
  · exact st_pure _

theorem st_pinArgsH (lps us args : List Handle) (t : Nat) :
    ∀ (pins : List Handle), St dd (pinArgsHF2 lps us args t pins) := by
  intro pins
  induction pins with
  | nil => rw [pinArgsHF2]; exact st_pure _
  | cons p ps ih =>
    rw [pinArgsHF2]
    refine st_bind (M3aShared.st_Red_instLPH _ _ _) (fun _ => ?_)
    refine st_bind (M3aShared.st_Red_instSpineH _ _ _) (fun _ => ?_)
    exact st_bind ih (fun _ => st_pure _)

theorem st_isEquivListLH : ∀ (us vs : List Handle), St dd (isEquivListLHF2 us vs) := by
  intro us
  induction us with
  | nil =>
    intro vs
    cases vs with
    | nil => unfold isEquivListLHF2; exact st_pure _
    | cons v vs => unfold isEquivListLHF2; exact st_pure _
  | cons u us ih =>
    intro vs
    cases vs with
    | nil => unfold isEquivListLHF2; exact st_pure _
    | cons v vs =>
      unfold isEquivListLHF2
      refine st_bind (M3a.st_isEquivLH u v) (fun o => ?_)
      split
      · exact st_pure _
      · exact st_pure _
      · exact ih vs

theorem st_majorToCtorH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (recName : Handle) (isK : Bool) (rules : List RecRuleH) (major : Handle) :
    St d (majorToCtorHF2 fe eager K d recName isK rules major) := by
  unfold majorToCtorHF2
  refine st_bind (rd_ctorViewH fe major) (fun v => ?_)
  refine st_ite (st_pure _) ?_
  split
  · refine st_bind (rd_Red_findC fe _) (fun ciF2 => ?_)
    split
    · refine st_bind (rd_Red_findC fe _) (fun ci2 => ?_)
      split
      · refine st_ite ?_ ?_
        · refine st_bind (st_asks (hK.inferIO d major)) (fun t0 => ?_)
          refine st_bind (hK.whnf d t0) (fun tmaj => ?_)
          refine st_bind (rd_Red_appFn tmaj) (fun hd => ?_)
          refine st_bind (rd_Red_view hd) (fun hv => ?_)
          split
          · refine st_bind (rd_Red_lsLen _) (fun _ => ?_)
            refine st_ite ?_ (st_pure _)
            refine st_bind (rd_Red_appArgs tmaj)
              (fun margs => ?_)
            refine st_ite ?_ (st_pure _)
            refine st_bind (M3c.st_Red_mkE _) (fun h => ?_)
            refine st_bind (M3c.st_Red_mkAppN _ _) (fun fab => ?_)
            refine st_bind (st_fabGuardD d fab major)
              (fun g => ?_)
            split
            · refine st_bind (hK.inferIO d fab) (fun tfab => ?_)
              refine st_bind (hK.defeq d tmaj tfab) (fun eq => ?_)
              split
              · refine st_bind (M3aShared.st_proofIrrelH hK fe eager d fab major) (fun pi => ?_)
                split
                · exact rd_ctorViewH fe fab
                · exact st_pure _
              · exact st_pure _
            · exact st_pure _
          · exact st_pure _
        · refine st_bind (rd_Red_findTable fe _)
            (fun tbl => ?_)
          split
          · refine st_bind (st_asks (hK.inferIO d major)) (fun t0 => ?_)
            refine st_bind (hK.whnf d t0) (fun tmaj => ?_)
            refine st_bind (rd_Red_appFn tmaj)
              (fun hd => ?_)
            refine st_bind (rd_Red_view hd) (fun hv => ?_)
            split
            · refine st_bind (rd_Red_appArgs tmaj)
                (fun margs => ?_)
              refine st_bind (rd_Red_lsView _)
                (fun ustL => ?_)
              refine st_ite ?_ (st_pure _)
              refine st_bind (st_projNodesH _ _ _) (fun projs => ?_)
              refine st_bind (M3c.st_Red_mkE _) (fun h => ?_)
              refine st_bind (M3c.st_Red_mkAppN _ _) (fun fab => ?_)
              refine st_bind
                (st_fabGuardD d fab major) (fun g => ?_)
              split
              · exact rd_ctorViewH fe fab
              · exact st_pure _
            · exact st_pure _
          · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_prepareMajorH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (recName : Handle) (isK : Bool) (rules : List RecRuleH) (major : Handle) :
    St d (prepareMajorHF2 fe eager K d recName isK rules major) := by
  have post : ∀ (vE : MajorViewH) (succ : Bool), St d
      (if (vE.isCtor && !succ) = true then pure vE
       else do
         let p ← majorIsProofHF2 fe eager K d rules vE.expr
         if p = true then pure vE
         else do
           let m0 ← K.whnf d vE.expr
           let m1 ← litToCtorIfNatHF2 fe eager m0
           majorToCtorHF2 fe eager K d recName isK rules m1) := by
    intro vE succ
    refine st_ite (st_pure _) ?_
    refine st_bind (st_majorIsProofH hK fe eager d rules _) (fun p => ?_)
    refine st_ite (st_pure _) ?_
    refine st_bind (hK.whnf d _) (fun m0 => ?_)
    refine st_bind (st_litToCtorIfNatH fe eager m0) (fun m1 => ?_)
    exact st_majorToCtorH hK fe eager d recName isK rules m1
  have mid : ∀ vE : MajorViewH, St d
      (if vE.isCtor = true then isNatSuccAppHF2 vE.expr >>= fun succ =>
         (if (vE.isCtor && !succ) = true then pure vE
          else do
            let p ← majorIsProofHF2 fe eager K d rules vE.expr
            if p = true then pure vE
            else do
              let m0 ← K.whnf d vE.expr
              let m1 ← litToCtorIfNatHF2 fe eager m0
              majorToCtorHF2 fe eager K d recName isK rules m1)
       else (pure false : RM Bool) >>= fun succ =>
         (if (vE.isCtor && !succ) = true then pure vE
          else do
            let p ← majorIsProofHF2 fe eager K d rules vE.expr
            if p = true then pure vE
            else do
              let m0 ← K.whnf d vE.expr
              let m1 ← litToCtorIfNatHF2 fe eager m0
              majorToCtorHF2 fe eager K d recName isK rules m1)) :=
    fun vE => st_ite_bind (st_isNatSuccAppH _) (st_pure _) (post vE)
  unfold prepareMajorHF2
  refine st_ite (st_majorToCtorH hK fe eager d recName isK rules major) ?_
  exact st_bind (st_majorToCtorH hK fe eager d recName isK rules major) mid

set_option maxHeartbeats 1000000 in
theorem st_iotaRecH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH)
    (args : Array Handle) : St d (iotaRecHF2 fe eager K d c us cv mI rP isK rules args) := by
  unfold iotaRecHF2
  refine st_get_bind (fun _ => rfl) (fun _ => ?_)
  refine st_ite ?_ (st_pure _)
  refine st_bind (st_spineArgH _ _) (fun _ => ?_)
  refine st_bind (st_prepareMajorH hK _ _ _ _ _ _ _) (fun _ => ?_)
  split
  ·
    split
    ·
      rename_i rl _
      refine st_bind (rd_Red_appArgsArr _) (fun _ => ?_)
      refine st_ite ?_ (st_pure _)
      refine st_bind ?_ (fun _ => ?_)
      ·
        refine st_bind (rd_iotaNoCertH _ _ _ _) (fun _ => ?_)
        refine st_ite (st_pure _) ?_
        refine st_bind (rd_Red_lsView _) (fun _ => ?_)
        cases hfire : rl.fire with
        | nested lvls pins =>
          refine st_bind (M3aShared.st_Red_substLsH _ _ _) (fun _ => ?_)
          refine st_bind (st_asks (st_iotaCase3H hK _ _ _ _ _ _)) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          refine st_bind (rd_Red_lsView _) (fun _ => ?_)
          refine st_bind (st_isEquivListLH _ _) (fun _ => ?_)
          refine st_bind (st_Red_fueled _) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          refine st_bind (st_pinArgsH _ _ _ _ _) (fun _ => ?_)
          refine st_bind (st_defEqListH hK _ _ _ _ _) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          refine st_bind (M3c.st_Red_mkE _) (fun _ => ?_)
          refine st_bind (st_constTyAtFH _ (st_constTyCompute _) _)
            (fun _ => ?_)
          refine st_bind (st_iotaCertsFullH hK _ _ _ _ _) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          exact st_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
        | plain =>
          refine st_bind (st_paramLs _) (fun _ => ?_)
          refine st_bind (M3aShared.st_Red_substLsH _ _ _) (fun _ => ?_)
          refine st_bind (st_asks (st_iotaCase3H hK _ _ _ _ _ _)) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          refine st_bind (rd_Red_lsView _) (fun _ => ?_)
          refine st_bind (st_isEquivListLH _ _) (fun _ => ?_)
          refine st_bind (st_Red_fueled _) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          refine st_bind (st_pure _) (fun _ => ?_)
          refine st_bind (st_defEqListH hK _ _ _ _ _) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          refine st_bind (M3c.st_Red_mkE _) (fun _ => ?_)
          refine st_bind (st_constTyAtFH _ (st_constTyCompute _) _)
            (fun _ => ?_)
          refine st_bind (st_iotaCertsFullH hK _ _ _ _ _) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          exact st_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
        | levels lvls =>
          refine st_bind (M3aShared.st_Red_substLsH _ _ _) (fun _ => ?_)
          refine st_bind (st_asks (st_iotaCase3H hK _ _ _ _ _ _)) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          refine st_bind (rd_Red_lsView _) (fun _ => ?_)
          refine st_bind (st_isEquivListLH _ _) (fun _ => ?_)
          refine st_bind (st_Red_fueled _) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          refine st_bind (st_pure _) (fun _ => ?_)
          refine st_bind (st_defEqListH hK _ _ _ _ _) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          refine st_bind (M3c.st_Red_mkE _) (fun _ => ?_)
          refine st_bind (st_constTyAtFH _ (st_constTyCompute _) _)
            (fun _ => ?_)
          refine st_bind (st_iotaCertsFullH hK _ _ _ _ _) (fun _ => ?_)
          refine st_ite ?_ (st_pure _)
          exact st_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
      ·
        refine st_ite ?_ (st_pure _)
        refine st_bind (st_ruleBodyAtH _ (st_ruleBodyCompute _) _)
          (fun _ => ?_)
        exact st_bind (M3c.st_Red_instRev _ _ _) (fun _ => st_pure _)
    · exact st_pure _
  · exact st_pure _

theorem st_iotaRecAtH {K : KnotH} (hK : StKnot K) (fe : EnvV) (eager : Bool) (d : Nat)
    (e : Handle) : St d (iotaRecAtHF2 fe eager K d e) := by
  unfold iotaRecAtHF2
  refine st_bind (rd_Red_appFn e) (fun hd => ?_)
  refine st_bind (rd_Red_view hd) (fun hv => ?_)
  split
  · refine st_bind (rd_Red_findC fe _) (fun ciF2 => ?_)
    split
    · refine st_bind (rd_Red_numArgs e) (fun na => ?_)
      refine st_bind (rd_Red_lsLen _) (fun nus => ?_)
      refine st_ite ?_ (st_pure _)
      refine st_bind (rd_Red_appArgsArr e) (fun as => ?_)
      exact st_iotaRecH hK fe eager d _ _ _ _ _ _ _ as
    · exact st_pure _
  · exact st_pure _

end ConLecheX86.F2.Prove.F11.Strict.Iota
