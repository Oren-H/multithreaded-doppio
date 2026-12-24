import ConLecheX86.Prove.F11.ExtKeep.Iota
import ConLecheX86.Prove.F11.ExtKeep.PropPW
import ConLecheX86.F2.Prove.F11.ExtKeep.PropPW
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.M3c
open ConLecheX86.Prove.F11.ExtKeep.Infer
open ConLecheX86.Prove.F11.ExtKeep.M3a
open ConLecheX86.Prove.F11.ExtKeep.M3aShared
open ConLecheX86.Prove.F11.ExtKeep.PropPW

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Iota
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Iota
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## The major as the ι step reads it, and the small readers -/

/-- `isNatSuccAppH`: interns `Nat.succ`'s name, so it is `KExtKeep` and not more. -/
theorem kExtKeep_isNatSuccAppH (e : Handle) : KExtKeep (isNatSuccAppHF2 e) := by
  unfold isNatSuccAppHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view e)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view _)) (fun fv => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsLen _)) (fun n => ?_)
      refine kExtKeep_ite ?_ (kExtKeep_pure _)
      exact kExtKeep_bind (M3a.kExtKeep_Red_nameH _) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-! ## Spines, ranges and the small builders -/

theorem kExtKeep_spineArgH (args : Array Handle) (i : Nat) : KExtKeep (spineArgHF2 args i) := by
  unfold spineArgHF2
  split
  · exact kExtKeep_pure _
  · exact M3c.kExtKeep_Red_mkE _

theorem kExtKeep_projNodesH (T b : Handle) :
    ∀ (is : List Nat), KExtKeep (ConLecheX86.Model.projNodesHF2 T b is) := by
  intro is
  induction is with
  | nil => rw [ConLecheX86.Model.projNodesHF2]; exact kExtKeep_pure _
  | cons i rest ih =>
    rw [ConLecheX86.Model.projNodesHF2]
    refine kExtKeep_bind (M3c.kExtKeep_Red_mkE _) (fun _ => ?_)
    exact kExtKeep_bind ih (fun _ => kExtKeep_pure _)

theorem kExtKeep_paramLs : ∀ (ps : List Handle), KExtKeep (paramLsF2 ps) := by
  intro ps
  induction ps with
  | nil => rw [paramLsF2]; exact kExtKeep_pure _
  | cons p rest ih =>
    rw [paramLsF2]
    refine kExtKeep_bind (kExtKeep_runW (fun _ _ _ hr => intern_extTop hr)) (fun _ => ?_)
    exact kExtKeep_bind ih (fun _ => kExtKeep_pure _)

/-! ## The miss paths of M3k's two caches -/

theorem kExtKeep_constTyCompute (fe : EnvV) (kh : Handle) :
    KExtKeep (constTyComputeF2 fe kh) := by
  unfold constTyComputeF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view kh)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ciF2 => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
      exact M3aShared.kExtKeep_Red_instLPH _ _ _
    · exact kExtKeep_throw _
  · exact kExtKeep_throw _

theorem kExtKeep_ruleBodyCompute (fe : EnvV) (key : Handle × Handle × Handle) :
    KExtKeep (ruleBodyComputeF2 fe key) := by
  unfold ruleBodyComputeF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ciF2 => ?_)
  split
  · split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_readS _)) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
      exact M3aShared.kExtKeep_Red_instLPH _ _ _
    · exact kExtKeep_throw _
  · exact kExtKeep_throw _

/-! ## Literals to constructors -/

theorem kExtKeep_litToCtorIfNatH (fe : EnvV) (eager : Bool) (e : Handle) :
    KExtKeep (litToCtorIfNatHF2 fe eager e) := by
  unfold litToCtorIfNatHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view e)) (fun v => ?_)
  split
  · refine kExtKeep_bind (M3a.kExtKeep_Red_natLitH fe) (fun b => ?_)
    exact kExtKeep_ite (kExtKeep_bind (M3a.kExtKeep_Red_natLitToCtor _) (fun _ => kExtKeep_bind (ConLecheX86.Prove.F11.ExtKeep.Iota.kExtKeep_keepLongH _ _ _ _ _) (fun _ => kExtKeep_pure _)))
      (kExtKeep_pure _)
  · exact kExtKeep_pure _

/-! ## The certificate block -/

/-- `iotaCertsFullHAux`: each argument inferred and compared with its binder's domain. The raw-`bvar`
arm empties the accumulator and re-enters at the same argument list, so the empty accumulator is proved
first. -/
theorem kExtKeep_iotaCertsFullHAux {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    (d : Nat) : ∀ (args acc : List Handle) (ty : Handle),
    KExtKeep (iotaCertsFullHAuxF2 fe eager K d ty acc args) := by
  intro args
  induction args with
  | nil => intro acc ty; unfold iotaCertsFullHAuxF2; exact kExtKeep_pure _
  | cons arg rest ih =>
    have base : ∀ ty : Handle, KExtKeep (iotaCertsFullHAuxF2 fe eager K d ty [] (arg :: rest)) := by
      intro ty
      unfold iotaCertsFullHAuxF2
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view ty)) (fun v => ?_)
      split
      · refine kExtKeep_bind (Infer.kExtKeep_instListH _ _ _) (fun dom' => ?_)
        refine kExtKeep_bind (hK.infer d arg) (fun ta => ?_)
        refine kExtKeep_bind (hK.defeq d ta dom') (fun ok => ?_)
        split
        · exact ih _ _
        · exact kExtKeep_pure _
      · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    intro acc
    induction acc with
    | nil => exact base
    | cons hd tl _ =>
      intro ty
      unfold iotaCertsFullHAuxF2
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view ty)) (fun v => ?_)
      split
      · refine kExtKeep_bind (Infer.kExtKeep_instListH _ _ _) (fun dom' => ?_)
        refine kExtKeep_bind (hK.infer d arg) (fun ta => ?_)
        refine kExtKeep_bind (hK.defeq d ta dom') (fun ok => ?_)
        split
        · exact ih _ _
        · exact kExtKeep_pure _
      · exact kExtKeep_bind (Infer.kExtKeep_instListH _ _ _) (fun ty' => base ty')
      · exact kExtKeep_pure _

theorem kExtKeep_iotaCertsFullH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    (d : Nat) (ty : Handle) (args : List Handle) :
    KExtKeep (iotaCertsFullHF2 fe eager K d ty args) := by
  unfold iotaCertsFullHF2
  exact kExtKeep_iotaCertsFullHAux hK fe eager d args [] ty

theorem kExtKeep_iotaIndexOkH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (mI rP cnP : Nat) (tyCtor : Handle) (margs idx : List Handle) :
    KExtKeep (iotaIndexOkHF2 fe eager K d mI rP cnP tyCtor margs idx) := by
  unfold iotaIndexOkHF2
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (M3aShared.kExtKeep_Red_piResidualH _ _) (fun o => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs _)) (fun _ => ?_)
    exact kExtKeep_defEqListH hK fe eager d _ _
  · exact kExtKeep_pure _

/-- `majorIsProofH`: the rules' family, then one `prop_pw` call, then the major's io type. -/
theorem kExtKeep_majorIsProofH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (rules : List RecRuleH) (m : Handle) :
    KExtKeep (majorIsProofHF2 fe eager K d rules m) := by
  unfold majorIsProofHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_rulesNeverZeroH fe rules)) (fun b => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (PropPW.kExtKeep_proofPWLH fe m) (fun pw => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    exact kExtKeep_bind (kExtKeep_asks (hK.inferIO d m)) (fun t => M3aShared.kExtKeep_isPropTypeH hK fe eager d t)

/-- `formerNeverZeroH`: the stored type's residual sort substituted, or the former walked down. -/
theorem kExtKeep_formerNeverZeroH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    (d : Nat) (cvT : CValH) (caps : IndCapsH) (us : List Handle) :
    KExtKeep (formerNeverZeroHF2 fe eager K d cvT caps us) := by
  unfold formerNeverZeroHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_formerResSortH _)) (fun o => ?_)
  split
  · refine kExtKeep_bind (M3aShared.kExtKeep_Red_substLH _ _ _) (fun s' => ?_)
    exact kExtKeep_of_stateSame (kStateSame_Red_zeronessNeverD s')
  · refine kExtKeep_bind (M3aShared.kExtKeep_Red_instLPH _ _ _) (fun ty => ?_)
    refine kExtKeep_bind (Infer.kExtKeep_formerSortLoopH hK _ _ _) (fun o2 => ?_)
    split
    · exact kExtKeep_of_stateSame (kStateSame_Red_zeronessNeverD _)
    · exact kExtKeep_pure _

theorem kExtKeep_iotaCase3H {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat) (isK : Bool)
    (induct : Handle) (us : List Handle) :
    KExtKeep (iotaCase3HF2 fe eager K d isK induct us) := by
  unfold iotaCase3HF2
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorFamilyH fe induct)) (fun cf => ?_)
  split
  · refine kExtKeep_ite ?_ (kExtKeep_pure _)
    exact kExtKeep_bind (kExtKeep_formerNeverZeroH hK fe eager _ _ _ us) (fun _ =>
      kExtKeep_pure _)
  · exact kExtKeep_pure _

/-- `pinArgsH`: each nested-rule pin at the recursor's levels and leading arguments. -/
theorem kExtKeep_pinArgsH (lps us args : List Handle) (t : Nat) :
    ∀ (pins : List Handle), KExtKeep (pinArgsHF2 lps us args t pins) := by
  intro pins
  induction pins with
  | nil => rw [pinArgsHF2]; exact kExtKeep_pure _
  | cons p ps ih =>
    rw [pinArgsHF2]
    refine kExtKeep_bind (M3aShared.kExtKeep_Red_instLPH _ _ _) (fun _ => ?_)
    refine kExtKeep_bind (M3aShared.kExtKeep_Red_instSpineH _ _ _) (fun _ => ?_)
    exact kExtKeep_bind ih (fun _ => kExtKeep_pure _)

theorem kExtKeep_isEquivListLH : ∀ (us vs : List Handle), KExtKeep (isEquivListLHF2 us vs) := by
  intro us
  induction us with
  | nil =>
    intro vs
    cases vs with
    | nil => unfold isEquivListLHF2; exact kExtKeep_pure _
    | cons v vs => unfold isEquivListLHF2; exact kExtKeep_pure _
  | cons u us ih =>
    intro vs
    cases vs with
    | nil => unfold isEquivListLHF2; exact kExtKeep_pure _
    | cons v vs =>
      unfold isEquivListLHF2
      refine kExtKeep_bind (M3a.kExtKeep_isEquivLH u v) (fun o => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_pure _
      · exact ih vs

scoped macro "kleaf2" : tactic => `(tactic| with_reducible (first
  | exact kExtKeep_pure _
  | exact kExtKeep_throw _
  | exact M3c.kExtKeep_Red_mkE _
  | exact kExtKeep_of_stateSame (kStateSame_Red_view _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_appFn _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_appArgs _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_appArgsArr _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_lsLen _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_lsView _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_numArgs _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_findC _ _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_findProj _ _ _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_findTable _ _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_strOf _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_fabGuardD _ _ _)
  | exact kExtKeep_of_stateSame (kStateSame_Red_zeronessNeverD _)
  | exact kExtKeep_of_stateSame (kStateSame_formerResSortH _)
  | exact kExtKeep_of_stateSame (kStateSame_ctorViewH _ _)
  | exact kExtKeep_of_stateSame (kStateSame_ctorFamilyH _ _)
  | exact kExtKeep_of_stateSame (kStateSame_rulesNeverZeroH _ _)
  | exact kExtKeep_of_stateSame (kStateSame_iotaNoCertH _ _ _ _)
  | exact kExtKeep_of_stateSame kStateSame_get
  | exact M3a.kExtKeep_Red_nameH _
  | exact M3c.kExtKeep_Red_mkAppN _ _
  | exact M3a.kExtKeep_Red_mkAppRange _ _ _ _
  | exact M3a.kExtKeep_Red_strLitH _
  | exact M3a.kExtKeep_Red_natLitH _
  | exact M3a.kExtKeep_Red_strLitToCtor _
  | exact M3a.kExtKeep_Red_natLitToCtor _
  | exact M3aShared.kExtKeep_Red_zeroL
  | exact kExtKeep_Red_fueled _
  | exact M3aShared.kExtKeep_Red_instLPH _ _ _
  | exact M3aShared.kExtKeep_Red_substLH _ _ _
  | exact M3aShared.kExtKeep_Red_substLsH _ _ _
  | exact M3aShared.kExtKeep_Red_instSpineH _ _ _
  | exact M3aShared.kExtKeep_Red_piResidualH _ _
  | exact M3c.kExtKeep_Red_instRev _ _ _
  | exact M3c.kExtKeep_Red_inst1 _ _ _
  | exact Infer.kExtKeep_instListH _ _ _
  | exact M3a.kExtKeep_isEquivLH _ _
  | exact kExtKeep_isEquivListLH _ _
  | exact kExtKeep_isNatSuccAppH _
  | exact kExtKeep_spineArgH _ _
  | exact kExtKeep_projNodesH _ _ _
  | exact kExtKeep_paramLs _
  | exact kExtKeep_pinArgsH _ _ _ _ _
  | exact kExtKeep_litToCtorIfNatH _ _ _
  | exact PropPW.kExtKeep_instLevelParamsH _ _ _
  | exact kExtKeep_constTyAtFH _ (kExtKeep_constTyCompute _) _
  | exact kExtKeep_ruleBodyAtH _ (kExtKeep_ruleBodyCompute _) _))

scoped macro "kcone2" : tactic => `(tactic|
  (try simp only []
   repeat' (first
     | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
     | with_reducible refine kExtKeep_ite ?_ ?_
     | with_reducible refine kExtKeep_asks ?_
     | kleaf2
     | with_reducible exact hK.whnf _ _
     | with_reducible exact hK.infer _ _
     | with_reducible exact hK.inferIO _ _
     | with_reducible exact hK.defeq _ _ _
     | with_reducible exact hK.whnfCore _ _ _
     | with_reducible exact M3aShared.kExtKeep_proofIrrelH hK _ _ _ _ _
     | with_reducible exact M3aShared.kExtKeep_isPropTypeH hK _ _ _ _
     | with_reducible exact kExtKeep_defEqListH hK _ _ _ _ _
     | with_reducible exact Infer.kExtKeep_formerSortLoopH hK _ _ _
     | with_reducible exact kExtKeep_formerNeverZeroH hK _ _ _ _ _ _
     | with_reducible exact kExtKeep_iotaCase3H hK _ _ _ _ _ _
     | with_reducible exact kExtKeep_iotaCertsFullH hK _ _ _ _ _
     | with_reducible exact kExtKeep_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
     | with_reducible exact kExtKeep_majorIsProofH hK _ _ _ _ _
     | with_reducible exact kExtKeep_majorToCtorH hK _ _ _ _ _ _ _
     | with_reducible exact kExtKeep_prepareMajorH hK _ _ _ _ _ _ _
     | split)))

/-! ## The major's rescues and the step -/

/-- `majorToCtorH`: the major classified, with the K and η rescues. -/
theorem kExtKeep_majorToCtorH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (recName : Handle) (isK : Bool) (rules : List RecRuleH) (major : Handle) :
    KExtKeep (majorToCtorHF2 fe eager K d recName isK rules major) := by
  unfold majorToCtorHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_ctorViewH fe major)) (fun v => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ciF2 => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ci2 => ?_)
      split
      · refine kExtKeep_ite ?_ ?_
        · refine kExtKeep_bind (kExtKeep_asks (hK.inferIO d major)) (fun t0 => ?_)
          refine kExtKeep_bind (hK.whnf d t0) (fun tmaj => ?_)
          refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn tmaj)) (fun hd => ?_)
          refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
          split
          · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsLen _)) (fun _ => ?_)
            refine kExtKeep_ite ?_ (kExtKeep_pure _)
            refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs tmaj))
              (fun margs => ?_)
            refine kExtKeep_ite ?_ (kExtKeep_pure _)
            refine kExtKeep_bind (M3c.kExtKeep_Red_mkE _) (fun h => ?_)
            refine kExtKeep_bind (M3c.kExtKeep_Red_mkAppN _ _) (fun fab => ?_)
            refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_fabGuardD d fab major))
              (fun g => ?_)
            split
            · refine kExtKeep_bind (hK.inferIO d fab) (fun tfab => ?_)
              refine kExtKeep_bind (hK.defeq d tmaj tfab) (fun eq => ?_)
              split
              · refine kExtKeep_bind (M3aShared.kExtKeep_proofIrrelH hK fe eager d fab major) (fun pi => ?_)
                split
                · exact kExtKeep_of_stateSame (kStateSame_ctorViewH fe fab)
                · exact kExtKeep_pure _
              · exact kExtKeep_pure _
            · exact kExtKeep_pure _
          · exact kExtKeep_pure _
        · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findTable fe _))
            (fun tbl => ?_)
          split
          · refine kExtKeep_bind (kExtKeep_asks (hK.inferIO d major)) (fun t0 => ?_)
            refine kExtKeep_bind (hK.whnf d t0) (fun tmaj => ?_)
            refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn tmaj))
              (fun hd => ?_)
            refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
            split
            · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs tmaj))
                (fun margs => ?_)
              refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsView _))
                (fun ustL => ?_)
              refine kExtKeep_ite ?_ (kExtKeep_pure _)
              refine kExtKeep_bind (kExtKeep_projNodesH _ _ _) (fun projs => ?_)
              refine kExtKeep_bind (M3c.kExtKeep_Red_mkE _) (fun h => ?_)
              refine kExtKeep_bind (M3c.kExtKeep_Red_mkAppN _ _) (fun fab => ?_)
              refine kExtKeep_bind
                (kExtKeep_of_stateSame (kStateSame_Red_fabGuardD d fab major)) (fun g => ?_)
              split
              · exact kExtKeep_of_stateSame (kStateSame_ctorViewH fe fab)
              · exact kExtKeep_pure _
            · exact kExtKeep_pure _
          · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- `prepareMajorH`: the rescues on the raw major, then whnf, literal, rescue. -/
theorem kExtKeep_prepareMajorH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (recName : Handle) (isK : Bool) (rules : List RecRuleH) (major : Handle) :
    KExtKeep (prepareMajorHF2 fe eager K d recName isK rules major) := by
  have post : ∀ (vE : MajorViewH) (succ : Bool), KExtKeep
      (if (vE.isCtor && !succ) = true then pure vE
       else do
         let p ← majorIsProofHF2 fe eager K d rules vE.expr
         if p = true then pure vE
         else do
           let m0 ← K.whnf d vE.expr
           let m1 ← litToCtorIfNatHF2 fe eager m0
           majorToCtorHF2 fe eager K d recName isK rules m1) := by
    intro vE succ
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (kExtKeep_majorIsProofH hK fe eager d rules _) (fun p => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (hK.whnf d _) (fun m0 => ?_)
    refine kExtKeep_bind (kExtKeep_litToCtorIfNatH fe eager m0) (fun m1 => ?_)
    exact kExtKeep_majorToCtorH hK fe eager d recName isK rules m1
  have mid : ∀ vE : MajorViewH, KExtKeep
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
    fun vE => kExtKeep_ite_bind (kExtKeep_isNatSuccAppH _) (kExtKeep_pure _) (post vE)
  unfold prepareMajorHF2
  refine kExtKeep_ite (kExtKeep_majorToCtorH hK fe eager d recName isK rules major) ?_
  exact kExtKeep_bind (kExtKeep_majorToCtorH hK fe eager d recName isK rules major) mid

set_option maxHeartbeats 1000000 in
/-- **The ι step declares nothing.** The rule's shape (`rl.fire`) is decided FIRST, with `cases`, before
the certificate block is walked: the block matches on it twice (once for the comparand levels, once for the
comparand arguments) with a shared continuation, which Lean compiles to a join point (`have __do_jp := …`)
that `split` cannot enter and `simp only []` can only inline by duplicating both tails. -/
theorem kExtKeep_iotaRecH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH)
    (args : Array Handle) : KExtKeep (iotaRecHF2 fe eager K d c us cv mI rP isK rules args) := by
  unfold iotaRecHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  refine kExtKeep_ite ?_ (kExtKeep_pure _)
  refine kExtKeep_bind (kExtKeep_spineArgH _ _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_prepareMajorH hK _ _ _ _ _ _ _) (fun _ => ?_)
  split
  ·
    split
    ·
      rename_i rl _
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgsArr _)) (fun _ => ?_)
      refine kExtKeep_ite ?_ (kExtKeep_pure _)
      refine kExtKeep_bind ?_ (fun _ => ?_)
      ·
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_iotaNoCertH _ _ _ _)) (fun _ => ?_)
        refine kExtKeep_ite (kExtKeep_pure _) ?_
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
        cases hfire : rl.fire with
        | nested lvls pins =>
          refine kExtKeep_bind (M3aShared.kExtKeep_Red_substLsH _ _ _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_asks (kExtKeep_iotaCase3H hK _ _ _ _ _ _)) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_isEquivListLH _ _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_Red_fueled _) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          refine kExtKeep_bind (kExtKeep_pinArgsH _ _ _ _ _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_defEqListH hK _ _ _ _ _) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          refine kExtKeep_bind (M3c.kExtKeep_Red_mkE _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_constTyAtFH _ (kExtKeep_constTyCompute _) _)
            (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_iotaCertsFullH hK _ _ _ _ _) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          exact kExtKeep_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
        | plain =>
          refine kExtKeep_bind (kExtKeep_paramLs _) (fun _ => ?_)
          refine kExtKeep_bind (M3aShared.kExtKeep_Red_substLsH _ _ _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_asks (kExtKeep_iotaCase3H hK _ _ _ _ _ _)) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_isEquivListLH _ _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_Red_fueled _) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          refine kExtKeep_bind (kExtKeep_pure _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_defEqListH hK _ _ _ _ _) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          refine kExtKeep_bind (M3c.kExtKeep_Red_mkE _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_constTyAtFH _ (kExtKeep_constTyCompute _) _)
            (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_iotaCertsFullH hK _ _ _ _ _) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          exact kExtKeep_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
        | levels lvls =>
          refine kExtKeep_bind (M3aShared.kExtKeep_Red_substLsH _ _ _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_asks (kExtKeep_iotaCase3H hK _ _ _ _ _ _)) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsView _)) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_isEquivListLH _ _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_Red_fueled _) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          refine kExtKeep_bind (kExtKeep_pure _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_defEqListH hK _ _ _ _ _) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          refine kExtKeep_bind (M3c.kExtKeep_Red_mkE _) (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_constTyAtFH _ (kExtKeep_constTyCompute _) _)
            (fun _ => ?_)
          refine kExtKeep_bind (kExtKeep_iotaCertsFullH hK _ _ _ _ _) (fun _ => ?_)
          refine kExtKeep_ite ?_ (kExtKeep_pure _)
          exact kExtKeep_iotaIndexOkH hK _ _ _ _ _ _ _ _ _
      ·
        refine kExtKeep_ite ?_ (kExtKeep_pure _)
        refine kExtKeep_bind (kExtKeep_ruleBodyAtH _ (kExtKeep_ruleBodyCompute _) _)
          (fun _ => ?_)
        exact kExtKeep_bind (M3c.kExtKeep_Red_instRev _ _ _) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- `iotaRecAtH`: the ι step at a spine. -/
theorem kExtKeep_iotaRecAtH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (e : Handle) : KExtKeep (iotaRecAtHF2 fe eager K d e) := by
  unfold iotaRecAtHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn e)) (fun hd => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun ciF2 => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_numArgs e)) (fun na => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsLen _)) (fun nus => ?_)
      refine kExtKeep_ite ?_ (kExtKeep_pure _)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgsArr e)) (fun as => ?_)
      exact kExtKeep_iotaRecH hK fe eager d _ _ _ _ _ _ _ as
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

end ConLecheX86.F2.Prove.F11.ExtKeep.Iota
