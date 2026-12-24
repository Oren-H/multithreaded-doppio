import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Model2.U5
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.Defeq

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
open ConLecheX86.F2.Prove.F11.Strict.Iota
open ConLecheX86.Hand.Model.ProjLazy

namespace ConLecheX86.F2.Prove.F11.Strict.WhnfCoreP

variable {dd : Nat}

theorem st_peelLamsH : ∀ (n : Nat) (t : Handle), St dd (peelLamsH n t) := by
  intro n
  induction n with
  | zero => intro t; unfold peelLamsH; exact st_pure _
  | succ n ih =>
    intro t
    unfold peelLamsH
    refine st_bind (rd_Red_view _) (fun _ => ?_)
    split
    · exact ih _
    · exact st_pure _

theorem st_xSeenH (pe : Handle) : St dd (xSeenH pe) := fun s s' a hs h => by
  rw [xSeenH_run] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  have hp : ∀ s : RState, seenPut (up s) pe = up (seenPut s pe) ∧ (seenPut s pe).strict = s.strict ∧ (seenPut s pe).opened = s.opened ∧ (seenPut s pe).lows = s.lows ∧
      (seenPut s pe).store.ctx = s.store.ctx := fun s => by
    have hx := pass_xPut pe (fun x => { x with seen := 1 })
    unfold seenPut
    by_cases hc : s.store.resBit pe = true
    · have hc' : (up s).store.resBit pe = true := hc
      rw [ite_eq_left hc, ite_eq_left hc']; exact ⟨hx.up s, hx.strict s, hx.opened s, hx.lows s, hx.ctx s⟩
    · have hc' : ¬ (up s).store.resBit pe = true := hc
      rw [ite_eq_right hc, ite_eq_right hc']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp s
  refine ⟨⟨h2.trans hs, by rw [h3]; exact .refl _ _, by rw [h4]; exact .refl _ _⟩, fun _ => ⟨?_, h5⟩⟩
  rw [xSeenH_run, h1]; rfl

theorem st_askSeenH (pe : Handle) : St dd (askSeenH pe) := by
  unfold askSeenH
  exact st_get_bind (fun _ => rfl) (fun _ => st_bind (st_xSeenH pe) (fun _ => st_ite (st_asks (st_pure _)) (st_pure _)))

theorem st_constInstH (fe : EnvV) (h e : Handle) : St dd (constInstHF2 fe h e) := by
  unfold constInstHF2
  refine st_bind (rd_Red_view _) (fun _ => ?_)
  split
  · refine st_bind (rd_Red_findC _ _) (fun _ => ?_)
    split
    · exact ConLecheX86.F2.Prove.F11.Strict.PropPW.st_instLevelParamsH _ _ _
    · exact st_throw _
  · exact st_throw _

theorem st_atLevelsH (fe : EnvV) (h t : Handle) : St dd (atLevelsHF2 fe h t) := by
  unfold atLevelsHF2
  refine st_bind (st_probeConstVal _) (fun _ => ?_)
  split
  · exact st_pure _
  · exact st_asks (st_constInstH _ _ _)

theorem st_partsAtH (fe : EnvV) (h : Handle) (na a : Nat) (b f : Handle) : St dd (partsAtHF2 fe h na a b f) := by
  unfold partsAtHF2
  refine st_bind (st_probeConstVal _) (fun _ => ?_)
  split
  · exact st_pure _
  · refine st_ite ?_ ?_
    · exact st_bind (st_asks (st_constInstH _ _ _)) (fun _ => st_pure _)
    · refine st_bind (st_asks (ConLecheX86.F2.Prove.F11.Strict.M3c.st_constValH _
        (fun _ _ _ => ConLecheX86.F2.Prove.F11.Strict.PropPW.st_instLevelParamsH _ _ _) _)) (fun _ => ?_)
      refine st_bind (st_peelLamsH _ _) (fun _ => ?_)
      split <;> exact st_pure _

set_option maxHeartbeats 2000000 in
theorem st_projLazyAtH (L : Lim2) (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe h : Handle) (na : Nat) :
    St dd (projLazyAtHF2 L fe eager sn i pe h na) := by
  unfold projLazyAtHF2
  try simp only []
  repeat' (first
    | first
        | with_reducible exact st_pure _
        | with_reducible exact st_throw _
        | with_reducible exact M3c.st_Red_mkE _
        | with_reducible exact M3c.st_Red_mkApp _ _
        | with_reducible exact rd_Red_isStuckHead _
        | with_reducible exact rd_Red_view _
        | with_reducible exact rd_Red_appFn _
        | with_reducible exact rd_Red_appArgs _
        | with_reducible exact rd_Red_appArgsArr _
        | with_reducible exact rd_Red_lsLen _
        | with_reducible exact rd_Red_lsView _
        | with_reducible exact rd_Red_numArgs _
        | with_reducible exact rd_Red_findC _ _
        | with_reducible exact rd_Red_findProj _ _ _
        | with_reducible exact rd_Red_findTable _ _
        | with_reducible exact rd_Red_strOf _
        | with_reducible exact st_fabGuardD _ _ _
        | with_reducible exact rd_Red_zeronessNeverD _
        | with_reducible exact rd_formerResSortH _
        | with_reducible exact rd_ctorViewH _ _
        | with_reducible exact rd_ctorFamilyH _ _
        | with_reducible exact rd_rulesNeverZeroH _ _
        | with_reducible exact rd_iotaNoCertH _ _ _ _
        | with_reducible refine st_get_bind ?_ (fun _ => ?_)
        | exact fun _ => rfl
        | with_reducible exact M3a.st_Red_nameH _
        | with_reducible exact M3c.st_Red_mkAppN _ _
        | with_reducible exact M3a.st_Red_mkAppRange _ _ _ _
        | with_reducible exact M3a.st_Red_strLitH _
        | with_reducible exact M3a.st_Red_natLitH _
        | with_reducible exact M3a.st_Red_strLitToCtor _
        | with_reducible exact M3a.st_Red_natLitToCtor _
        | with_reducible exact M3aShared.st_Red_zeroL
        | with_reducible exact st_Red_fueled _
        | with_reducible exact M3aShared.st_Red_instLPH _ _ _
        | with_reducible exact M3aShared.st_Red_substLH _ _ _
        | with_reducible exact M3aShared.st_Red_substLsH _ _ _
        | with_reducible exact M3aShared.st_Red_instSpineH _ _ _
        | with_reducible exact M3aShared.st_Red_piResidualH _ _
        | with_reducible exact M3c.st_Red_instRev _ _ _
        | with_reducible exact M3c.st_Red_inst1 _ _ _
        | with_reducible exact Infer.st_instListH _ _ _
        | with_reducible exact M3a.st_isEquivLH _ _
        | with_reducible exact st_isEquivListLH _ _
        | with_reducible exact st_isNatSuccAppH _
        | with_reducible exact st_spineArgH _ _
        | with_reducible exact st_projNodesH _ _ _
        | with_reducible exact st_paramLs _
        | with_reducible exact st_pinArgsH _ _ _ _ _
        | with_reducible exact st_litToCtorIfNatH _ _ _
        | with_reducible exact PropPW.st_instLevelParamsH _ _ _
        | with_reducible exact st_constTyAtFH _ (st_constTyCompute _) _
        | with_reducible exact st_ruleBodyAtH _ (st_ruleBodyCompute _) _
    | with_reducible exact rd_levelsNilQH _
    | with_reducible exact st_probeU _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.Strict.M3c.st_constValH _ (fun _ _ _ => ConLecheX86.F2.Prove.F11.Strict.PropPW.st_instLevelParamsH _ _ _) _
    | with_reducible exact st_probeConstVal _
    | with_reducible exact st_atLevelsH _ _ _
    | with_reducible exact st_partsAtH _ _ _ _ _ _
    | with_reducible exact st_peelLamsH _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.Strict.M3a.st_reduceProjCoreH _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.Strict.M3a.st_askRangeH _ _ _ _
    | with_reducible exact st_askSeenH _
    | with_reducible exact Knot.st_putUM _ _ _ _ _ _
    | with_reducible refine st_ite ?_ ?_
    | with_reducible refine st_asks ?_
    | with_reducible refine st_bind ?_ (fun _ => ?_)
    | split)

theorem st_projLazyH (L : Lim2) (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe : Handle) : St dd (projLazyHF2 L fe eager sn i pe) := by
  unfold projLazyHF2
  refine st_bind (rd_Red_view _) (fun v => ?_)
  split
  · refine st_bind (st_probeU _ _ _ _) (fun _ => ?_)
    split
    · exact st_pure _
    · refine st_bind (rd_Red_numArgs _) (fun _ => ?_)
      refine st_bind (rd_Red_appFn _) (fun _ => ?_)
      exact st_projLazyAtH L fe eager sn i pe _ _
  · refine st_bind (st_probeU _ _ _ _) (fun _ => ?_)
    split
    · exact st_pure _
    · exact st_projLazyAtH L fe eager sn i pe pe 0
  · exact st_pure _

set_option maxHeartbeats 1000000 in
theorem st_whnfCoreStepP {K : KnotH} (hK : StKnot K) (L : Lim2) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) (h e : Handle) : St d (whnfCoreStepPF2 L fe eager K d cheap h e) := by
  unfold whnfCoreStepPF2
  try simp only []
  repeat' (first
    | first
        | with_reducible exact st_pure _
        | with_reducible exact st_throw _
        | with_reducible exact M3c.st_Red_mkE _
        | with_reducible exact M3c.st_Red_mkApp _ _
        | with_reducible exact rd_Red_isStuckHead _
        | with_reducible exact rd_Red_view _
        | with_reducible exact rd_Red_appFn _
        | with_reducible exact rd_Red_appArgs _
        | with_reducible exact rd_Red_appArgsArr _
        | with_reducible exact rd_Red_lsLen _
        | with_reducible exact rd_Red_lsView _
        | with_reducible exact rd_Red_numArgs _
        | with_reducible exact rd_Red_findC _ _
        | with_reducible exact rd_Red_findProj _ _ _
        | with_reducible exact rd_Red_findTable _ _
        | with_reducible exact rd_Red_strOf _
        | with_reducible exact st_fabGuardD _ _ _
        | with_reducible exact rd_Red_zeronessNeverD _
        | with_reducible exact rd_formerResSortH _
        | with_reducible exact rd_ctorViewH _ _
        | with_reducible exact rd_ctorFamilyH _ _
        | with_reducible exact rd_rulesNeverZeroH _ _
        | with_reducible exact rd_iotaNoCertH _ _ _ _
        | with_reducible refine st_get_bind ?_ (fun _ => ?_)
        | exact fun _ => rfl
        | with_reducible exact M3a.st_Red_nameH _
        | with_reducible exact M3c.st_Red_mkAppN _ _
        | with_reducible exact M3a.st_Red_mkAppRange _ _ _ _
        | with_reducible exact M3a.st_Red_strLitH _
        | with_reducible exact M3a.st_Red_natLitH _
        | with_reducible exact M3a.st_Red_strLitToCtor _
        | with_reducible exact M3a.st_Red_natLitToCtor _
        | with_reducible exact M3aShared.st_Red_zeroL
        | with_reducible exact st_Red_fueled _
        | with_reducible exact M3aShared.st_Red_instLPH _ _ _
        | with_reducible exact M3aShared.st_Red_substLH _ _ _
        | with_reducible exact M3aShared.st_Red_substLsH _ _ _
        | with_reducible exact M3aShared.st_Red_instSpineH _ _ _
        | with_reducible exact M3aShared.st_Red_piResidualH _ _
        | with_reducible exact M3c.st_Red_instRev _ _ _
        | with_reducible exact M3c.st_Red_inst1 _ _ _
        | with_reducible exact Infer.st_instListH _ _ _
        | with_reducible exact M3a.st_isEquivLH _ _
        | with_reducible exact st_isEquivListLH _ _
        | with_reducible exact st_isNatSuccAppH _
        | with_reducible exact st_spineArgH _ _
        | with_reducible exact st_projNodesH _ _ _
        | with_reducible exact st_paramLs _
        | with_reducible exact st_pinArgsH _ _ _ _ _
        | with_reducible exact st_litToCtorIfNatH _ _ _
        | with_reducible exact PropPW.st_instLevelParamsH _ _ _
        | with_reducible exact st_constTyAtFH _ (st_constTyCompute _) _
        | with_reducible exact st_ruleBodyAtH _ (st_ruleBodyCompute _) _
    | with_reducible exact hK.whnf _ _
    | with_reducible exact hK.whnfCore _ _ _
    | with_reducible exact st_projLazyH _ _ _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.Strict.WhnfCore.st_whnfStuckH hK _ _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.Strict.WhnfCore.st_whnfAppH hK _ _ _ _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.Strict.M3a.st_reduceProjCoreH _ _ _ _
    | with_reducible refine st_ite ?_ ?_
    | with_reducible refine st_asks ?_
    | with_reducible refine st_bind ?_ (fun _ => ?_)
    | split)

set_option maxHeartbeats 1000000 in
theorem st_whnfCoreLoopP {K : KnotH} (hK : StKnot K) (L : Lim2) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) : ∀ (n : Nat) (pend : List Handle) (e : Handle),
    St d (whnfCoreLoopPF2 L fe eager K d cheap n pend e) := by
  intro n
  induction n with
  | zero => intro pend e; rw [whnfCoreLoopPF2]; exact st_throw _
  | succ n ih =>
    intro pend e
    rw [whnfCoreLoopPF2]
    try simp only []
    repeat' (first
      | first
          | with_reducible exact st_pure _
          | with_reducible exact st_throw _
          | with_reducible exact M3c.st_Red_mkE _
          | with_reducible exact M3c.st_Red_mkApp _ _
          | with_reducible exact rd_Red_isStuckHead _
          | with_reducible exact rd_Red_view _
          | with_reducible exact rd_Red_appFn _
          | with_reducible exact rd_Red_appArgs _
          | with_reducible exact rd_Red_appArgsArr _
          | with_reducible exact rd_Red_lsLen _
          | with_reducible exact rd_Red_lsView _
          | with_reducible exact rd_Red_numArgs _
          | with_reducible exact rd_Red_findC _ _
          | with_reducible exact rd_Red_findProj _ _ _
          | with_reducible exact rd_Red_findTable _ _
          | with_reducible exact rd_Red_strOf _
          | with_reducible exact st_fabGuardD _ _ _
          | with_reducible exact rd_Red_zeronessNeverD _
          | with_reducible exact rd_formerResSortH _
          | with_reducible exact rd_ctorViewH _ _
          | with_reducible exact rd_ctorFamilyH _ _
          | with_reducible exact rd_rulesNeverZeroH _ _
          | with_reducible exact rd_iotaNoCertH _ _ _ _
          | with_reducible refine st_get_bind ?_ (fun _ => ?_)
          | exact fun _ => rfl
          | with_reducible exact M3a.st_Red_nameH _
          | with_reducible exact M3c.st_Red_mkAppN _ _
          | with_reducible exact M3a.st_Red_mkAppRange _ _ _ _
          | with_reducible exact M3a.st_Red_strLitH _
          | with_reducible exact M3a.st_Red_natLitH _
          | with_reducible exact M3a.st_Red_strLitToCtor _
          | with_reducible exact M3a.st_Red_natLitToCtor _
          | with_reducible exact M3aShared.st_Red_zeroL
          | with_reducible exact st_Red_fueled _
          | with_reducible exact M3aShared.st_Red_instLPH _ _ _
          | with_reducible exact M3aShared.st_Red_substLH _ _ _
          | with_reducible exact M3aShared.st_Red_substLsH _ _ _
          | with_reducible exact M3aShared.st_Red_instSpineH _ _ _
          | with_reducible exact M3aShared.st_Red_piResidualH _ _
          | with_reducible exact M3c.st_Red_instRev _ _ _
          | with_reducible exact M3c.st_Red_inst1 _ _ _
          | with_reducible exact Infer.st_instListH _ _ _
          | with_reducible exact M3a.st_isEquivLH _ _
          | with_reducible exact st_isEquivListLH _ _
          | with_reducible exact st_isNatSuccAppH _
          | with_reducible exact st_spineArgH _ _
          | with_reducible exact st_projNodesH _ _ _
          | with_reducible exact st_paramLs _
          | with_reducible exact st_pinArgsH _ _ _ _ _
          | with_reducible exact st_litToCtorIfNatH _ _ _
          | with_reducible exact PropPW.st_instLevelParamsH _ _ _
          | with_reducible exact st_constTyAtFH _ (st_constTyCompute _) _
          | with_reducible exact st_ruleBodyAtH _ (st_ruleBodyCompute _) _
      | with_reducible exact Knot.st_storeChainFH _ _ _ _ _ _ _
      | with_reducible exact st_whnfCoreLookupH _ _ _ _
      | with_reducible exact st_whnfCoreStepP hK _ _ _ _ _ _ _
      | exact ih _ _
      | with_reducible refine st_ite ?_ ?_
      | with_reducible refine st_asks ?_
      | with_reducible refine st_bind ?_ (fun _ => ?_)
      | split)

theorem st_whnfCoreBodyP {K : KnotH} (hK : StKnot K) (L : Lim2) (fe : EnvV) (eager : Bool)
    (cheap : Bool) (d : Nat) (e : Handle) :
    St d (whnfCoreBodyPF2 L fe eager K cheap d e) := by
  unfold whnfCoreBodyPF2
  exact st_whnfCoreLoopP hK L fe eager d cheap _ [] e

end ConLecheX86.F2.Prove.F11.Strict.WhnfCoreP
