import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.WhnfCoreP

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
open ConLecheX86.F2.Prove.F11.Strict.WhnfCoreP

namespace ConLecheX86.F2.Prove.F11.Strict.ProjOne

variable {dd : Nat}

theorem st_oneWalkH (fe : EnvV) (h f : Handle) : St dd (oneWalkH fe h f) := by
  unfold oneWalkH
  refine st_bind (st_probeConstVal _) (fun _ => ?_)
  split
  · exact st_pure _
  · refine st_bind (rd_Red_view _) (fun _ => ?_)
    split
    · exact st_get_bind (fun _ => rfl) (fun _ => st_pure _)
    · exact st_pure _

theorem st_twoWalksH (L : Lim2) (fe : EnvV) (eager : Bool) (sn : Handle) (i : Nat) (pe h : Handle) (na a : Nat) (b f : Handle) :
    St dd (twoWalksHF2 L fe eager sn i pe h na a b f) := by
  unfold twoWalksHF2
  refine st_bind (st_partsAtH _ _ _ _ _ _) (fun _ => ?_)
  split
  · exact st_pure _
  · refine st_bind (rd_Red_appArgsArr _) (fun _ => st_ite ?_ ?_)
    · exact st_bind (ConLecheX86.F2.Prove.F11.Strict.M3a.st_askRangeH _ _ _ _) (fun _ => st_pure _)
    · exact st_bind (ConLecheX86.F2.Prove.F11.Strict.M3a.st_askRangeH _ _ _ _)
        (fun _ => st_bind (Knot.st_putUM _ _ _ _ _ _)
          (fun _ => ConLecheX86.F2.Prove.F11.Strict.M3a.st_reduceProjCoreH _ _ _ _))

set_option maxHeartbeats 2000000 in
theorem st_projLazyAtOH (L : Lim2) {LR : Handle → Handle → Array Handle → RM Handle} (hLR : ∀ {dp : Nat} h f args, St dp (LR h f args)) (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe h : Handle) (na : Nat) : St dd (projLazyAtOHF2 L LR fe eager sn i pe h na) := by
  unfold projLazyAtOHF2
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
    | with_reducible exact hLR _ _ _
    | with_reducible exact st_oneWalkH _ _ _
    | with_reducible exact st_twoWalksH _ _ _ _ _ _ _ _ _ _ _
    | with_reducible exact st_peelLamsH _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.Strict.M3a.st_reduceProjCoreH _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.Strict.M3a.st_askRangeH _ _ _ _
    | with_reducible exact st_askSeenH _
    | with_reducible exact Knot.st_putUM _ _ _ _ _ _
    | with_reducible refine st_ite ?_ ?_
    | with_reducible refine st_asks ?_
    | with_reducible refine st_bind ?_ (fun _ => ?_)
    | split)

theorem st_projLazyOH (L : Lim2) {LR : Handle → Handle → Array Handle → RM Handle} (hLR : ∀ {dp : Nat} h f args, St dp (LR h f args)) (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe : Handle) : St dd (projLazyOHF2 L LR fe eager sn i pe) := by
  unfold projLazyOHF2
  refine st_bind (rd_Red_view _) (fun v => ?_)
  split
  · refine st_bind (st_probeU _ _ _ _) (fun _ => ?_)
    split
    · exact st_pure _
    · refine st_bind (rd_Red_numArgs _) (fun _ => ?_)
      refine st_bind (rd_Red_appFn _) (fun _ => ?_)
      exact st_projLazyAtOH L hLR fe eager sn i pe _ _
  · refine st_bind (st_probeU _ _ _ _) (fun _ => ?_)
    split
    · exact st_pure _
    · exact st_projLazyAtOH L hLR fe eager sn i pe pe 0
  · exact st_pure _

end ConLecheX86.F2.Prove.F11.Strict.ProjOne
