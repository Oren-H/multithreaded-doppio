import ConLecheX86.F2.Compose.Values.UnfoldLimKeepsF2
import ConLecheX86.Hand.Prove.F11.KnotKeepProjOne
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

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
open ConLecheX86.Hand.Model.ProjLazy

open ConLecheX86.Hand.Prove.F11.KnotKeepWhnfCoreP

namespace ConLecheX86.Hand.F2.Prove.F11.KnotKeepProjOne

open ConLecheX86.Hand.Prove.F11.KnotKeepProjOne (kDeclKeep_oneWalkH)

/-- `twoWalksHF2`: the parts at the levels, the nodes of the second walk, the second visit's `whnf` put, and reads. -/
theorem kDeclKeep_twoWalksH (L : Lim2) (fe : EnvV) (eager : Bool) (sn : Handle) (i : Nat) (pe h : Handle) (na a : Nat) (b f : Handle) :
    KDeclKeep (twoWalksHF2 L fe eager sn i pe h na a b f) := by
  unfold twoWalksHF2
  refine kDeclKeep_bind (kDeclKeep_partsAtHF2 _ _ _ _ _ _) (fun _ => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgsArr _)) (fun _ => kDeclKeep_ite ?_ ?_)
    · exact kDeclKeep_bind (kDeclKeep_askRangeHF2 _ _ _ _) (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_bind (kDeclKeep_askRangeHF2 _ _ _ _) (fun _ => kDeclKeep_bind (kDeclKeep_putUMF2 _ _ _ _ _ _) (fun _ => kDeclKeep_reduceProjCoreHF2 _ _ _ _))

set_option maxHeartbeats 2000000 in
/-- `projLazyAtOHF2`: as `projLazyAtHF2`, with the nodes of the one walk `LR`. -/
theorem kDeclKeep_projLazyAtOH (L : Lim2) {LR : Handle → Handle → Array Handle → RM Handle} (hLR : ∀ h f args, KDeclKeep (LR h f args)) (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe h : Handle) (na : Nat) : KDeclKeep (projLazyAtOHF2 L LR fe eager sn i pe h na) := by
  unfold projLazyAtOHF2
  try simp only []
  repeat' (first
    | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
    | with_reducible refine kDeclKeep_ite ?_ ?_
    | with_reducible refine kDeclKeep_asks ?_
    | kleaf
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_probeU _ _ _ _)
    | with_reducible exact kDeclKeep_constValHF2 _ (fun _ _ _ => kDeclKeep_instLevelParamsHF2 _ _ _) _
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_probeConstVal _)
    | with_reducible exact kDeclKeep_atLevelsHF2 _ _ _
    | with_reducible exact hLR _ _ _
    | with_reducible exact kDeclKeep_oneWalkH _ _ _
    | with_reducible exact kDeclKeep_twoWalksH _ _ _ _ _ _ _ _ _ _ _
    | with_reducible exact kDeclKeep_peelLamsH _ _
    | with_reducible exact kDeclKeep_reduceProjCoreHF2 _ _ _ _
    | with_reducible exact kDeclKeep_askRangeHF2 _ _ _ _
    | with_reducible exact kDeclKeep_askSeenH _
    | with_reducible exact kDeclKeep_putUMF2 _ _ _ _ _ _
    | split)

/-- `projLazyOHF2`: the second form of the model with the one walk keeps what `LR` keeps. -/
theorem kDeclKeep_projLazyOH (L : Lim2) {LR : Handle → Handle → Array Handle → RM Handle} (hLR : ∀ h f args, KDeclKeep (LR h f args)) (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe : Handle) : KDeclKeep (projLazyOHF2 L LR fe eager sn i pe) := by
  unfold projLazyOHF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view _)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun _ => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_numArgs _)) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn _)) (fun _ => ?_)
      exact kDeclKeep_projLazyAtOH L hLR fe eager sn i pe _ _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun _ => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_projLazyAtOH L hLR fe eager sn i pe pe 0
  · exact kDeclKeep_pure _

end ConLecheX86.Hand.F2.Prove.F11.KnotKeepProjOne
