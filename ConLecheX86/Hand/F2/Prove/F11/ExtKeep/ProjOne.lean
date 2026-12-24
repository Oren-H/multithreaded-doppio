import ConLecheX86.Hand.F2.Prove.F11.ExtKeep.WhnfCoreP
import ConLecheX86.Hand.F2.Model2.CopyR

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
open ConLecheX86.Prove.F11.ExtKeep.Iota
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Iota
open ConLecheX86.Hand.Model.ProjLazy

open ConLecheX86.Hand.F2.Prove.F11.ExtKeep.WhnfCoreP

namespace ConLecheX86.Hand.F2.Prove.F11.ExtKeep.ProjOne

/-- `oneWalkH`: reads only. -/
theorem kExtKeep_oneWalkH (fe : EnvV) (h f : Handle) : KExtKeep (oneWalkH fe h f) := by
  unfold oneWalkH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeConstVal _)) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view _)) (fun _ => ?_)
    split
    · exact kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_pure _

/-- `twoWalksHF2`: the parts at the levels, the nodes of the second walk, the second visit's `whnf` put, and reads. -/
theorem kExtKeep_twoWalksH (L : Lim2) (fe : EnvV) (eager : Bool) (sn : Handle) (i : Nat) (pe h : Handle) (na a : Nat) (b f : Handle) :
    KExtKeep (twoWalksHF2 L fe eager sn i pe h na a b f) := by
  unfold twoWalksHF2
  refine kExtKeep_bind (kExtKeep_partsAtH _ _ _ _ _ _) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgsArr _)) (fun _ => kExtKeep_ite ?_ ?_)
    · exact kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_askRangeH _ _ _ _) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_askRangeH _ _ _ _)
        (fun _ => kExtKeep_bind (ConLecheX86.F2.Prove.F11.ExtKeep.Knot.kExtKeep_putUM _ _ _ _ _ _)
          (fun _ => ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_reduceProjCoreH _ _ _ _))

set_option maxHeartbeats 2000000 in
/-- `projLazyAtOHF2`: as `projLazyAtHF2`, with the nodes of the one walk `LR`. -/
theorem kExtKeep_projLazyAtOH (L : Lim2) {LR : Handle → Handle → Array Handle → RM Handle} (hLR : ∀ h f args, KExtKeep (LR h f args)) (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe h : Handle) (na : Nat) : KExtKeep (projLazyAtOHF2 L LR fe eager sn i pe h na) := by
  unfold projLazyAtOHF2
  try simp only []
  repeat' (first
    | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
    | with_reducible refine kExtKeep_ite ?_ ?_
    | with_reducible refine kExtKeep_asks ?_
    | kleaf2
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_levelsNilQH _)
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_probeU _ _ _ _)
    | with_reducible
        exact ConLecheX86.F2.Prove.F11.ExtKeep.M3c.kExtKeep_constValH _
          (fun _ _ _ => ConLecheX86.F2.Prove.F11.ExtKeep.PropPW.kExtKeep_instLevelParamsH _ _ _) _
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_probeConstVal _)
    | with_reducible exact kExtKeep_atLevelsH _ _ _
    | with_reducible exact hLR _ _ _
    | with_reducible exact kExtKeep_oneWalkH _ _ _
    | with_reducible exact kExtKeep_twoWalksH _ _ _ _ _ _ _ _ _ _ _
    | with_reducible exact kExtKeep_peelLamsH _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_reduceProjCoreH _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_askRangeH _ _ _ _
    | with_reducible exact kExtKeep_askSeenH _
    | with_reducible exact ConLecheX86.F2.Prove.F11.ExtKeep.Knot.kExtKeep_putUM _ _ _ _ _ _
    | split)

/-- `projLazyOHF2`: the second form of the model with the one walk keeps what `LR` keeps. -/
theorem kExtKeep_projLazyOH (L : Lim2) {LR : Handle → Handle → Array Handle → RM Handle} (hLR : ∀ h f args, KExtKeep (LR h f args)) (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe : Handle) : KExtKeep (projLazyOHF2 L LR fe eager sn i pe) := by
  unfold projLazyOHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view _)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun _ => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_numArgs _)) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn _)) (fun _ => ?_)
      exact kExtKeep_projLazyAtOH L hLR fe eager sn i pe _ _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun _ => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_projLazyAtOH L hLR fe eager sn i pe pe 0
  · exact kExtKeep_pure _

end ConLecheX86.Hand.F2.Prove.F11.ExtKeep.ProjOne
