import ConLecheX86.Prove.F11.BelowKeep.WhnfCore
import ConLecheX86.Hand.Model.ProjLazy

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.M3c
open ConLecheX86.Prove.F11.BelowKeep.Infer
open ConLecheX86.Prove.F11.BelowKeep.M3a
open ConLecheX86.Prove.F11.BelowKeep.M3aShared
open ConLecheX86.Prove.F11.BelowKeep.PropPW
open ConLecheX86.Prove.F11.BelowKeep.Iota
open ConLecheX86.Prove.F11.BelowKeep.WhnfCore
open ConLecheX86.Hand.Model.ProjLazy

namespace ConLecheX86.Hand.Prove.F11.BelowKeep.WhnfCoreP

/-- `peelLamsH`: reads only. -/
theorem kExtKeep_peelLamsH : ∀ (n : Nat) (t : Handle), KExtKeep (peelLamsH n t) := by
  intro n
  induction n with
  | zero => intro t; unfold peelLamsH; exact kExtKeep_pure _
  | succ n ih =>
    intro t
    unfold peelLamsH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view _)) (fun _ => ?_)
    split
    · exact ih _
    · exact kExtKeep_pure _

/-- `xSeenH`: the mark writes `xrec` only (`seenPut`). -/
theorem kExtKeep_xSeenH (pe : Handle) : KExtKeep (xSeenH pe) := by
  intro s s' a h
  rw [xSeenH_run] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  unfold seenPut
  split
  · rw [store_xPut]
  · exact ExtTop.refl _

/-- `constInstH`: the nodes of the level instantiation, and reads. -/
theorem kExtKeep_constInstH (fe : EnvV) (h e : Handle) : KExtKeep (constInstH fe h e) := by
  unfold constInstH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view _)) (fun _ => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC _ _)) (fun _ => ?_)
    split
    · exact kExtKeep_instLevelParamsH _ _ _
    · exact kExtKeep_throw _
  · exact kExtKeep_throw _

/-- `atLevelsH`: `constInstH` where the constant cache holds nothing. -/
theorem kExtKeep_atLevelsH (fe : EnvV) (h t : Handle) : KExtKeep (atLevelsH fe h t) := by
  unfold atLevelsH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeConstVal _)) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_constInstH _ _ _

/-- `partsAtH`: the constant cache's put and nodes (`constValH`), those of `constInstH`, and reads. -/
theorem kExtKeep_partsAtH (fe : EnvV) (h : Handle) (na a : Nat) (b f : Handle) : KExtKeep (partsAtH fe h na a b f) := by
  unfold partsAtH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeConstVal _)) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_ite ?_ ?_
    · exact kExtKeep_bind (kExtKeep_constInstH _ _ _) (fun _ => kExtKeep_pure _)
    · refine kExtKeep_bind (kExtKeep_constValH _ (fun _ _ _ => kExtKeep_instLevelParamsH _ _ _) _) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_peelLamsH _ _) (fun _ => ?_)
      split <;> exact kExtKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `projLazyAtH`: the levels put into the wanted part (`atLevelsH`, `partsAtH`), the nodes of `Red.instRevRange`, the mark, the second
visit's `whnf` put, and reads. -/
theorem kExtKeep_projLazyAtH (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe h : Handle) (na : Nat) :
    KExtKeep (projLazyAtH fe eager sn i pe h na) := by
  unfold projLazyAtH
  try simp only []
  repeat' (first
    | kleafB
    | exact kExtKeep_of_stateSame (kStateSame_levelsNilQH _)
    | exact kExtKeep_of_stateSame (kStateSame_probeU _ _ _ _)
    | exact kExtKeep_constValH _ (fun _ _ _ => kExtKeep_instLevelParamsH _ _ _) _
    | exact kExtKeep_of_stateSame (kStateSame_probeConstVal _)
    | exact kExtKeep_atLevelsH _ _ _
    | exact kExtKeep_partsAtH _ _ _ _ _ _
    | exact kExtKeep_peelLamsH _ _
    | exact kExtKeep_reduceProjCoreH _ _ _ _
    | exact kExtKeep_Red_instRevRange _ _ _ _ _
    | exact kExtKeep_xSeenH _
    | exact kExtKeep_putUM _ _ _ _ _
    | refine kExtKeep_ite ?_ ?_
    | refine kExtKeep_bind ?_ (fun _ => ?_)
    | split)

/-- `projLazyH`: the model of `proj_lazy` declares nothing. -/
theorem kExtKeep_projLazyH (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe : Handle) : KExtKeep (projLazyH fe eager sn i pe) := by
  unfold projLazyH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view _)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun _ => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_numArgs _)) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn _)) (fun _ => ?_)
      exact kExtKeep_projLazyAtH fe eager sn i pe _ _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun _ => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_projLazyAtH fe eager sn i pe pe 0
  · exact kExtKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `whnfCoreStepP`: one head-normalization step with the lazy projection first in the full mode. -/
theorem kExtKeep_whnfCoreStepP {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) (h e : Handle) : KExtKeep (whnfCoreStepP fe eager K d cheap h e) := by
  unfold whnfCoreStepP
  try simp only []
  repeat' (first
    | kleafB
    | exact hK.whnf _ _
    | exact hK.whnfCore _ _ _
    | exact kExtKeep_projLazyH _ _ _ _ _
    | exact kExtKeep_whnfStuckH hK _ _ _ _ _
    | exact kExtKeep_whnfAppH hK _ _ _ _ _ _
    | exact kExtKeep_reduceProjCoreH _ _ _ _
    | refine kExtKeep_ite ?_ ?_
    | refine kExtKeep_bind ?_ (fun _ => ?_)
    | split)

set_option maxHeartbeats 1000000 in
/-- `whnfCoreLoopP`: the step iterated on its own budget, with the full mode's memo. -/
theorem kExtKeep_whnfCoreLoopP {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) : ∀ (n : Nat) (pend : List Handle) (e : Handle),
    KExtKeep (whnfCoreLoopP fe eager K d cheap n pend e) := by
  intro n
  induction n with
  | zero => intro pend e; unfold whnfCoreLoopP; exact kExtKeep_throw _
  | succ n ih =>
    intro pend e
    unfold whnfCoreLoopP
    try simp only []
    repeat' (first
      | kleafB
      | exact kExtKeep_storeChainFH _ _ _ _ _ _
      | exact kExtKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)
      | exact kExtKeep_whnfCoreStepP hK _ _ _ _ _ _
      | exact ih _ _
      | refine kExtKeep_ite ?_ ?_
      | refine kExtKeep_bind ?_ (fun _ => ?_)
      | split)

/-- **The `whnfCore` body with the lazy projection declares nothing**, given the knot one level down. -/
theorem kExtKeep_whnfCoreBodyP {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    (cheap : Bool) (d : Nat) (e : Handle) :
    KExtKeep (whnfCoreBodyP fe eager K cheap d e) := by
  unfold whnfCoreBodyP
  exact kExtKeep_whnfCoreLoopP hK fe eager d cheap _ [] e

end ConLecheX86.Hand.Prove.F11.BelowKeep.WhnfCoreP
