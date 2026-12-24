import ConLecheX86.Prove.F11.KnotKeepWhnfCore
import ConLecheX86.Hand.Model.ProjLazy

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

namespace ConLecheX86.Hand.Prove.F11.KnotKeepWhnfCoreP

/-- `peelLamsH`: reads only. -/
theorem kDeclKeep_peelLamsH : ∀ (n : Nat) (t : Handle), KDeclKeep (peelLamsH n t) := by
  intro n
  induction n with
  | zero => intro t; unfold peelLamsH; exact kDeclKeep_pure _
  | succ n ih =>
    intro t
    unfold peelLamsH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view _)) (fun _ => ?_)
    split
    · exact ih _
    · exact kDeclKeep_pure _

/-- `xSeenH`: the mark writes `xrec` only (`seenPut`). -/
theorem kDeclKeep_xSeenH (pe : Handle) : KDeclKeep (xSeenH pe) := by
  intro s s' a h
  rw [xSeenH_run] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  unfold seenPut
  split
  · rw [store_xPut]
  · exact DeclFlags.refl' _

theorem kDeclKeep_askRangeH (t : Handle) (args : Array Handle) (s i : Nat) : KDeclKeep (askRangeH t args s i) :=
  kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_asksIf (kDeclKeep_Red_instRevRange _ _ _ _ _))

theorem kDeclKeep_askSeenH (pe : Handle) : KDeclKeep (askSeenH pe) := by
  unfold askSeenH
  exact kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_bind (kDeclKeep_xSeenH pe) (fun _ => kDeclKeep_ite (kDeclKeep_asks (kDeclKeep_pure _)) (kDeclKeep_pure _)))

/-- `constInstH`: the nodes of the level instantiation, and reads. -/
theorem kDeclKeep_constInstH (fe : EnvV) (h e : Handle) : KDeclKeep (constInstH fe h e) := by
  unfold constInstH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view _)) (fun _ => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC _ _)) (fun _ => ?_)
    split
    · exact kDeclKeep_instLevelParamsH _ _ _
    · exact kDeclKeep_throw _
  · exact kDeclKeep_throw _

/-- `atLevelsH`: `constInstH` where the constant cache holds nothing. -/
theorem kDeclKeep_atLevelsH (fe : EnvV) (h t : Handle) : KDeclKeep (atLevelsH fe h t) := by
  unfold atLevelsH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeConstVal _)) (fun _ => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_asks (kDeclKeep_constInstH _ _ _)

/-- `partsAtH`: the constant cache's put and nodes (`constValH`), those of `constInstH`, and reads. -/
theorem kDeclKeep_partsAtH (fe : EnvV) (h : Handle) (na a : Nat) (b f : Handle) : KDeclKeep (partsAtH fe h na a b f) := by
  unfold partsAtH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeConstVal _)) (fun _ => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_ite ?_ ?_
    · exact kDeclKeep_bind (kDeclKeep_asks (kDeclKeep_constInstH _ _ _)) (fun _ => kDeclKeep_pure _)
    · refine kDeclKeep_bind (kDeclKeep_asks (kDeclKeep_constValH _ (fun _ _ _ => kDeclKeep_instLevelParamsH _ _ _) _)) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_peelLamsH _ _) (fun _ => ?_)
      split <;> exact kDeclKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `projLazyAtH`: the levels put into the wanted part (`atLevelsH`, `partsAtH`), the nodes of `Red.instRevRange`, the mark, the second
visit's `whnf` put, and reads. -/
theorem kDeclKeep_projLazyAtH (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe h : Handle) (na : Nat) :
    KDeclKeep (projLazyAtH fe eager sn i pe h na) := by
  unfold projLazyAtH
  try simp only []
  repeat' (first
    | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
    | with_reducible refine kDeclKeep_ite ?_ ?_
    | with_reducible refine kDeclKeep_asks ?_
    | with_reducible kleaf
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_probeU _ _ _ _)
    | with_reducible exact kDeclKeep_constValH _ (fun _ _ _ => kDeclKeep_instLevelParamsH _ _ _) _
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_probeConstVal _)
    | with_reducible exact kDeclKeep_atLevelsH _ _ _
    | with_reducible exact kDeclKeep_partsAtH _ _ _ _ _ _
    | with_reducible exact kDeclKeep_peelLamsH _ _
    | with_reducible exact kDeclKeep_reduceProjCoreH _ _ _ _
    | with_reducible exact kDeclKeep_askRangeH _ _ _ _
    | with_reducible exact kDeclKeep_askSeenH _
    | with_reducible exact kDeclKeep_putUM _ _ _ _ _
    | split)

/-- `projLazyH`: the model of `proj_lazy` declares nothing. -/
theorem kDeclKeep_projLazyH (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe : Handle) : KDeclKeep (projLazyH fe eager sn i pe) := by
  unfold projLazyH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view _)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun _ => ?_)
    split
    · exact kDeclKeep_pure _
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_numArgs _)) (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn _)) (fun _ => ?_)
      exact kDeclKeep_projLazyAtH fe eager sn i pe _ _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun _ => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_projLazyAtH fe eager sn i pe pe 0
  · exact kDeclKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `whnfCoreStepP`: one head-normalization step with the lazy projection first in the full mode. -/
theorem kDeclKeep_whnfCoreStepP {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) (h e : Handle) : KDeclKeep (whnfCoreStepP fe eager K d cheap h e) := by
  unfold whnfCoreStepP
  try simp only []
  repeat' (first
    | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
    | with_reducible refine kDeclKeep_ite ?_ ?_
    | with_reducible refine kDeclKeep_asks ?_
    | with_reducible kleaf
    | with_reducible exact hK.whnf _ _
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_Red_isStuckHead _)
    | with_reducible exact hK.whnfCore _ _ _
    | with_reducible exact kDeclKeep_projLazyH _ _ _ _ _
    | with_reducible exact kDeclKeep_whnfStuckH hK _ _ _ _ _
    | with_reducible exact kDeclKeep_whnfAppH hK _ _ _ _ _ _ _
    | with_reducible exact kDeclKeep_reduceProjCoreH _ _ _ _
    | split)

set_option maxHeartbeats 1000000 in
/-- `whnfCoreLoopP`: the step iterated on its own budget, with the full mode's memo. -/
theorem kDeclKeep_whnfCoreLoopP {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) : ∀ (n : Nat) (pend : List Handle) (e : Handle),
    KDeclKeep (whnfCoreLoopP fe eager K d cheap n pend e) := by
  intro n
  induction n with
  | zero => intro pend e; unfold whnfCoreLoopP; exact kDeclKeep_throw _
  | succ n ih =>
    intro pend e
    unfold whnfCoreLoopP
    try simp only []
    repeat' (first
      | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
      | with_reducible refine kDeclKeep_ite ?_ ?_
      | with_reducible refine kDeclKeep_asks ?_
      | with_reducible kleaf
      | with_reducible exact kDeclKeep_storeChainFH _ _ _ _ _ _
      | with_reducible exact kDeclKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)
      | with_reducible exact kDeclKeep_whnfCoreStepP hK _ _ _ _ _ _
      | with_reducible exact ih _ _
      | split)

/-- **The `whnfCore` body with the lazy projection declares nothing**, given the knot one level down. -/
theorem kDeclKeep_whnfCoreBodyP {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool)
    (cheap : Bool) (d : Nat) (e : Handle) :
    KDeclKeep (whnfCoreBodyP fe eager K cheap d e) := by
  unfold whnfCoreBodyP
  exact kDeclKeep_whnfCoreLoopP hK fe eager d cheap _ [] e

end ConLecheX86.Hand.Prove.F11.KnotKeepWhnfCoreP
