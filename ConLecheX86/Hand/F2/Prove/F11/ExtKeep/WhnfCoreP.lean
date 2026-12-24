import ConLecheX86.F2.Prove.F11.ExtKeep.WhnfCore
import ConLecheX86.Prove.F11.ExtKeep.Iota
import ConLecheX86.F2.Prove.F11.ExtKeep.Iota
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
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Model2.U5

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

namespace ConLecheX86.Hand.F2.Prove.F11.ExtKeep.WhnfCoreP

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

theorem kExtKeep_xSeenH (pe : Handle) : KExtKeep (xSeenH pe) := by
  intro s s' a h
  rw [xSeenH_run] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  unfold seenPut
  split
  · rw [store_xPut]
  · exact ExtTop.refl _

theorem kExtKeep_askSeenH (pe : Handle) : KExtKeep (askSeenH pe) := by
  unfold askSeenH
  exact kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_bind (kExtKeep_xSeenH pe) (fun _ => kExtKeep_ite (kExtKeep_asks (kExtKeep_pure _)) (kExtKeep_pure _)))

/-- `constInstHF2`: the nodes of the level instantiation, and reads. -/
theorem kExtKeep_constInstH (fe : EnvV) (h e : Handle) : KExtKeep (constInstHF2 fe h e) := by
  unfold constInstHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view _)) (fun _ => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC _ _)) (fun _ => ?_)
    split
    · exact ConLecheX86.F2.Prove.F11.ExtKeep.PropPW.kExtKeep_instLevelParamsH _ _ _
    · exact kExtKeep_throw _
  · exact kExtKeep_throw _

/-- `atLevelsHF2`: `constInstHF2` where the constant cache holds nothing. -/
theorem kExtKeep_atLevelsH (fe : EnvV) (h t : Handle) : KExtKeep (atLevelsHF2 fe h t) := by
  unfold atLevelsHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeConstVal _)) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_asks (kExtKeep_constInstH _ _ _)

/-- `partsAtHF2`: the constant cache's put and nodes (`constValHF2`), those of `constInstHF2`, and reads. -/
theorem kExtKeep_partsAtH (fe : EnvV) (h : Handle) (na a : Nat) (b f : Handle) : KExtKeep (partsAtHF2 fe h na a b f) := by
  unfold partsAtHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeConstVal _)) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_ite ?_ ?_
    · exact kExtKeep_bind (kExtKeep_asks (kExtKeep_constInstH _ _ _)) (fun _ => kExtKeep_pure _)
    · refine kExtKeep_bind (kExtKeep_asks (ConLecheX86.F2.Prove.F11.ExtKeep.M3c.kExtKeep_constValH _
        (fun _ _ _ => ConLecheX86.F2.Prove.F11.ExtKeep.PropPW.kExtKeep_instLevelParamsH _ _ _) _)) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_peelLamsH _ _) (fun _ => ?_)
      split <;> exact kExtKeep_pure _

set_option maxHeartbeats 2000000 in
/-- `projLazyAtHF2`: the levels put into the wanted part (`atLevelsHF2`, `partsAtHF2`), the nodes of `Red.instRevRangeF2`, the mark, the
second visit's `whnf` put (`putUMF2`), and reads. -/
theorem kExtKeep_projLazyAtH (L : Lim2) (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe h : Handle) (na : Nat) :
    KExtKeep (projLazyAtHF2 L fe eager sn i pe h na) := by
  unfold projLazyAtHF2
  try simp only []
  repeat' (first
    | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
    | with_reducible refine kExtKeep_ite ?_ ?_
    | with_reducible refine kExtKeep_asks ?_
    | with_reducible kleaf2
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_levelsNilQH _)
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_probeU _ _ _ _)
    | with_reducible
        exact ConLecheX86.F2.Prove.F11.ExtKeep.M3c.kExtKeep_constValH _
          (fun _ _ _ => ConLecheX86.F2.Prove.F11.ExtKeep.PropPW.kExtKeep_instLevelParamsH _ _ _) _
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_probeConstVal _)
    | with_reducible exact kExtKeep_atLevelsH _ _ _
    | with_reducible exact kExtKeep_partsAtH _ _ _ _ _ _
    | with_reducible exact kExtKeep_peelLamsH _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_reduceProjCoreH _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_askRangeH _ _ _ _
    | with_reducible exact kExtKeep_askSeenH _
    | with_reducible exact ConLecheX86.F2.Prove.F11.ExtKeep.Knot.kExtKeep_putUM _ _ _ _ _ _
    | split)

/-- `projLazyHF2`: the second form of the model of `proj_lazy` declares nothing. -/
theorem kExtKeep_projLazyH (L : Lim2) (fe : EnvV) (eager : Bool)
    (sn : Handle) (i : Nat) (pe : Handle) : KExtKeep (projLazyHF2 L fe eager sn i pe) := by
  unfold projLazyHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view _)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun _ => ?_)
    split
    · exact kExtKeep_pure _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_numArgs _)) (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn _)) (fun _ => ?_)
      exact kExtKeep_projLazyAtH L fe eager sn i pe _ _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun _ => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_projLazyAtH L fe eager sn i pe pe 0
  · exact kExtKeep_pure _

set_option maxHeartbeats 1000000 in
/-- `whnfCoreStepPF2`: one head-normalization step with the lazy projection first in the full mode. -/
theorem kExtKeep_whnfCoreStepP {K : KnotH} (hK : KnotKeepsX K) (L : Lim2) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) (h e : Handle) : KExtKeep (whnfCoreStepPF2 L fe eager K d cheap h e) := by
  unfold whnfCoreStepPF2
  try simp only []
  repeat' (first
    | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
    | with_reducible refine kExtKeep_ite ?_ ?_
    | with_reducible refine kExtKeep_asks ?_
    | with_reducible kleaf2
    | with_reducible exact hK.whnf _ _
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_Red_isStuckHead _)
    | with_reducible exact hK.whnfCore _ _ _
    | with_reducible exact kExtKeep_projLazyH _ _ _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.ExtKeep.WhnfCore.kExtKeep_whnfStuckH hK _ _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.ExtKeep.WhnfCore.kExtKeep_whnfAppH hK _ _ _ _ _ _ _
    | with_reducible exact ConLecheX86.F2.Prove.F11.ExtKeep.M3a.kExtKeep_reduceProjCoreH _ _ _ _
    | split)

set_option maxHeartbeats 1000000 in
/-- `whnfCoreLoopPF2`: the step iterated on its own budget, with the full mode's memo. -/
theorem kExtKeep_whnfCoreLoopP {K : KnotH} (hK : KnotKeepsX K) (L : Lim2) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) : ∀ (n : Nat) (pend : List Handle) (e : Handle),
    KExtKeep (whnfCoreLoopPF2 L fe eager K d cheap n pend e) := by
  intro n
  induction n with
  | zero => intro pend e; rw [whnfCoreLoopPF2]; exact kExtKeep_throw _
  | succ n ih =>
    intro pend e
    rw [whnfCoreLoopPF2]
    try simp only []
    repeat' (first
      | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
      | with_reducible refine kExtKeep_ite ?_ ?_
      | with_reducible refine kExtKeep_asks ?_
      | with_reducible kleaf2
      | with_reducible exact Knot.kExtKeep_storeChainFH _ _ _ _ _ _ _
      | with_reducible exact kExtKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)
      | with_reducible exact kExtKeep_whnfCoreStepP hK _ _ _ _ _ _ _
      | with_reducible exact ih _ _
      | split)

/-- **The second form of the `whnfCore` body with the lazy projection declares nothing**, given the knot one level
down. -/
theorem kExtKeep_whnfCoreBodyP {K : KnotH} (hK : KnotKeepsX K) (L : Lim2) (fe : EnvV) (eager : Bool)
    (cheap : Bool) (d : Nat) (e : Handle) :
    KExtKeep (whnfCoreBodyPF2 L fe eager K cheap d e) := by
  unfold whnfCoreBodyPF2
  exact kExtKeep_whnfCoreLoopP hK L fe eager d cheap _ [] e

end ConLecheX86.Hand.F2.Prove.F11.ExtKeep.WhnfCoreP
