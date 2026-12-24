import ConLecheX86.Prove.F11.BelowKeep.Iota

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

namespace ConLecheX86.Prove.F11.BelowKeep.WhnfCore

set_option maxHeartbeats 2000000 in
/-- `whnfAppH`: the spine consumed against the head normal form — a λ head peels, another head tries ι. -/
theorem kExtKeep_whnfAppF {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (e : Handle) (args : Array Handle) : ∀ (n i : Nat) (v : Handle), args.size - i ≤ n →
    KExtKeep (whnfAppH fe eager K d e v args i) := by
  intro n
  induction n with
  | zero =>
    intro i v hn
    unfold whnfAppH
    split
    · rename_i hi; exact absurd hi (by lia)
    · exact kExtKeep_pure _
  | succ n ih =>
    intro i v hn
    unfold whnfAppH
    try simp only []
    repeat' (first
      | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
      | with_reducible refine kExtKeep_ite ?_ ?_
      | with_reducible refine kExtKeep_asks ?_
      | kleafB
      | with_reducible exact kExtKeep_betaPeelH _ _ _ _
      | with_reducible exact kExtKeep_Red_mkApp _ _
      | with_reducible exact kExtKeep_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
      | with_reducible exact ih (i + 1) _ (by lia)
      | split)

theorem kExtKeep_whnfAppH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (e v : Handle) (args : Array Handle) (i : Nat) :
    KExtKeep (whnfAppH fe eager K d e v args i) :=
  kExtKeep_whnfAppF hK fe eager d e args (args.size - i) i v (Nat.le_refl _)

set_option maxHeartbeats 1000000 in
/-- `whnfStuckH`: one ι attempt on a spine whose head is its own head normal form. -/
theorem kExtKeep_whnfStuckH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (h e : Handle) : KExtKeep (whnfStuckH fe eager K d h e) := by
  unfold whnfStuckH
  try simp only []
  repeat' (first
    | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
    | with_reducible refine kExtKeep_ite ?_ ?_
    | with_reducible refine kExtKeep_asks ?_
    | kleafB
    | with_reducible exact kExtKeep_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
    | split)

set_option maxHeartbeats 1000000 in
/-- `whnfCoreStepH`: one head-normalization step (β by bulk peeling, ι, projection, ζ). -/
theorem kExtKeep_whnfCoreStepH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) (h e : Handle) : KExtKeep (whnfCoreStepH fe eager K d cheap h e) := by
  unfold whnfCoreStepH
  try simp only []
  repeat' (first
    | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
    | with_reducible refine kExtKeep_ite ?_ ?_
    | with_reducible refine kExtKeep_asks ?_
    | kleafB
    | with_reducible exact hK.whnf _ _
    | with_reducible exact hK.whnfCore _ _ _
    | with_reducible exact kExtKeep_whnfStuckH hK _ _ _ _ _
    | with_reducible exact kExtKeep_whnfAppH hK _ _ _ _ _ _ _
    | with_reducible exact kExtKeep_reduceProjCoreH _ _ _ _
    | unfold Red.isStuckHead
    | split)

set_option maxHeartbeats 1000000 in
/-- `whnfCoreLoopH`: the step iterated on its own budget, with the full mode's memo. -/
theorem kExtKeep_whnfCoreLoopH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) : ∀ (n : Nat) (pend : List Handle) (e : Handle),
    KExtKeep (whnfCoreLoopH fe eager K d cheap n pend e) := by
  intro n
  induction n with
  | zero => intro pend e; unfold whnfCoreLoopH; exact kExtKeep_throw _
  | succ n ih =>
    intro pend e
    unfold whnfCoreLoopH
    try simp only []
    repeat' (first
      | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
      | with_reducible refine kExtKeep_ite ?_ ?_
      | with_reducible refine kExtKeep_asks ?_
      | kleafB
      | with_reducible exact kExtKeep_storeChainFH _ _ _ _ _ _
      | with_reducible exact kExtKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)
      | with_reducible exact kExtKeep_whnfCoreStepH hK _ _ _ _ _ _
      | with_reducible exact ih _ _
      | split)

/-- **The M3a `whnfCore` body declares nothing**, given the knot one level down. -/
theorem kExtKeep_whnfCoreBodyH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool)
    (cheap : Bool) (d : Nat) (e : Handle) :
    KExtKeep (whnfCoreBodyH fe eager K cheap d e) := by
  unfold whnfCoreBodyH
  exact kExtKeep_whnfCoreLoopH hK fe eager d cheap _ [] e

end ConLecheX86.Prove.F11.BelowKeep.WhnfCore
