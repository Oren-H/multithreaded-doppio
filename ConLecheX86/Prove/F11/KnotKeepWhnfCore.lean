import ConLecheX86.Prove.F11.KnotKeepIota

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

namespace ConLecheX86.Prove.F11.KnotKeepWhnfCore

set_option maxHeartbeats 2000000 in
/-- `whnfAppH`: the spine consumed against the head normal form — a λ head peels, another head tries ι. -/
theorem kDeclKeep_whnfAppF {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (args : Array Handle) : ∀ (n i : Nat) (v : Handle), args.size - i ≤ n →
    KDeclKeep (whnfAppH fe eager K d v args i) := by
  intro n
  induction n with
  | zero =>
    intro i v hn
    unfold whnfAppH
    split
    · rename_i hi; exact absurd hi (by omega)
    · exact kDeclKeep_pure _
  | succ n ih =>
    intro i v hn
    unfold whnfAppH
    try simp only []
    repeat' (first
      | kleaf
      | exact kDeclKeep_betaPeelH _ _ _ _
      | exact kDeclKeep_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
      | exact ih (i + 1) _ (by omega)
      | refine kDeclKeep_ite ?_ ?_
      | refine kDeclKeep_bind ?_ (fun _ => ?_)
      | split)

theorem kDeclKeep_whnfAppH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (v : Handle) (args : Array Handle) (i : Nat) :
    KDeclKeep (whnfAppH fe eager K d v args i) :=
  kDeclKeep_whnfAppF hK fe eager d args (args.size - i) i v (Nat.le_refl _)

set_option maxHeartbeats 1000000 in
/-- `whnfStuckH`: one ι attempt on a spine whose head is its own head normal form. -/
theorem kDeclKeep_whnfStuckH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (h e : Handle) : KDeclKeep (whnfStuckH fe eager K d h e) := by
  unfold whnfStuckH
  try simp only []
  repeat' (first
    | kleaf
    | exact kDeclKeep_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
    | refine kDeclKeep_ite ?_ ?_
    | refine kDeclKeep_bind ?_ (fun _ => ?_)
    | split)

set_option maxHeartbeats 1000000 in
/-- `whnfCoreStepH`: one head-normalization step (β by bulk peeling, ι, projection, ζ). -/
theorem kDeclKeep_whnfCoreStepH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) (h e : Handle) : KDeclKeep (whnfCoreStepH fe eager K d cheap h e) := by
  unfold whnfCoreStepH
  try simp only []
  repeat' (first
    | kleaf
    | exact hK.whnf _ _
    | exact hK.whnfCore _ _ _
    | exact kDeclKeep_whnfStuckH hK _ _ _ _ _
    | exact kDeclKeep_whnfAppH hK _ _ _ _ _ _
    | exact kDeclKeep_reduceProjCoreH _ _ _ _
    | refine kDeclKeep_ite ?_ ?_
    | refine kDeclKeep_bind ?_ (fun _ => ?_)
    | split)

set_option maxHeartbeats 1000000 in
/-- `whnfCoreLoopH`: the step iterated on its own budget, with the full mode's memo. -/
theorem kDeclKeep_whnfCoreLoopH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (cheap : Bool) : ∀ (n : Nat) (pend : List Handle) (e : Handle),
    KDeclKeep (whnfCoreLoopH fe eager K d cheap n pend e) := by
  intro n
  induction n with
  | zero => intro pend e; unfold whnfCoreLoopH; exact kDeclKeep_throw _
  | succ n ih =>
    intro pend e
    unfold whnfCoreLoopH
    try simp only []
    repeat' (first
      | kleaf
      | exact kDeclKeep_storeChainFH _ _ _ _ _ _
      | exact kDeclKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)
      | exact kDeclKeep_whnfCoreStepH hK _ _ _ _ _ _
      | exact ih _ _
      | refine kDeclKeep_ite ?_ ?_
      | refine kDeclKeep_bind ?_ (fun _ => ?_)
      | split)

/-- **The M3a `whnfCore` body declares nothing**, given the knot one level down. -/
theorem kDeclKeep_whnfCoreBodyH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool)
    (cheap : Bool) (d : Nat) (e : Handle) :
    KDeclKeep (whnfCoreBodyH fe eager K cheap d e) := by
  unfold whnfCoreBodyH
  exact kDeclKeep_whnfCoreLoopH hK fe eager d cheap _ [] e

end ConLecheX86.Prove.F11.KnotKeepWhnfCore
