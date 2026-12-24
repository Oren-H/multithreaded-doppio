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
    (e : Handle) (args : Array Handle) : ∀ (n i : Nat) (v : Handle), args.size - i ≤ n →
    KDeclKeep (whnfAppH fe eager K d e v args i) := by
  intro n
  induction n with
  | zero =>
    intro i v hn
    unfold whnfAppH
    split
    · rename_i hi; exact absurd hi (by lia)
    · exact kDeclKeep_pure _
  | succ n ih =>
    intro i v hn
    unfold whnfAppH
    try simp only []
    repeat' (first
      | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
      | with_reducible refine kDeclKeep_ite ?_ ?_
      | with_reducible refine kDeclKeep_asks ?_
      | kleaf
      | with_reducible exact kDeclKeep_betaPeelH _ _ _ _
      | with_reducible exact kDeclKeep_Red_mkApp _ _
      | with_reducible exact kDeclKeep_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
      | with_reducible exact ih (i + 1) _ (by lia)
      | split)

theorem kDeclKeep_whnfAppH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (e v : Handle) (args : Array Handle) (i : Nat) :
    KDeclKeep (whnfAppH fe eager K d e v args i) :=
  kDeclKeep_whnfAppF hK fe eager d e args (args.size - i) i v (Nat.le_refl _)

set_option maxHeartbeats 1000000 in
/-- `whnfStuckH`: one ι attempt on a spine whose head is its own head normal form. -/
theorem kDeclKeep_whnfStuckH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (eager : Bool) (d : Nat)
    (h e : Handle) : KDeclKeep (whnfStuckH fe eager K d h e) := by
  unfold whnfStuckH
  try simp only []
  repeat' (first
    | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
    | with_reducible refine kDeclKeep_ite ?_ ?_
    | with_reducible refine kDeclKeep_asks ?_
    | kleaf
    | with_reducible exact kDeclKeep_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
    | split)

end ConLecheX86.Prove.F11.KnotKeepWhnfCore
