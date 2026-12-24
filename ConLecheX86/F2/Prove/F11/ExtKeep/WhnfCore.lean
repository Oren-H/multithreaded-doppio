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

namespace ConLecheX86.F2.Prove.F11.ExtKeep.WhnfCore
open_if_ns ConLecheX86.Prove.F11.ExtKeep.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

set_option maxHeartbeats 2000000 in
/-- `whnfAppH`: the spine consumed against the head normal form — a λ head peels, another head tries ι. -/
theorem kExtKeep_whnfAppF {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (e : Handle) (args : Array Handle) : ∀ (n i : Nat) (v : Handle), args.size - i ≤ n →
    KExtKeep (whnfAppHF2 fe eager K d e v args i) := by
  intro n
  induction n with
  | zero =>
    intro i v hn
    unfold whnfAppHF2
    split
    · rename_i hi; exact absurd hi (by lia)
    · exact kExtKeep_pure _
  | succ n ih =>
    intro i v hn
    unfold whnfAppHF2
    try simp only []
    repeat' (first
      | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
      | with_reducible refine kExtKeep_ite ?_ ?_
      | with_reducible refine kExtKeep_asks ?_
      | kleaf2
      | with_reducible exact M3a.kExtKeep_betaPeelH _ _ _ _ _
      | with_reducible exact M3c.kExtKeep_Red_mkApp _ _
      | with_reducible exact Iota.kExtKeep_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
      | with_reducible exact ih (i + 1) _ (by lia)
      | split)

theorem kExtKeep_whnfAppH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (e v : Handle) (args : Array Handle) (i : Nat) :
    KExtKeep (whnfAppHF2 fe eager K d e v args i) :=
  kExtKeep_whnfAppF hK fe eager d e args (args.size - i) i v (Nat.le_refl _)

set_option maxHeartbeats 1000000 in
/-- `whnfStuckH`: one ι attempt on a spine whose head is its own head normal form. -/
theorem kExtKeep_whnfStuckH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (eager : Bool) (d : Nat)
    (h e : Handle) : KExtKeep (whnfStuckHF2 fe eager K d h e) := by
  unfold whnfStuckHF2
  try simp only []
  repeat' (first
    | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
    | with_reducible refine kExtKeep_ite ?_ ?_
    | with_reducible refine kExtKeep_asks ?_
    | kleaf2
    | with_reducible exact Iota.kExtKeep_iotaRecH hK _ _ _ _ _ _ _ _ _ _ _
    | split)

end ConLecheX86.F2.Prove.F11.ExtKeep.WhnfCore
