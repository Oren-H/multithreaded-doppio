import ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
import ConLecheX86.F2.Prove.F11.MovedRun
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.PropPW (kExtKeep_ite)

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Infer ConLecheX86.F2.Prove.F11.ExtKeep.Infer
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

theorem kExtKeep_mqWord {f : HmSt → HmSt} : KExtKeep (modify fun s : RState => { s with hm := f s.hm }) := kExtKeep_modify (fun _ => extTop_of_eq rfl)

theorem kExtKeep_mqSetPlace (p : BitVec 32) : KExtKeep (mqSetPlace p) := kExtKeep_mqWord (f := fun m => { m with w := { m.w with mqPlace := p } })

theorem kExtKeep_mqSetGate (g : BitVec 64) : KExtKeep (mqSetGate g) := kExtKeep_mqWord (f := fun m => { m with w := { m.w with mqGate := g } })

theorem kExtKeep_mqSetCred (c : BitVec 64) : KExtKeep (mqSetCred c) := kExtKeep_mqWord (f := fun m => { m with w := { m.w with mqCred := c } })

theorem kExtKeep_mqShutH : KExtKeep mqShutH := by
  unfold mqShutH
  exact kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => kExtKeep_mqSetGate _)

theorem kExtKeep_mqMoveH (d : Nat) (a b : H) : KExtKeep (mqMoveH d a b) := by
  unfold mqMoveH
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => kExtKeep_ite (kExtKeep_bind (kExtKeep_mqSetPlace _) (fun _ => kExtKeep_pure _)) (kExtKeep_ite (kExtKeep_pure _) ?_))
  refine kExtKeep_bind (kExtKeep_mqSetCred _) (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)
  refine kExtKeep_bind (kExtKeep_mqSetCred _) (fun _ => kExtKeep_ite (kExtKeep_bind kExtKeep_mqShutH (fun _ => kExtKeep_pure _)) (kExtKeep_ite (kExtKeep_pure _) ?_))
  split
  · exact kExtKeep_bind kExtKeep_mqShutH (fun _ => kExtKeep_pure _)
  · exact kExtKeep_ite (kExtKeep_bind kExtKeep_mqShutH (fun _ => kExtKeep_pure _)) (kExtKeep_pure _)

theorem kExtKeep_mqPutH (p : Nat) (x x' e : H) : KExtKeep (mqPutHF2 p x x' e) := by
  unfold mqPutHF2
  exact kExtKeep_bind (kExtKeep_closeHF2 _ _ _ _) (fun _ => kExtKeep_inst1H _ _ _)

theorem kExtKeep_mqSidesH (m : MqAsk) (a b : H) : KExtKeep (mqSidesHF2 m a b) := by
  unfold mqSidesHF2
  exact kExtKeep_bind (kExtKeep_mqPutH _ _ _ _) (fun a' => kExtKeep_bind (kExtKeep_mqPutH _ _ _ _) (fun b' => kExtKeep_pure _))

/-- **A variable set open while a part runs.** -/
theorem kExtKeep_withSet {α : Type} {q : Nat} {x' : H} {c : RM α} (hc : KExtKeep c) : KExtKeep (withSet q x' c) := fun s s' r h => by
  obtain ⟨s₁, h1, rfl⟩ := MovedRun.withSet_run h
  exact (ExtTop.refl s.store).ctx (hc (MovedRun.setAt q x' s) s₁ r h1)

theorem kExtKeep_mqRestH {part : RM Bool} (hp : KExtKeep part) : KExtKeep (mqRestH part) := by
  unfold mqRestH
  exact kExtKeep_bind (kExtKeep_mqSetGate _) (fun _ => kExtKeep_bind hp (fun r => kExtKeep_bind (kExtKeep_mqSetGate _) (fun _ => kExtKeep_pure _)))

theorem kExtKeep_movedH (fe : EnvV) (eager : Bool) (d : Nat) (a b : H) {part : RM Bool} (hp : KExtKeep part) : KExtKeep (movedHF2 fe eager d a b part) := by
  unfold movedHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun s => kExtKeep_ite hp ?_)
  refine kExtKeep_bind (kExtKeep_mqMoveH _ _ _) (fun o => ?_)
  split
  · exact hp
  exact kExtKeep_bind (kExtKeep_withSet (kExtKeep_mqSidesH _ _ _)) (fun n => kExtKeep_memoB _ _ (fun _ _ _ => kExtKeep_mqRestH hp) _ _ _)

end ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
