import ConLecheX86.F2.Compose.Values.LazyBodyKeepsF2
import ConLecheX86.F2.Prove.F11.MovedRun
import ConLecheX86.F2.Flush.Below.OpenKeep2
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepPropPW
open ConLecheX86.Prove.F11.KnotKeepDefeq

namespace ConLecheX86.F2.Compose.Values.HeadKeepsF2

theorem kDeclKeep_mqWord {f : HmSt → HmSt} : KDeclKeep (modify fun s : RState => { s with hm := f s.hm }) := kDeclKeep_modify (fun _ => rfl)

theorem kDeclKeep_mqSetPlace (p : BitVec 32) : KDeclKeep (mqSetPlace p) := kDeclKeep_mqWord (f := fun m => { m with w := { m.w with mqPlace := p } })

theorem kDeclKeep_mqSetGate (g : BitVec 64) : KDeclKeep (mqSetGate g) := kDeclKeep_mqWord (f := fun m => { m with w := { m.w with mqGate := g } })

theorem kDeclKeep_mqSetCred (c : BitVec 64) : KDeclKeep (mqSetCred c) := kDeclKeep_mqWord (f := fun m => { m with w := { m.w with mqCred := c } })

theorem kDeclKeep_mqShutH : KDeclKeep mqShutH := by
  unfold mqShutH
  exact kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => kDeclKeep_mqSetGate _)

theorem kDeclKeep_mqMoveH (d : Nat) (a b : H) : KDeclKeep (mqMoveH d a b) := by
  unfold mqMoveH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => kDeclKeep_ite (kDeclKeep_bind (kDeclKeep_mqSetPlace _) (fun _ => kDeclKeep_pure _)) (kDeclKeep_ite (kDeclKeep_pure _) ?_))
  refine kDeclKeep_bind (kDeclKeep_mqSetCred _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_)
  refine kDeclKeep_bind (kDeclKeep_mqSetCred _) (fun _ => kDeclKeep_ite (kDeclKeep_bind kDeclKeep_mqShutH (fun _ => kDeclKeep_pure _)) (kDeclKeep_ite (kDeclKeep_pure _) ?_))
  split
  · exact kDeclKeep_bind kDeclKeep_mqShutH (fun _ => kDeclKeep_pure _)
  · exact kDeclKeep_ite (kDeclKeep_bind kDeclKeep_mqShutH (fun _ => kDeclKeep_pure _)) (kDeclKeep_pure _)

theorem kDeclKeep_mqPutH (p : Nat) (x x' e : H) : KDeclKeep (mqPutHF2 p x x' e) := by
  unfold mqPutHF2
  exact kDeclKeep_bind (ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot.kDeclKeep_closeHF2 _ _ _ _) (fun _ => kDeclKeep_inst1HF2 _ _ _)

theorem kDeclKeep_mqSidesH (m : MqAsk) (a b : H) : KDeclKeep (mqSidesHF2 m a b) := by
  unfold mqSidesHF2
  exact kDeclKeep_bind (kDeclKeep_mqPutH _ _ _ _) (fun a' => kDeclKeep_bind (kDeclKeep_mqPutH _ _ _ _) (fun b' => kDeclKeep_pure _))

/-- **A variable set open while a part runs.** -/
theorem kDeclKeep_withSet {α : Type} {q : Nat} {x' : H} {c : RM α} (hc : KDeclKeep c) : KDeclKeep (withSet q x' c) := fun s s' r h => by
  obtain ⟨s₁, h1, rfl⟩ := ConLecheX86.F2.Prove.F11.MovedRun.withSet_run h
  have h2 := hc (ConLecheX86.F2.Prove.F11.MovedRun.setAt q x' s) s₁ r h1
  simp only [Prod.mk.injEq] at h2 ⊢
  exact ⟨h2.1, h2.2.1, h2.2.2.1, rfl⟩

theorem kDeclKeep_mqRestH {part : RM Bool} (hp : KDeclKeep part) : KDeclKeep (mqRestH part) := by
  unfold mqRestH
  exact kDeclKeep_bind (kDeclKeep_mqSetGate _) (fun _ => kDeclKeep_bind hp (fun r => kDeclKeep_bind (kDeclKeep_mqSetGate _) (fun _ => kDeclKeep_pure _)))

theorem kDeclKeep_movedH (fe : EnvV) (eager : Bool) (d : Nat) (a b : H) {part : RM Bool} (hp : KDeclKeep part) : KDeclKeep (movedHF2 fe eager d a b part) := by
  unfold movedHF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => kDeclKeep_ite hp ?_)
  refine kDeclKeep_bind (kDeclKeep_mqMoveH _ _ _) (fun o => ?_)
  split
  · exact hp
  exact kDeclKeep_bind (kDeclKeep_withSet (kDeclKeep_mqSidesH _ _ _)) (fun n => kDeclKeep_memoB _ _ (fun _ _ _ => kDeclKeep_mqRestH hp) _ _ _)

end ConLecheX86.F2.Compose.Values.HeadKeepsF2
