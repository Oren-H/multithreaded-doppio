import ConLecheX86.F2.Prove.F11.MovedRun
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F11.Strict.LazyBody

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F11.Strict.Defeq

theorem st_mqWord {d : Nat} {f : HmSt → HmSt} : St d (modify fun s : RState => { s with hm := f s.hm }) :=
  st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem st_mqSetPlace {d : Nat} (p : BitVec 32) : St d (mqSetPlace p) := st_mqWord (f := fun m => { m with w := { m.w with mqPlace := p } })

theorem st_mqSetGate {d : Nat} (g : BitVec 64) : St d (mqSetGate g) := st_mqWord (f := fun m => { m with w := { m.w with mqGate := g } })

theorem st_mqSetCred {d : Nat} (c : BitVec 64) : St d (mqSetCred c) := st_mqWord (f := fun m => { m with w := { m.w with mqCred := c } })

theorem st_mqShutH {d : Nat} : St d mqShutH := by
  unfold mqShutH
  exact st_get_bind (fun _ => rfl) (fun s => st_mqSetGate _)

theorem st_mqMoveH (d : Nat) (a b : H) : St d (mqMoveH d a b) := by
  unfold mqMoveH
  refine st_get_bind (fun _ => rfl) (fun s => st_ite (st_bind (st_mqSetPlace _) (fun _ => st_pure _)) (st_ite (st_pure _) ?_))
  refine st_bind (st_mqSetCred _) (fun _ => st_ite (st_pure _) ?_)
  refine st_bind (st_mqSetCred _) (fun _ => st_ite (st_bind st_mqShutH (fun _ => st_pure _)) (st_ite (st_pure _) ?_))
  split
  · exact st_bind st_mqShutH (fun _ => st_pure _)
  · exact st_ite (st_bind st_mqShutH (fun _ => st_pure _)) (st_pure _)

theorem st_mqPutH {d : Nat} (p : Nat) (x x' e : H) : St d (mqPutHF2 p x x' e) := by
  unfold mqPutHF2
  exact st_bind (st_closeH _ _ _ _) (fun _ => Infer.st_inst1H _ _ _)

theorem st_mqSidesH {d : Nat} (m : MqAsk) (a b : H) : St d (mqSidesHF2 m a b) := by
  unfold mqSidesHF2
  exact st_bind (st_mqPutH _ _ _ _) (fun a' => st_bind (st_mqPutH _ _ _ _) (fun b' => st_pure _))

/-- **A variable set open while a part runs**: the places open are as many as before. -/
theorem st_withSet {α : Type} {d q : Nat} {x' : H} {c : RM α} (hc : St d c) : St d (withSet q x' c) := fun s s' r hs h => by
  obtain ⟨s₁, h1, rfl⟩ := MovedRun.withSet_run h
  obtain ⟨k1, r1⟩ := hc (MovedRun.setAt q x' s) s₁ r (show (MovedRun.setAt q x' s).strict = false from hs) h1
  refine ⟨⟨k1.strict, k1.opened, k1.lows⟩, fun hl => ⟨?_, rfl⟩⟩
  have e := (r1 (by show (s.store.ctx.set q x').length ≤ d; rw [List.length_set]; exact hl)).1
  exact MovedRun.withSet_of (s := up s) (s₁ := up s₁) e

theorem st_mqRestH {d : Nat} {part : RM Bool} (hp : St d part) : St d (mqRestH part) := by
  unfold mqRestH
  exact st_bind (st_mqSetGate _) (fun _ => st_bind hp (fun r => st_bind (st_mqSetGate _) (fun _ => st_pure _)))

/-- The pair's memo around a part at one depth. -/
theorem st_memoB_at {d : Nat} (fe : EnvV) (e : Bool) {part : RM Bool} (hp : St d part) (a b : Handle) : St d (memoB fe e (fun _ _ _ => part) d a b) := by
  unfold memoB
  split
  · exact st_pure _
  · refine st_bind (st_probeB fe e a b) (fun o => ?_)
    split
    · exact st_pure _
    · refine st_get_bind (fun _ => rfl) (fun s => ?_)
      exact st_bind hp (fun r => st_ite (st_bind (st_pass (pass_putWay e false (a, b) r)) (fun _ => st_pure _)) (st_bind (st_putBM fe e a b r) (fun _ => st_pure _)))

theorem st_movedH (fe : EnvV) (eager : Bool) (d : Nat) (a b : H) {part : RM Bool} (hp : St d part) : St d (movedHF2 fe eager d a b part) := by
  unfold movedHF2
  refine st_get_bind (fun _ => rfl) (fun s => st_ite hp ?_)
  refine st_bind (st_mqMoveH _ _ _) (fun o => ?_)
  split
  · exact hp
  exact st_bind (st_withSet (st_mqSidesH _ _ _)) (fun n => st_memoB_at _ _ (st_mqRestH hp) _ _)

end ConLecheX86.F2.Prove.F11.Strict.Defeq
