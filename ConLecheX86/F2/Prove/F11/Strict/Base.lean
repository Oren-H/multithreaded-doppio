import ConLecheX86.Prove.F11.Strict.Knot
import ConLecheX86.F2.Prove.F11.OpenRun
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Models.Head.OrderLe

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.OpenRun (bind_ok bind_run pure_ok runW_ok runW_run putNameS)
open ConLecheX86.Prove.F11.Strict

namespace ConLecheX86.F2.Prove.F11.Strict

/-! ## Nodes -/

theorem intern2_ctx {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) : st'.ctx = st.ctx := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

theorem interned_ctx {a b : Store} (h : OpenRun.Interned a b) : b.ctx = a.ctx :=
  h (fun a b => b.ctx = a.ctx) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ _ hi => intern2_ctx hi)

/-! ## Loops without a counter: the law is admissible for their fixpoint induction -/

open Lean.Order in
/-- A run of the limit is a run of a member, and the limit runs as the member does from every state. -/
theorem admissible_st {α : Type} (d : Nat) : Lean.Order.admissible (fun m : RM α => St d m) := fun c hc h s s' a hs hr => by
  obtain ⟨f, hf, e⟩ : ∃ f, c f ∧ f s = .ok (a, s') :=
    RM.admissible_run (α := α) (fun σ v σ' => σ = s → v = a → σ' = s' → ∃ f, c f ∧ f s = .ok (a, s')) c hc
      (fun f hf σ v σ' hq e1 e2 e3 => ⟨f, hf, by rw [← e1, ← e2, ← e3]; exact hq⟩) s a s' hr rfl rfl rfl
  obtain ⟨k, r⟩ := h f hf s s' a hs e
  refine ⟨k, fun hl => ?_⟩
  obtain ⟨e2, x⟩ := r hl
  refine ⟨?_, x⟩
  have hle : f (up s) ⊑ (CCPO.csup hc) (up s) := (le_csup hc hf) (up s)
  exact Stop.of_ok_le (by rw [← e2]; exact hle)

theorem admissible_st1 {α A : Type} (d : Nat) : Lean.Order.admissible (fun f : A → RM α => ∀ a, St d (f a)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (m : RM α) => St d m) (fun _ => admissible_st d)

theorem admissible_st2 {α A B : Type} (d : Nat) : Lean.Order.admissible (fun f : A → B → RM α => ∀ a b, St d (f a b)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (g : B → RM α) => ∀ b, St d (g b)) (fun _ => admissible_st1 d)

theorem admissible_st3 {α A B D : Type} (d : Nat) : Lean.Order.admissible (fun f : A → B → D → RM α => ∀ a b c, St d (f a b c)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (g : B → D → RM α) => ∀ b c, St d (g b c)) (fun _ => admissible_st2 d)

theorem admissible_st4 {α A B D E : Type} (d : Nat) : Lean.Order.admissible (fun f : A → B → D → E → RM α => ∀ a b c e, St d (f a b c e)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (g : B → D → E → RM α) => ∀ b c e, St d (g b c e)) (fun _ => admissible_st3 d)

namespace Knot

variable {d : Nat} {α : Type}

theorem st_mkE2 (n : NodeE) : St d (Red.mkEF2 n) := st_runW fun _ _ _ h => intern2_ctx h

/-- A nest closed. -/
theorem st_closeH (k : Nat) (vs : List Handle) (e : Handle) (c : Nat) : St d (closeHF2 k vs e c) := st_runW fun _ _ _ h => interned_ctx (OpenRun.closeW_interned h)

theorem st_openNode (k : Nat) (T : Handle) : St d (OpenRun.openNode k T) := by
  unfold OpenRun.openNode
  refine st_ite (st_bind (st_mkE2 _) fun v₀ => ?_) (st_ite (st_mkE2 _) (st_throw _))
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  unfold nameNodeF2
  exact st_ite (st_pure _) (st_mkE2 _)

/-- **Under an opened binder a run is one deeper**, and behind it the same is open as before. -/
theorem st_withOpen {T : Handle} {body : Handle → RM α} {first : Bool} (hb : ∀ v, St (d + 1) (body v)) : St d (withOpenF2 d T body first) := fun s s' r hs h => by
  obtain ⟨-, hd, v, st, s₁, hi, hn, hr, rfl⟩ := OpenRun.withOpen_run h
  obtain ⟨k1, r1⟩ := hb v (putNameS first d v { s with store := st }) s₁ r hs hr
  have hlen : (padTo st.ctx d ++ [if d < 65536 then v else 0]).length = d + 1 := by
    simp only [padTo, List.length_append, List.length_take, List.length_replicate, List.length_singleton]; lia
  have o1 : Low d s.opened (putNameS first d v { s with store := st }).opened := by
    show Low d s.opened (if d < 65536 then padTo s.opened d ++ [v] else s.opened)
    split
    · exact .padTo _ _ _
    · exact .refl _ _
  have o2 : Low d s.lows (putNameS first d v { s with store := st }).lows := by
    show Low d s.lows (if d < 65536 then padTo s.lows d ++ [if first then v else min v (s.lows[d - 1]?.getD 0)] else s.lows)
    split
    · exact .padTo _ _ _
    · exact .refl _ _
  refine ⟨⟨k1.strict, o1.trans (k1.opened.mono (Nat.le_succ d)), o2.trans (k1.lows.mono (Nat.le_succ d))⟩, fun hl => ⟨?_, rfl⟩⟩
  have e1 := ((st_openNode (d := d) d T) s _ v hs hn).2 hl
  have e2 := r1 (by show (padTo st.ctx d ++ [if d < 65536 then v else 0]).length ≤ d + 1; rw [hlen]; exact Nat.le_refl _)
  exact OpenRun.withOpen_of (s := up s) (s₁ := up { s with store := st }) (s₂ := up s₁) (.inl hl) e1.1 e2.1

/-! ## The knot's kept answers -/

theorem pass_putURaw2 (L : Lim2) (e : Bool) (sl : Slot) (k v : Handle) : Pass (fun s => s.putURaw2 L e sl k v) := by
  cases e <;> cases sl <;> first
    | exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    | exact pass_xPut k _

theorem pass_putU (L : Lim2) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) : Pass (fun s => s.putUF2 L fe e sl k v) :=
  Pass.ite (p := fun s => s.store.resBit k = true) (fun _ => Iff.rfl) (pass_putURaw2 L e sl k v)
    (Pass.ite (p := fun _ => (!fe.ovl.isEmpty && sl.kept e) = true) (fun _ => Iff.rfl) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ Pass.id)

theorem st_putUM (L : Lim2) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) : St d (putUMF2 L fe e sl k v) := by
  unfold putUMF2
  exact st_bind (st_freshH fe k) (fun _ => st_pass (pass_putU L fe e sl k v))

theorem internLH_eq (v : NodeL) : internLHF2 v = Red.runW (·.intern2 (.l v)) := by
  funext s
  unfold internLHF2 Red.runW
  rw [bind_run (show (get : RM RState) s = .ok (s, s) from rfl), bind_run (show (get : RM RState) s = .ok (s, s) from rfl)]
  dsimp only
  cases s.store.intern2 (.l v) <;> rfl

theorem st_internLH (v : NodeL) : St d (internLHF2 v) := by
  rw [internLH_eq]; exact st_runW fun _ _ _ h => intern2_ctx h

theorem st_storeChainFH (L : Lim2) (fe : EnvV) (e c : Bool) (pend pendC : List Handle) (v : Handle) : St d (storeChainFHF2 L fe e c pend pendC v) := by
  unfold storeChainFHF2
  split
  · exact st_pure _
  · exact st_forM (fun k => st_putUM L fe e .whnfCore k v) pend

theorem st_memoU (L : Lim2) (fe : EnvV) (e : Bool) (sl : Slot) {body : Nat → Handle → RM Handle} (hb : ∀ d i, St d (body d i)) (d : Nat) (i : Handle) :
    St d (memoUF2 L fe e sl body d i) := by
  unfold memoUF2
  split
  · refine st_bind (st_probeU fe e sl i) (fun o => ?_)
    split
    · exact st_pure _
    · exact st_bind (hb d i) (fun r => st_bind (st_putUM L fe e sl i r) (fun _ => st_pure _))
  · exact hb d i

theorem st_putWM (L : Lim2) (fe : EnvV) (e : Bool) (c : BitVec 64) (k v : Handle) : St d (putWMF2 L fe e c k v) := by
  unfold putWMF2
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  split
  · exact st_putUM L fe e .whnf k v
  · have h := fun s : RState => pass_xPutW (quietAt fe c k s) k fun x => { x with whnfP := some v }
    exact st_pass ⟨fun s => (h s).up s, fun s => (h s).strict s, fun s => (h s).ctx s, fun s => (h s).opened s, fun s => (h s).lows s⟩

theorem st_memoW (L : Lim2) (fe : EnvV) (e : Bool) {body : Nat → Handle → RM Handle} (hb : ∀ d i, St d (body d i)) (d : Nat) (i : Handle) :
    St d (memoWF2 L fe e body d i) := by
  unfold memoWF2
  refine st_bind (st_probeU fe e .whnf i) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_get_bind (fun _ => rfl) (fun _ => st_bind (hb d i) (fun r => st_bind (st_putWM L fe e _ i r) (fun _ => st_pure _)))

/-- **The knot has the law, at every level and in both towers, given its bodies.** -/
theorem st_knotH (L : Lim2) (fe : EnvV) {B : Bodies} (hB : StBodies B) : ∀ (f : Nat) (e : Bool), StKnot (knotHF2 L fe B f e)
  | 0, _ => stKnot_exhausted
  | f + 1, e => by
    refine ⟨fun c d i => hB.whnfCore e _ (st_knotH L fe hB f e) c d i, fun d i => ?_,
      fun d i => st_memoU L fe e .infer (fun d i => hB.infer e _ (st_knotH L fe hB f e) d i) d i,
      fun d i => st_memoU L fe e .inferIO (fun d i => hB.inferIO e _ (st_knotH L fe hB f e) d i) d i,
      fun d a b => st_memoB fe e (fun d a b => hB.defeq e _ (st_knotH L fe hB f e) d a b) d a b,
      fun d a b => st_memoB fe true (fun d a b => hB.defeq true _ (st_knotH L fe hB f true) d a b) d a b⟩
    refine st_get_bind (fun _ => rfl) (fun _ => ?_)
    split
    · exact st_pure _
    · exact st_memoW L fe e (fun d i => hB.whnf e _ (st_knotH L fe hB f e) d i) d i

end Knot

end ConLecheX86.F2.Prove.F11.Strict
