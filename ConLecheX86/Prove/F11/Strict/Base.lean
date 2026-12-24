import ConLecheX86.Prove.F11.OpenRun
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.M3a.IotaRead
import ConLecheX86.M3a.Asks

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.OpenRun

namespace ConLecheX86.Prove.F11.Strict

/-- The state with the flag up. -/
def up (s : RState) : RState := { s with strict := true }

/-- The first `d` places of `l` stand in `l'`: the same words, and none is gone. -/
def Low (d : Nat) (l l' : List Nat) : Prop := ∀ p : Nat, p < d → l'[p]?.getD 0 = l[p]?.getD 0 ∧ (p < l.length → p < l'.length)

theorem Low.refl (d : Nat) (l : List Nat) : Low d l l := fun _ _ => ⟨rfl, id⟩

theorem Low.trans {d : Nat} {a b c : List Nat} (h1 : Low d a b) (h2 : Low d b c) : Low d a c := fun p hp =>
  ⟨(h2 p hp).1.trans (h1 p hp).1, fun h => (h2 p hp).2 ((h1 p hp).2 h)⟩

theorem Low.mono {d e : Nat} {a b : List Nat} (h : Low e a b) (hd : d ≤ e) : Low d a b := fun p hp => h p (Nat.lt_of_lt_of_le hp hd)

/-- A place that exists is the same place. -/
theorem Low.get {d p v : Nat} {l l' : List Nat} (h : Low d l l') (hp : p < d) (hv : l[p]? = some v) : l'[p]? = some v := by
  obtain ⟨h1, h2⟩ := h p hp
  have hl := h2 (List.getElem?_eq_some_iff.mp hv).1
  rw [hv, List.getElem?_eq_getElem hl] at h1
  rw [List.getElem?_eq_getElem hl]
  exact congrArg some h1

/-- The list cut at `d`, filled up to it, and one more. -/
theorem Low.padTo (d : Nat) (l : List Nat) (v : Nat) : Low d l (ConLecheX86.Model.padTo l d ++ [v]) := fun p hp => by
  have hlen : (ConLecheX86.Model.padTo l d).length = d := by
    simp only [ConLecheX86.Model.padTo, List.length_append, List.length_take, List.length_replicate]; lia
  refine ⟨?_, fun _ => by rw [List.length_append, hlen]; lia⟩
  rw [List.getElem?_append_left (by rw [hlen]; exact hp)]
  unfold ConLecheX86.Model.padTo
  by_cases h : p < l.length
  · rw [List.getElem?_append_left (by simp only [List.length_take]; lia), List.getElem?_take_of_lt hp]
  · rw [List.getElem?_append_right (by simp only [List.length_take]; lia), List.getElem?_eq_none (by lia : l.length ≤ p), List.getElem?_replicate]
    split <;> rfl

/-- What a run at the depth `d` leaves as it is, the flag down. -/
structure Kept (d : Nat) (s s' : RState) : Prop where
  strict : s'.strict = false
  opened : Low d s.opened s'.opened
  lows : Low d s.lows s'.lows

theorem Kept.refl {d : Nat} {s : RState} (h : s.strict = false) : Kept d s s := ⟨h, .refl _ _, .refl _ _⟩

theorem Kept.trans {d : Nat} {a b c : RState} (h1 : Kept d a b) (h2 : Kept d b c) : Kept d a c := ⟨h2.strict, h1.opened.trans h2.opened, h1.lows.trans h2.lows⟩

/-- **The law of a run at the depth `d`.** -/
def St (d : Nat) {α : Type} (c : RM α) : Prop :=
  ∀ (s s' : RState) (a : α), s.strict = false → c s = .ok (a, s') →
    Kept d s s' ∧ (s.store.ctx.length ≤ d → c (up s) = .ok (a, up s') ∧ s'.store.ctx = s.store.ctx)

section Rules
variable {d : Nat} {α β : Type}

/-- **What a run leaves below its depth.** -/
theorem St.kept {c : RM α} (h : St d c) {s s' : RState} {a : α} (hs : s.strict = false) (hr : c s = .ok (a, s')) : Kept d s s' := (h s s' a hs hr).1

/-- A law at a depth is one at every smaller depth. -/
theorem St.mono {e : Nat} {c : RM α} (h : St e c) (hd : d ≤ e) : St d c := fun s s' a hs hr =>
  have k := h s s' a hs hr
  ⟨⟨k.1.strict, k.1.opened.mono hd, k.1.lows.mono hd⟩, fun hl => k.2 (Nat.le_trans hl hd)⟩

theorem st_pure (a : α) : St d (pure a : RM α) := fun s s' b hs h => by
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨.refl hs, fun _ => ⟨rfl, rfl⟩⟩

theorem st_throw (e : Stop) : St d (throw e : RM α) := fun _ _ _ _ h => nomatch h

theorem st_bind {c : RM α} {f : α → RM β} (hc : St d c) (hf : ∀ a, St d (f a)) : St d (c >>= f) := fun s s' b hs h => by
  obtain ⟨a, s₁, h1, h2⟩ := bind_ok h
  obtain ⟨k1, r1⟩ := hc s s₁ a hs h1
  obtain ⟨k2, r2⟩ := hf a s₁ s' b k1.strict h2
  refine ⟨k1.trans k2, fun hl => ?_⟩
  obtain ⟨e1, x1⟩ := r1 hl
  obtain ⟨e2, x2⟩ := r2 (by rw [x1]; exact hl)
  exact ⟨by rw [bind_run e1]; exact e2, x2.trans x1⟩

theorem st_ite {p : Prop} [Decidable p] {x y : RM α} (hx : St d x) (hy : St d y) : St d (if p then x else y) := by
  split
  · exact hx
  · exact hy

/-- The state read, by a function that does not ask for the flag. -/
theorem st_get_bind {f : RState → RM β} (hu : ∀ s, f (up s) = f s) (hf : ∀ s, St d (f s)) : St d ((get : RM RState) >>= f) := fun s s' b hs h => by
  obtain ⟨k, r⟩ := hf s s s' b hs h
  refine ⟨k, fun hl => ⟨?_, (r hl).2⟩⟩
  show f (up s) (up s) = _
  rw [hu]; exact (r hl).1

theorem st_get_pure {g : RState → α} (hu : ∀ s, g (up s) = g s) : St d (do pure (g (← get)) : RM α) :=
  st_get_bind (f := fun s => pure (g s)) (fun s => by rw [hu]) (fun _ => st_pure _)

/-- A write beside the flag, the context and the two lists. -/
theorem st_modify {f : RState → RState} (hu : ∀ s, f (up s) = up (f s)) (h1 : ∀ s, (f s).strict = s.strict) (h2 : ∀ s, (f s).store.ctx = s.store.ctx)
    (h3 : ∀ s, (f s).opened = s.opened) (h4 : ∀ s, (f s).lows = s.lows) : St d (modify f : RM Unit) := fun s s' b hs h => by
  have he : (((), f s) : Unit × RState) = (b, s') := Except.ok.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  refine ⟨⟨(h1 s).trans hs, by rw [h3]; exact .refl _ _, by rw [h4]; exact .refl _ _⟩, fun _ => ⟨?_, h2 s⟩⟩
  show Except.ok ((), f (up s)) = _
  rw [hu]

theorem st_asks {m : RM α} (h : St d m) : St d (asks m) :=
  st_bind (st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun _ => h)

theorem st_asksIf {b : Bool} {m : RM α} (h : St d m) : St d (asksIf b m) := by
  cases b
  · exact h
  · exact st_asks h

theorem st_askGot {m : RM (Option α)} (h : St d m) : St d (askGot m) := by
  unfold askGot
  refine st_bind h (fun o => ?_)
  split
  · exact st_asks (st_pure _)
  · exact st_pure _

/-- A step on the store alone. -/
theorem st_runW {f : Store → Option (α × Store)} (hf : ∀ st a st', f st = some (a, st') → st'.ctx = st.ctx) : St d (Red.runW f) := fun s s' a hs h => by
  obtain ⟨st, h1, rfl⟩ := runW_ok h
  exact ⟨⟨hs, .refl _ _, .refl _ _⟩, fun _ => ⟨runW_run (s := up s) h1, hf _ _ _ h1⟩⟩

theorem st_readS (f : Store → Option α) : St d (Red.readS f) := by
  unfold Red.readS
  refine st_get_bind (fun _ => rfl) (fun s => ?_)
  split
  · exact st_pure _
  · exact st_throw _

/-! ## Nodes, openings, closings -/

/-- The guard of a fabricated constructor. -/
theorem st_fabGuardD (k : Nat) (fab major : Handle) : St d (Red.fabGuardD k fab major) := by
  unfold Red.fabGuardD
  refine st_ite (st_throw _) (st_bind (st_readS _) fun _ => ?_)
  unfold Red.decE
  exact st_bind (st_readS _) fun _ => st_bind (st_readS _) fun _ => st_pure _

end Rules

end ConLecheX86.Prove.F11.Strict
