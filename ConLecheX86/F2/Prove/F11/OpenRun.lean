import ConLecheX86.Prove.F11.OpenRun
import ConLecheX86.F2.Model2.Copy1

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F11.OpenRun
open ConLecheX86.Prove.F11.OpenRun (bind_ok bind_run pure_ok runW_ok runW_run putNameS)

/-- **`b` comes from `a` by interning**: every relation that holds for no step, for one interned node and for two steps one behind the other. -/
def Interned (a b : Store) : Prop :=
  ∀ R : Store → Store → Prop, (∀ s, R s s) → (∀ s t u, R s t → R t u → R s u) → (∀ s n h t, s.internE2 n = some (h, t) → R s t) → R a b

theorem Interned.refl (a : Store) : Interned a a := fun _ hr _ _ => hr a

theorem Interned.trans {a b c : Store} (h1 : Interned a b) (h2 : Interned b c) : Interned a c := fun R hr ht hi => ht _ _ _ (h1 R hr ht hi) (h2 R hr ht hi)

theorem Interned.one {a b : Store} {n : NodeE} {h : Handle} (e : a.internE2 n = some (h, b)) : Interned a b := fun _ _ _ hi => hi _ _ _ _ e

/-! ## The opening -/

/-- The variable alone: at most two nodes. -/
noncomputable def openNode (d : Nat) (T : Handle) : RM Handle := do
  if d < 65536 then
    let v₀ ← Red.mkEF2 (.fvar nameBase T)
    let s ← get
    nameNodeF2 T v₀ (nameCount s.store s.opened d T)
  else if d < 2 ^ 29 then Red.mkEF2 (.fvar d T)
  else throw .exhausted

theorem nameNode_ok {T v₀ : Handle} {r : Nat} {s s' : RState} {v : Handle} (h : nameNodeF2 T v₀ r s = .ok (v, s')) :
    ∃ st, Interned s.store st ∧ s' = { s with store := st } := by
  unfold nameNodeF2 at h
  split at h
  · obtain ⟨-, rfl⟩ := pure_ok h
    exact ⟨_, .refl _, rfl⟩
  · obtain ⟨st, h1, rfl⟩ := runW_ok h
    exact ⟨st, .one h1, rfl⟩

theorem openNode_ok {d : Nat} {T : Handle} {s s' : RState} {v : Handle} (h : openNode d T s = .ok (v, s')) :
    d < 2 ^ 29 ∧ ∃ st, Interned s.store st ∧ s' = { s with store := st } := by
  unfold openNode at h
  split at h
  · obtain ⟨v₀, s₁, h1, h⟩ := bind_ok h
    obtain ⟨st₁, hi, rfl⟩ := runW_ok h1
    replace h : nameNodeF2 T v₀ (nameCount st₁ s.opened d T) { s with store := st₁ } = .ok (v, s') := h
    obtain ⟨st₂, hj, rfl⟩ := nameNode_ok h
    exact ⟨by omega, st₂, (Interned.one hi).trans hj, rfl⟩
  · split at h
    · obtain ⟨st, hi, rfl⟩ := runW_ok h
      exact ⟨by assumption, st, .one hi, rfl⟩
    · exact nomatch h

/-- **An opening is its variable, then the lists.** -/
theorem openH_eq (d : Nat) (T : Handle) (first : Bool) (s : RState) :
    openHF2 d T first s = (openNode d T s).map fun p => (p.1, putNameS first d p.1 p.2) := by
  unfold openHF2 openNode
  split
  · cases h1 : Red.mkEF2 (.fvar nameBase T) s with
    | error e => rw [show ∀ (β : Type) (f : Handle → RM β), (Red.mkEF2 (.fvar nameBase T) >>= f) s = .error e from fun β f => by
        show (Red.mkEF2 (.fvar nameBase T) s) >>= (fun p => f p.1 p.2) = _
        rw [h1]; rfl, show ∀ (β : Type) (f : Handle → RM β), (Red.mkEF2 (.fvar nameBase T) >>= f) s = .error e from fun β f => by
        show (Red.mkEF2 (.fvar nameBase T) s) >>= (fun p => f p.1 p.2) = _
        rw [h1]; rfl]; rfl
    | ok p =>
      rw [bind_run h1, bind_run h1]
      show (nameNodeF2 T p.1 (nameCount p.2.store p.2.opened d T) >>= fun v => putName first d v >>= fun _ => pure v) p.2 = _
      show _ = (nameNodeF2 T p.1 (nameCount p.2.store p.2.opened d T) p.2).map _
      cases h2 : nameNodeF2 T p.1 (nameCount p.2.store p.2.opened d T) p.2 with
      | error e =>
        show (nameNodeF2 T p.1 (nameCount p.2.store p.2.opened d T) p.2) >>= (fun q => (putName first d q.1 >>= fun _ => pure q.1) q.2) = _
        rw [h2]; rfl
      | ok q =>
        rw [bind_run h2]
        show Except.ok (q.1, _) = Except.ok (q.1, _)
        simp only [putNameS, *, ite_true]
  · split
    · cases h1 : Red.mkEF2 (.fvar d T) s with
      | error e =>
        show (Red.mkEF2 (.fvar d T) s) >>= (fun q => (putHole d >>= fun _ => pure q.1) q.2) = _
        rw [h1]; rfl
      | ok p =>
        rw [bind_run h1]
        show Except.ok (p.1, _) = Except.ok (p.1, _)
        simp only [putNameS, *, ite_false]
    · rfl

theorem openH_run {d : Nat} {T : Handle} {first : Bool} {s s' : RState} {v : Handle} (h : openHF2 d T first s = .ok (v, s')) :
    d < 2 ^ 29 ∧ ∃ st, Interned s.store st ∧ openNode d T s = .ok (v, { s with store := st }) ∧ s' = putNameS first d v { s with store := st } := by
  rw [openH_eq] at h
  cases h1 : openNode d T s with
  | error e => rw [h1] at h; exact nomatch h
  | ok p =>
    obtain ⟨w, s₁⟩ := p
    rw [h1] at h
    obtain ⟨hd, st, hi, rfl⟩ := openNode_ok h1
    have he : (w, putNameS first d w { s with store := st }) = (v, s') := Except.ok.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hd, st, hi, rfl, rfl⟩

/-- **A run under an opened binder, taken apart.** -/
theorem withOpen_run {α : Type} {d : Nat} {T : Handle} {body : Handle → RM α} {first : Bool} {s s' : RState} {r : α}
    (h : withOpenF2 d T body first s = .ok (r, s')) :
    (s.store.ctx.length ≤ d ∨ s.strict = false) ∧ d < 2 ^ 29 ∧ ∃ v st s₁, Interned s.store st ∧ openNode d T s = .ok (v, { s with store := st }) ∧
      body v (putNameS first d v { s with store := st }) = .ok (r, s₁) ∧ s' = { s₁ with store := s₁.store.withCtx s.store.ctx } := by
  change (if s.store.ctx.length ≤ d ∨ s.strict = false then (do let v ← openHF2 d T first; let r ← body v; setCtx s.store.ctx; pure r : RM α)
    else throw Stop.exhausted) s = _ at h
  split at h
  · rename_i hc
    obtain ⟨v, s₂, h1, h⟩ := bind_ok h
    obtain ⟨hd, st, hi, hn, rfl⟩ := openH_run h1
    obtain ⟨r', s₃, h2, h⟩ := bind_ok h
    obtain ⟨u, s₄, h3, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have he : (((), { s₃ with store := s₃.store.withCtx s.store.ctx }) : Unit × RState) = (u, s') := Except.ok.inj h3
    exact ⟨hc, hd, v, st, s₃, hi, hn, h2, (congrArg Prod.snd he).symm⟩
  · exact nomatch h

/-- The same run put together again. -/
theorem withOpen_of {α : Type} {d : Nat} {T : Handle} {body : Handle → RM α} {first : Bool} {s s₁ s₂ : RState} {r : α} {v : Handle}
    (hc : s.store.ctx.length ≤ d ∨ s.strict = false) (hn : openNode d T s = .ok (v, s₁)) (hb : body v (putNameS first d v s₁) = .ok (r, s₂)) :
    withOpenF2 d T body first s = .ok (r, { s₂ with store := s₂.store.withCtx s.store.ctx }) := by
  unfold withOpenF2
  rw [bind_run (show (get : RM RState) s = .ok (s, s) from rfl), ite_eq_left hc,
    bind_run (show openHF2 d T first s = .ok (v, putNameS first d v s₁) by rw [openH_eq, hn]; rfl), bind_run hb]
  rfl

/-! ## The closing -/

theorem clEnter_interned (d : Nat) (vs : List Handle) : ∀ (h c : Nat) (st : Store) (r : Handle) (st' : Store), clEnterF2 d vs h c st = some (r, st') → Interned st st' := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro c st r st' hg
  rw [clEnterF2] at hg
  split at hg
  · cases hg; exact .refl _
  rw [clGoF2] at hg
  have two : ∀ {n : NodeE} {a b : Store} {q : Handle}, Interned st a → a.internE2 n = some (q, b) → Interned st b := fun h1 h2 => h1.trans (.one h2)
  split at hg
  · exact nomatch hg
  · split at hg
    · split at hg
      · exact .one hg
      · cases hg; exact .refl _
    · split at hg
      · exact .one hg
      · cases hg; exact .refl _
  · cases hg; exact .refl _
  · cases hg; exact .refl _
  · cases hg; exact .refl _
  · cases hg; exact .refl _
  · cases hg; exact .refl _
  · split at hg
    · split at hg
      · rename_i hf ha
        split at hg
        · exact nomatch hg
        · rename_i e1
          split at hg
          · exact nomatch hg
          · rename_i e2
            exact two ((ih _ hf _ _ _ _ e1).trans (ih _ ha _ _ _ _ e2)) hg
      · exact nomatch hg
    · exact nomatch hg
  · split at hg
    · split at hg
      · rename_i hf ha
        split at hg
        · split at hg
          · exact nomatch hg
          · rename_i e1
            split at hg
            · exact nomatch hg
            · rename_i e2
              exact two ((ih _ hf _ _ _ _ e1).trans (ih _ ha _ _ _ _ e2)) hg
        · exact nomatch hg
      · exact nomatch hg
    · exact nomatch hg
  · split at hg
    · split at hg
      · rename_i hf ha
        split at hg
        · split at hg
          · exact nomatch hg
          · rename_i e1
            split at hg
            · exact nomatch hg
            · rename_i e2
              exact two ((ih _ hf _ _ _ _ e1).trans (ih _ ha _ _ _ _ e2)) hg
        · exact nomatch hg
      · exact nomatch hg
    · exact nomatch hg
  · split at hg
    · split at hg
      · split at hg
        · rename_i hf ha hb
          split at hg
          · split at hg
            · exact nomatch hg
            · rename_i e1
              split at hg
              · exact nomatch hg
              · rename_i e2
                split at hg
                · exact nomatch hg
                · rename_i e3
                  exact two (((ih _ hf _ _ _ _ e1).trans (ih _ ha _ _ _ _ e2)).trans (ih _ hb _ _ _ _ e3)) hg
          · exact nomatch hg
        · exact nomatch hg
      · exact nomatch hg
    · exact nomatch hg
  · split at hg
    · rename_i hf
      split at hg
      · exact nomatch hg
      · rename_i e1
        exact two (ih _ hf _ _ _ _ e1) hg
    · exact nomatch hg

/-- **A nest closed changes the store by interning alone.** -/
theorem closeW_interned {d : Nat} {vs : List Handle} {e r : Handle} {c : Nat} {st st' : Store} (h : closeWF2 d vs e c st = some (r, st')) : Interned st st' := by
  unfold closeWF2 at h
  split at h
  · cases h; exact .refl _
  · exact clEnter_interned d vs e c st r st' h

end ConLecheX86.F2.Prove.F11.OpenRun
