-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M3a.OpenH
import ConLecheX86.M3a.CloseH

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.Prove.F11.OpenRun

/-- **`b` comes from `a` by interning**: every relation that holds for no step, for one interned node and for two steps one behind the other. -/
def Interned (a b : Store) : Prop :=
  ∀ R : Store → Store → Prop, (∀ s, R s s) → (∀ s t u, R s t → R t u → R s u) → (∀ s n h t, s.internE n = some (h, t) → R s t) → R a b

theorem Interned.refl (a : Store) : Interned a a := fun _ hr _ _ => hr a

theorem Interned.trans {a b c : Store} (h1 : Interned a b) (h2 : Interned b c) : Interned a c := fun R hr ht hi => ht _ _ _ (h1 R hr ht hi) (h2 R hr ht hi)

theorem Interned.one {a b : Store} {n : NodeE} {h : Handle} (e : a.internE n = some (h, b)) : Interned a b := fun _ _ _ hi => hi _ _ _ _ e

/-! ## Runs of the small steps -/

theorem bind_ok {α β : Type} {x : RM α} {f : α → RM β} {s s' : RState} {b : β} (h : (x >>= f) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => intro h; exact ⟨p.1, p.2, rfl, h⟩

theorem bind_run {α β : Type} {x : RM α} {f : α → RM β} {s s₁ : RState} {a : α} (h : x s = .ok (a, s₁)) : (x >>= f) s = f a s₁ := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

theorem pure_ok {α : Type} {a b : α} {s s' : RState} (h : (pure a : RM α) s = .ok (b, s')) : b = a ∧ s' = s := by
  have he : ((a, s) : α × RState) = (b, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- A step on the store alone. -/
theorem runW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {a : α} (h : Red.runW f s = .ok (a, s')) :
    ∃ st, f s.store = some (a, st) ∧ s' = { s with store := st } := by
  change (match f s.store with | some (a, st') => (do set { s with store := st' }; pure a : RM α) | none => throw Stop.exhausted) s = _ at h
  cases hf : f s.store with
  | none => rw [hf] at h; exact nomatch h
  | some p =>
    rw [hf] at h
    obtain ⟨u, s₂, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have he : (((), { s with store := p.2 }) : Unit × RState) = (u, s') := Except.ok.inj h1
    exact ⟨p.2, rfl, (congrArg Prod.snd he).symm⟩

theorem runW_run {α : Type} {f : Store → Option (α × Store)} {s : RState} {a : α} {st : Store} (h : f s.store = some (a, st)) :
    Red.runW f s = .ok (a, { s with store := st }) := by
  show (match f s.store with | some (a, st') => (do set { s with store := st' }; pure a : RM α) | none => throw Stop.exhausted) s = _
  rw [h]; rfl

/-! ## The opening -/

/-- The variable alone: at most two nodes. -/
def openNode (d : Nat) (T : Handle) : RM Handle := do
  if d < 65536 then
    let v₀ ← Red.mkE (.fvar nameBase T)
    let s ← get
    nameNode T v₀ (nameCount s.store s.opened d T)
  else if d < 2 ^ 29 then Red.mkE (.fvar d T)
  else throw .exhausted

/-- The state behind the opening of `v` at the depth `d`: from the depth 65,536 on no name is given and the place is a hole. -/
def putNameS (first : Bool) (d : Nat) (v : Handle) (s : RState) : RState :=
  { s with store := s.store.withCtx (padTo s.store.ctx d ++ [if d < 65536 then v else 0]), opened := if d < 65536 then padTo s.opened d ++ [v] else s.opened,
           lows := if d < 65536 then padTo s.lows d ++ [if first then v else min v (s.lows[d - 1]?.getD 0)] else s.lows,
           hm := if d < 65536 then { s.hm with w := { s.hm.w with mqPlace := s.store.mqPlaceAt s.opened s.hm.w.mqPlace d v } } else s.hm }

theorem nameNode_ok {T v₀ : Handle} {r : Nat} {s s' : RState} {v : Handle} (h : nameNode T v₀ r s = .ok (v, s')) :
    ∃ st, Interned s.store st ∧ s' = { s with store := st } := by
  unfold nameNode at h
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
    replace h : nameNode T v₀ (nameCount st₁ s.opened d T) { s with store := st₁ } = .ok (v, s') := h
    obtain ⟨st₂, hj, rfl⟩ := nameNode_ok h
    exact ⟨by omega, st₂, (Interned.one hi).trans hj, rfl⟩
  · split at h
    · obtain ⟨st, hi, rfl⟩ := runW_ok h
      exact ⟨by assumption, st, .one hi, rfl⟩
    · exact nomatch h

/-- **An opening is its variable, then the lists.** -/
theorem openH_eq (d : Nat) (T : Handle) (first : Bool) (s : RState) :
    openH d T first s = (openNode d T s).map fun p => (p.1, putNameS first d p.1 p.2) := by
  unfold openH openNode
  split
  · cases h1 : Red.mkE (.fvar nameBase T) s with
    | error e => rw [show ∀ (β : Type) (f : Handle → RM β), (Red.mkE (.fvar nameBase T) >>= f) s = .error e from fun β f => by
        show (Red.mkE (.fvar nameBase T) s) >>= (fun p => f p.1 p.2) = _
        rw [h1]; rfl, show ∀ (β : Type) (f : Handle → RM β), (Red.mkE (.fvar nameBase T) >>= f) s = .error e from fun β f => by
        show (Red.mkE (.fvar nameBase T) s) >>= (fun p => f p.1 p.2) = _
        rw [h1]; rfl]; rfl
    | ok p =>
      rw [bind_run h1, bind_run h1]
      show (nameNode T p.1 (nameCount p.2.store p.2.opened d T) >>= fun v => putName first d v >>= fun _ => pure v) p.2 = _
      show _ = (nameNode T p.1 (nameCount p.2.store p.2.opened d T) p.2).map _
      cases h2 : nameNode T p.1 (nameCount p.2.store p.2.opened d T) p.2 with
      | error e =>
        show (nameNode T p.1 (nameCount p.2.store p.2.opened d T) p.2) >>= (fun q => (putName first d q.1 >>= fun _ => pure q.1) q.2) = _
        rw [h2]; rfl
      | ok q =>
        rw [bind_run h2]
        show Except.ok (q.1, _) = Except.ok (q.1, _)
        simp only [putNameS, *, ite_true]
  · split
    · cases h1 : Red.mkE (.fvar d T) s with
      | error e =>
        show (Red.mkE (.fvar d T) s) >>= (fun q => (putHole d >>= fun _ => pure q.1) q.2) = _
        rw [h1]; rfl
      | ok p =>
        rw [bind_run h1]
        show Except.ok (p.1, _) = Except.ok (p.1, _)
        simp only [putNameS, *, ite_false]
    · rfl

theorem openH_run {d : Nat} {T : Handle} {first : Bool} {s s' : RState} {v : Handle} (h : openH d T first s = .ok (v, s')) :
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
    (h : withOpen d T body first s = .ok (r, s')) :
    (s.store.ctx.length ≤ d ∨ s.strict = false) ∧ d < 2 ^ 29 ∧ ∃ v st s₁, Interned s.store st ∧ openNode d T s = .ok (v, { s with store := st }) ∧
      body v (putNameS first d v { s with store := st }) = .ok (r, s₁) ∧ s' = { s₁ with store := s₁.store.withCtx s.store.ctx } := by
  change (if s.store.ctx.length ≤ d ∨ s.strict = false then (do let v ← openH d T first; let r ← body v; setCtx s.store.ctx; pure r : RM α)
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

/-! ## The closing -/

theorem clEnter_interned (d : Nat) (vs : List Handle) : ∀ (h c : Nat) (st : Store) (r : Handle) (st' : Store), clEnter d vs h c st = some (r, st') → Interned st st' := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro c st r st' hg
  rw [clEnter] at hg
  split at hg
  · cases hg; exact .refl _
  rw [clGo] at hg
  have two : ∀ {n : NodeE} {a b : Store} {q : Handle}, Interned st a → a.internE n = some (q, b) → Interned st b := fun h1 h2 => h1.trans (.one h2)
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
theorem closeW_interned {d : Nat} {vs : List Handle} {e r : Handle} {c : Nat} {st st' : Store} (h : closeW d vs e c st = some (r, st')) : Interned st st' := by
  unfold closeW at h
  split at h
  · cases h; exact .refl _
  · exact clEnter_interned d vs e c st r st' h

end ConLecheX86.Prove.F11.OpenRun
