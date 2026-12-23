-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.Positivity

namespace ConLecheX86.Prove.F11.Leaf.FamTeleModel

open ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
theorem bind_of {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α} (h : x s = .ok (a, s₁)) :
    (x >>= f) s = f a s₁ := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

/-- The tag of a node view (M4b's `tagOf` on a live node). -/
def tagN : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const
  | .app _ _ => .app | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE
  | .natLit _ | .strLit _ => .lit | .proj _ _ _ => .proj

theorem tagOf_eq {s : σ} {h : Handle} {v : NodeE} (hv : (IndCtx.store s).viewE? h = some v) :
    (tagOf h : AM σ ETag) s = .ok (tagN v, s) := by
  simp only [tagOf, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.bind, Except.pure, hv]
  cases v <;> rfl

theorem tagOf_none {s : σ} {h : Handle} (hv : (IndCtx.store s).viewE? h = none) {t : ETag} {s' : σ} :
    (tagOf h : AM σ ETag) s ≠ .ok (t, s') := by
  simp only [tagOf, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.bind, Except.pure, hv, failDanglingE, fail]
  intro hc; exact nomatch hc

theorem viewBind_eq {s : σ} {h : Handle} :
    (viewBind h : AM σ (Option (Handle × Handle))) s =
      .ok ((match (IndCtx.store s).viewE? h with
        | some (.lam t b) | some (.forallE t b) => some (t, b)
        | _ => none), s) := by
  simp only [viewBind, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.bind, Except.pure]
  cases (IndCtx.store s).viewE? h with
  | none => rfl
  | some v => cases v <;> rfl

theorem viewSort_eq {s : σ} {h u : Handle} (hv : (IndCtx.store s).viewE? h = some (.sort u)) :
    (viewSort h : AM σ (Option Handle)) s = .ok (some u, s) := by
  simp only [viewSort, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.bind, Except.pure, hv]

/-- **A run of `piResult` that answers** moves nothing and answers an expression node. -/
theorem piResult_live : ∀ (fuel : Nat) {h r : Handle} {s s' : σ},
    (piResult fuel h : AM σ Handle) s = .ok (r, s') → s' = s ∧ ∃ v, (IndCtx.store s).viewE? r = some v
  | 0, _, _, _, _, hrun => by
    simp only [piResult, fail] at hrun; exact nomatch hrun
  | fuel + 1, h, r, s, s', hrun => by
    simp only [piResult] at hrun
    obtain ⟨t, s1, h1, h2⟩ := bind_ok hrun
    cases hv : (IndCtx.store s).viewE? h with
    | none => exact absurd h1 (tagOf_none hv)
    | some v =>
      rw [tagOf_eq hv] at h1
      cases h1
      by_cases ht : tagN v = ETag.forallE
      · have hb : (tagN v == ETag.forallE) = true := by rw [ht]; rfl
        rw [if_pos hb] at h2
        obtain ⟨o, s2, h3, h4⟩ := bind_ok h2
        rw [viewBind_eq] at h3
        cases h3
        cases v with
        | forallE ty b =>
          simp only [hv] at h4
          exact piResult_live fuel h4
        | _ => simp [tagN] at ht
      · have hb : ¬ (tagN v == ETag.forallE) = true := by
          intro hc; exact ht (by simpa using hc)
        rw [if_neg hb] at h2
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨rfl, v, hv⟩

end ConLecheX86.Prove.F11.Leaf.FamTeleModel
