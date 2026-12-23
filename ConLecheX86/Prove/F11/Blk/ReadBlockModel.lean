-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.Blk.ReadBlockC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 (lo32 hi32)

namespace ConLecheX86.Prove.F11.Blk.RbCut

/-! ## E1: the block's records -/

section E1

variable {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH}

namespace RbmAux

open F1.Decl (ciKind MemberAt MembersAt membersWords ciWords)

end RbmAux

open RbmAux

end E1

/-! ## The flags -/

namespace RbmAux

end RbmAux

namespace RbmAux

section Rd

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ}
    {b : β} (h : (x >>= f) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
theorem bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α}
    (h : x s = .ok (a, s₁)) : (x >>= f) s = f a s₁ := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

omit [IndCtx σ] in
theorem bind_err {α β : Type} {x : AM σ α} {f : α → AM σ β} {s : σ} {e : Exit}
    (h : x s = .error e) : (x >>= f) s = .error e := by
  have e' : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e', h]; rfl

omit [IndCtx σ] in
theorem pure_ok {α : Type} {a b : α} {s s' : σ}
    (h : (Pure.pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- The tag a node view gives (`tagOf`'s answer). -/
def tagV : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_eq (h : Handle) (s : σ) :
    (Ind.tagOf h : AM σ ETag) s = (match (IndCtx.store s).viewE? h with
      | some v => (Pure.pure (tagV v) : AM σ ETag)
      | none => failDanglingE) s := by
  show (match (IndCtx.store s).viewE? h with
    | some (.bvar _) => Pure.pure .bvar
    | some (.fvar _ _) => Pure.pure .fvar
    | some (.sort _) => Pure.pure .sort
    | some (.const _ _) => Pure.pure .const
    | some (.app _ _) => Pure.pure .app
    | some (.lam _ _) => Pure.pure .lam
    | some (.forallE _ _) => Pure.pure .forallE
    | some (.letE _ _ _) => Pure.pure .letE
    | some (.natLit _) | some (.strLit _) => Pure.pure .lit
    | some (.proj _ _ _) => Pure.pure .proj
    | none => failDanglingE : AM σ ETag) s = _
  rcases (IndCtx.store s).viewE? h with _ | v
  · rfl
  · cases v <;> rfl

/-- `tagOf` answers on a live node, the state kept; on an extension of the store it answers the same. -/
theorem tagOf_fwd {h : Handle} {s s' s₁ : σ} {t : ETag} (hx : (IndCtx.store s).Ext (IndCtx.store s'))
    (ht : (Ind.tagOf h : AM σ ETag) s = .ok (t, s₁)) :
    ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = tagV v ∧ s₁ = s ∧
      (Ind.tagOf h : AM σ ETag) s' = .ok (t, s') := by
  rw [tagOf_eq] at ht
  rcases hv : (IndCtx.store s).viewE? h with _ | v
  · rw [hv] at ht; exact nomatch ht
  · rw [hv] at ht
    obtain ⟨rfl, rfl⟩ := pure_ok ht
    refine ⟨v, rfl, rfl, rfl, ?_⟩
    rw [tagOf_eq, hx.viewE? hv]; rfl

theorem viewApp_run' {h f a : Handle} {s : σ} (hv : (IndCtx.store s).viewE? h = some (.app f a)) :
    (viewApp h : AM σ (Option (Handle × Handle))) s = .ok (some (f, a), s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.app f a) => Pure.pure (some (f, a)) | _ => Pure.pure none : AM σ _) s = _
  rw [hv]; rfl

theorem viewBind_run' {h d b : Handle} {s : σ} (hv : (IndCtx.store s).viewE? h = some (.forallE d b)) :
    (viewBind h : AM σ (Option (Handle × Handle))) s = .ok (some (d, b), s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.lam t b) | some (.forallE t b) => Pure.pure (some (t, b))
    | _ => Pure.pure none : AM σ _) s = _
  rw [hv]; rfl

theorem getAppFn_succ' (fuel : Nat) (h : Handle) :
    (getAppFn (fuel + 1) h : AM σ Handle) = (Ind.tagOf h >>= fun t => if t == ETag.app then
      (viewApp h >>= fun o => match o with
        | none => failDanglingE
        | some (f, _) => getAppFn fuel f) else Pure.pure h) := rfl

/-- **`getAppFn` reads only**: a run that succeeds keeps the state, and on an extension of the store it answers the
same. -/
theorem getAppFn_fwd : ∀ (fuel : Nat) {h r : Handle} {s s' s₁ : σ},
    (IndCtx.store s).Ext (IndCtx.store s') → (getAppFn fuel h : AM σ Handle) s = .ok (r, s₁) →
    s₁ = s ∧ (getAppFn fuel h : AM σ Handle) s' = .ok (r, s')
  | 0, _, _, _, _, _, _, hr => nomatch hr
  | fuel + 1, h, r, s, s', s₁, hx, hr => by
    rw [getAppFn_succ'] at hr ⊢
    obtain ⟨t, s₂, ht, hk⟩ := bind_ok hr
    obtain ⟨v, hv, rfl, rfl, ht'⟩ := tagOf_fwd hx ht
    rw [bind_run ht']
    by_cases hap : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := hap
      simp only [tagV, beq_self_eq_true, ite_true] at hk ⊢
      rw [bind_run (viewApp_run' hv)] at hk
      rw [bind_run (viewApp_run' (hx.viewE? hv))]
      dsimp only at hk ⊢
      exact getAppFn_fwd fuel hx hk
    · have hne : (tagV v == ETag.app) = false := by
        cases v <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hap
      simp only [hne, Bool.false_eq_true, ite_false] at hk ⊢
      obtain ⟨rfl, rfl⟩ := pure_ok hk
      exact ⟨rfl, rfl⟩

theorem stripPis_succ' (k : Nat) (h : Handle) :
    (stripPis (k + 1) h : AM σ (Option (List Handle × Handle))) = (Ind.tagOf h >>= fun t =>
      if t == ETag.forallE then
        (viewBind h >>= fun o => match o with
          | none => failDanglingE
          | some (ty, b) => stripPis k b >>= fun r => match r with
            | some p => Pure.pure (some (ty :: p.1, p.2))
            | none => Pure.pure none)
      else Pure.pure none) := rfl

/-- **`stripPis` reads only**. -/
theorem stripPis_fwd : ∀ (k : Nat) {h : Handle} {r : Option (List Handle × Handle)} {s s' s₁ : σ},
    (IndCtx.store s).Ext (IndCtx.store s') → (stripPis k h : AM σ _) s = .ok (r, s₁) →
    s₁ = s ∧ (stripPis k h : AM σ _) s' = .ok (r, s')
  | 0, _, _, _, _, _, _, hr => by
    obtain ⟨rfl, rfl⟩ := pure_ok hr
    exact ⟨rfl, rfl⟩
  | k + 1, h, r, s, s', s₁, hx, hr => by
    rw [stripPis_succ'] at hr ⊢
    obtain ⟨t, s₂, ht, hk⟩ := bind_ok hr
    obtain ⟨v, hv, rfl, rfl, ht'⟩ := tagOf_fwd hx ht
    rw [bind_run ht']
    by_cases hpi : ∃ d b, v = .forallE d b
    · obtain ⟨d, b, rfl⟩ := hpi
      simp only [tagV, beq_self_eq_true, ite_true] at hk ⊢
      rw [bind_run (viewBind_run' hv)] at hk
      rw [bind_run (viewBind_run' (hx.viewE? hv))]
      dsimp only at hk ⊢
      obtain ⟨r₂, s₃, hr₂, hk₂⟩ := bind_ok hk
      obtain ⟨rfl, hr₂'⟩ := stripPis_fwd k hx hr₂
      rw [bind_run hr₂']
      rcases r₂ with _ | p
      · obtain ⟨rfl, rfl⟩ := pure_ok hk₂; exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := pure_ok hk₂; exact ⟨rfl, rfl⟩
    · have hne : (tagV v == ETag.forallE) = false := by
        cases v <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hpi
      simp only [hne, Bool.false_eq_true, ite_false] at hk ⊢
      obtain ⟨rfl, rfl⟩ := pure_ok hk
      exact ⟨rfl, rfl⟩

end Rd

end RbmAux

/-! ## The sort part and the elimination part of `readBlockShape`, as functions -/

section Parts

open RbmAux

variable {σ : Type} [IndCtx σ]

set_option hygiene false in
/-- The tail of `readBlockShape` after the sort part (the zero level, the comparison, the parameter levels, the
groups, the recursors, the elimination part), at the hypotheses of `readBlock_run`. -/
local macro "rb_rest" : tactic => `(tactic| (
  rw [bind_run hz, bind_run heq, bind_run hpl, bind_run hg, bind_run hrs']
  try dsimp only at hel ⊢
  rcases hL : cvR0.levelParams with _ | ⟨elim, relps⟩
  · rw [hL] at hel
    try dsimp only at hel ⊢
    rcases han : (internNNode NodeN.anonymous : AM σ Handle) s4 with e | ⟨anon, s4'⟩
    · rw [bind_err han] at hel; cases hel
    rw [bind_run han] at hel ⊢
    cases hel
    rcases eq with _ | _ | _ <;> rfl
  · rw [hL] at hel
    try dsimp only at hel ⊢
    by_cases hc : (relps == cvT0.levelParams && !cvT0.levelParams.contains elim) = true
    · simp only [hc, ↓reduceIte] at hel ⊢
      try dsimp only at hel ⊢
      cases hel
      rcases eq with _ | _ | _ <;> rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hel ⊢
      try dsimp only at hel ⊢
      rcases han : (internNNode NodeN.anonymous : AM σ Handle) s4 with e | ⟨anon, s4'⟩
      · rw [bind_err han] at hel; cases hel
      rw [bind_run han] at hel ⊢
      cases hel
      rcases eq with _ | _ | _ <;> rfl))

end Parts

/-! ## E2: `recTargetOf` reads only -/

/-! ## The sort word, handles, levels -/

namespace RbmAux

end RbmAux

end ConLecheX86.Prove.F11.Blk.RbCut
