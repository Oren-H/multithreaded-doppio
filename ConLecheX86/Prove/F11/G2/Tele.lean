-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.Nest.PiChainRun
import ConLecheX86Text.F11G2_1
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.Tele

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The model's runs -/

section ModelRuns

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem am_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
theorem am_pure_ok {α : Type} {a b : α} {s s' : σ} (h : (Pure.pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

omit [IndCtx σ] in
theorem am_bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α} (h : x s = .ok (a, s₁)) :
    (x >>= f) s = f a s₁ := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [h]; rfl

def tagV : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_apply (h : Handle) (s : σ) :
    (Ind.tagOf h : AM σ ETag) s = match (IndCtx.store s).viewE? h with
      | some v => .ok (tagV v, s)
      | none => (failDanglingE : AM σ ETag) s := by
  unfold Ind.tagOf
  show (match (IndCtx.store s).viewE? h with
    | some (.bvar _) => pure .bvar
    | some (.fvar _ _) => pure .fvar
    | some (.sort _) => pure .sort
    | some (.const _ _) => pure .const
    | some (.app _ _) => pure .app
    | some (.lam _ _) => pure .lam
    | some (.forallE _ _) => pure .forallE
    | some (.letE _ _ _) => pure .letE
    | some (.natLit _) | some (.strLit _) => pure .lit
    | some (.proj _ _ _) => pure .proj
    | none => failDanglingE : AM σ ETag) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem tagOf_ok {h : Handle} {s s' : σ} {t : ETag} (hr : (Ind.tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = tagV v := by
  rw [tagOf_apply] at hr
  revert hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hr; exact nomatch hr
  | some v => intro hr; cases hr; exact ⟨rfl, v, rfl, rfl⟩

theorem viewBind_apply (h : Handle) (s : σ) :
    (viewBind h : AM σ (Option (Handle × Handle))) s =
      .ok (match (IndCtx.store s).viewE? h with
        | some (.lam t b) | some (.forallE t b) => some (t, b) | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.lam t b) | some (.forallE t b) => pure (some (t, b)) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

/-- **`stripPis` only reads**: a run ends in the state it started from. -/
theorem stripPis_state : ∀ (k : Nat) {s s' : σ} {h : Handle} {r : Option (List Handle × Handle)},
    (stripPis k h : AM σ _) s = .ok (r, s') → s' = s
  | 0, s, s', h, r, hr => by
    simp only [stripPis] at hr
    exact (am_pure_ok hr).2
  | k + 1, s, s', h, r, hr => by
    simp only [stripPis] at hr
    obtain ⟨t, s1, h1, h2⟩ := am_bind_ok hr
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_ok h1
    by_cases ht : tagV v = .forallE
    · obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := by
        cases v <;> simp [tagV] at ht; exact ⟨_, _, rfl⟩
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s2, h3, h4⟩ := am_bind_ok h2
      rw [viewBind_apply, hv] at h3; cases h3
      obtain ⟨o2, s3, h5, h6⟩ := am_bind_ok h4
      have := stripPis_state k h5
      subst this
      cases o2 <;> exact (am_pure_ok h6).2
    · rw [ite_eq_right (by simpa using ht)] at h2
      exact (am_pure_ok h2).2

end ModelRuns

section TeleModel

variable (T : TierI)

end TeleModel

/-! ## Small tools -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`: every part before `R` dropped into `anyHeap`. -/
local syntax "xdrop " term : tactic
macro_rules
  | `(tactic| xdrop $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-! ## The cut -/

section Proof

variable [XHost] (T : TierI)

end Proof

end ConLecheX86.Prove.F11.G2.Tele
