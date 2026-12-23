-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.M4b.GenRec
import ConLecheX86.M4b.BlockInstall
import ConLecheX86.Prove.F11.G4T.ASpec

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Drv.PassFreezeModel

variable {σ : Type} [IndCtx σ]

set_option linter.unusedSectionVars false

/-! ## The monad's inversions -/

/-- The bind's inversion. -/
theorem bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

theorem pure_ok {α : Type} {a b : α} {s s' : σ} (h : (pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem fail_ok {α : Type} {e : Ind.CheckError} {s s' : σ} {a : α} (h : (fail e : AM σ α) s = .ok (a, s')) :
    False := nomatch h

theorem failE_ok {α : Type} {s s' : σ} {a : α} (h : (failDanglingE : AM σ α) s = .ok (a, s')) : False :=
  fail_ok h

/-- A `pure none` that answered `some`. -/
theorem none_ok {α : Type} {s s' : σ} {a : α} (h : (pure none : AM σ (Option α)) s = .ok (some a, s')) : False := by
  have := (pure_ok h).1
  cases this

/-! ## (1) The positivity context -/

/-! ## (2) The classes -/

theorem classOfMotiveVar_lt {nP : Nat} {motPos : List Nat} {p c : Nat}
    (h : classOfMotiveVar nP motPos p = some c) : c < motPos.length := by
  unfold classOfMotiveVar at h
  split at h
  · exact (List.findIdx?_eq_some_iff_getElem.mp h).1
  · exact nomatch h

/-- `filterMapM` keeps what its function keeps. -/
theorem filterMapM_ok {α β : Type} {f : α → AM σ (Option β)} {P : β → Prop}
    (hf : ∀ x s s' y, f x s = .ok (some y, s') → P y) :
    ∀ {l : List α} {s s' : σ} {ys : List β}, l.filterMapM f s = .ok (ys, s') → ∀ y ∈ ys, P y
  | [], s, s', ys, h => by
    rw [List.filterMapM_nil] at h
    obtain ⟨h1, -⟩ := pure_ok h
    subst h1
    intro y hy; exact absurd hy (List.not_mem_nil)
  | x :: l, s, s', ys, h => by
    rw [List.filterMapM_cons] at h
    obtain ⟨o, s1, hx, h⟩ := bind_ok h
    split at h
    · exact filterMapM_ok hf h
    · rename_i y0
      obtain ⟨ys', s2, hl, h⟩ := bind_ok h
      obtain ⟨h1, -⟩ := pure_ok h
      subst h1
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hf _ _ _ _ hx
      · exact filterMapM_ok hf hl y hy

/-- `mapM` answers one value per element. -/
theorem mapM_len {α β : Type} {f : α → AM σ β} :
    ∀ {l : List α} {s s' : σ} {ys : List β}, l.mapM f s = .ok (ys, s') → ys.length = l.length
  | [], s, s', ys, h => by
    rw [List.mapM_nil] at h
    obtain ⟨h1, -⟩ := pure_ok h
    subst h1; rfl
  | x :: l, s, s', ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, s1, -, h⟩ := bind_ok h
    obtain ⟨ys', s2, hl, h⟩ := bind_ok h
    obtain ⟨h1, -⟩ := pure_ok h
    subst h1
    simp only [List.length_cons, mapM_len hl]

/-- The motive test of `classRead`'s `motPos`. -/
def motF (sls : List ClassSlot) (s : Nat) : Bool :=
  match sls[s]? with
  | some (.motive _) => true
  | _ => false

/-- `classRead`'s motive positions are as many as the classes. -/
theorem motPos_len : ∀ sls : List ClassSlot,
    ((List.range sls.length).filter (motF sls)).length = (ClassRead.classes sls).length
  | [] => rfl
  | x :: xs => by
    have ih := motPos_len xs
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have hf : (motF (x :: xs) ∘ Nat.succ) = motF xs := by
      funext i; simp only [Function.comp, motF, List.getElem?_cons_succ]
    rw [hf]
    cases x with
    | motive k =>
      simp only [motF, List.getElem?_cons_zero, ↓reduceIte, List.length_cons, List.length_map, ih,
        ClassRead.classes, List.filterMap_cons]
    | minor c C ihs =>
      simp only [motF, List.getElem?_cons_zero, Bool.false_eq_true, ↓reduceIte, List.length_map, ih,
        ClassRead.classes, List.filterMap_cons]

end ConLecheX86.Prove.F11.Drv.PassFreezeModel
