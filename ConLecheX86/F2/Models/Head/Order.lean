-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3k.Model
import all Init.Internal.Order.Basic

@[expose] public section

namespace ConLecheX86.Model

open Lean.Order

/-- The bottom: a give-up. -/
def Stop.bot {α : Type} : Except Stop α := .error .exhausted

instance {α : Type} : PartialOrder (Except Stop α) := inferInstanceAs (PartialOrder (FlatOrder (Stop.bot (α := α))))
instance {α : Type} : CCPO (Except Stop α) := inferInstanceAs (CCPO (FlatOrder (Stop.bot (α := α))))

instance : MonoBind (Except Stop) where
  bind_mono_left h := by
    cases h
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right {_ _ a _ _} h := by
    cases a
    · exact FlatOrder.rel.refl
    · exact h _

/-- Statements about successful runs are admissible. -/
theorem Stop.admissible_eq_ok {α : Type} (P : Prop) (y : α) : admissible (fun (x : Except Stop α) => x = .ok y → P) :=
  admissible_flatOrder (b := (Stop.bot (α := α))) (fun x => x = .ok y → P) (fun h => nomatch (show (Stop.bot : Except Stop α) = .ok y from h))

theorem RM.admissible_run {α : Type} (Q : RState → α → RState → Prop) :
    admissible (fun f : RM α => ∀ σ v σ', f σ = .ok (v, σ') → Q σ v σ') :=
  admissible_pi_apply (P := fun σ (c : Except Stop (α × RState)) => ∀ v σ', c = .ok (v, σ') → Q σ v σ')
    (fun σ => admissible_pi _ (fun v => admissible_pi _ (fun σ' => Stop.admissible_eq_ok (Q σ v σ') (v, σ'))))

theorem RM.admissible_runs1 {α : Type} {A : Type} (Q : A → RState → α → RState → Prop) :
    admissible (fun f : A → RM α => ∀ a σ v σ', f a σ = .ok (v, σ') → Q a σ v σ') :=
  admissible_pi_apply (P := fun a (c : RM α) => ∀ σ v σ', c σ = .ok (v, σ') → Q a σ v σ') (fun a => RM.admissible_run (Q a))

theorem RM.admissible_runs2 {α : Type} {A B : Type} (Q : A → B → RState → α → RState → Prop) :
    admissible (fun f : A → B → RM α => ∀ a b σ v σ', f a b σ = .ok (v, σ') → Q a b σ v σ') :=
  admissible_pi_apply (P := fun a (g : B → RM α) => ∀ b σ v σ', g b σ = .ok (v, σ') → Q a b σ v σ') (fun a => RM.admissible_runs1 (Q a))

theorem RM.admissible_runs3 {α : Type} {A B C : Type} (Q : A → B → C → RState → α → RState → Prop) :
    admissible (fun f : A → B → C → RM α => ∀ a b c σ v σ', f a b c σ = .ok (v, σ') → Q a b c σ v σ') :=
  admissible_pi_apply (P := fun a (g : B → C → RM α) => ∀ b c σ v σ', g b c σ = .ok (v, σ') → Q a b c σ v σ') (fun a => RM.admissible_runs2 (Q a))

/-- A small loop, to see the definition go through. -/
def exLoop (p : Nat → RM Bool) (n : Nat) : RM Nat := do
  if ← p n then pure n else exLoop p (n + 1)
partial_fixpoint

end ConLecheX86.Model
