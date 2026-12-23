-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
import ConLecheX86.Prove.F11.DgenSize
import ConLecheX86.M4b.Proof.ClassRead

open Kraken.X64

namespace ConLecheX86.Prove.F11.Dgen

theorem piSpine_inst_fvar (i : Nat) (t : ConLeche.Expr) :
    ∀ (e : ConLeche.Expr) (d : Nat), piSpine (e.instantiate1 (.fvar i t) d) = piSpine e
  | .forallE ty body, d => by
    simp only [ConLeche.Expr.instantiate1, piSpine]
    rw [piSpine_inst_fvar i t body (d + 1)]
  | .bvar j, d => by
    simp only [ConLeche.Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app _ _, _ => rfl
  | .lam _ _, _ => rfl
  | .letE _ _ _, _ => rfl
  | .lit _, _ => rfl
  | .proj _ _ _, _ => rfl

theorem openPisAtFvars_spine :
    ∀ (n : Nat) (e : ConLeche.Expr) (i : Nat) {fvs : List ConLeche.Expr} {b : ConLeche.Expr},
      ConLeche.openPisAtFvars n e i = some (fvs, b) → n + piSpine b = piSpine e
  | 0, e, i, fvs, b, h => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    omega
  | n + 1, .forallE dom body, i, fvs, b, h => by
    simp only [ConLeche.openPisAtFvars] at h
    split at h
    · rename_i fvs' e' he
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have := openPisAtFvars_spine n _ _ he
      rw [piSpine_inst_fvar] at this
      simp only [piSpine]
      omega
    · cases h
  | n + 1, .bvar _, _, _, _, h => by simp [ConLeche.openPisAtFvars] at h
  | n + 1, .fvar _ _, _, _, _, h => by simp [ConLeche.openPisAtFvars] at h
  | n + 1, .sort _, _, _, _, h => by simp [ConLeche.openPisAtFvars] at h
  | n + 1, .const _ _, _, _, _, h => by simp [ConLeche.openPisAtFvars] at h
  | n + 1, .app _ _, _, _, _, h => by simp [ConLeche.openPisAtFvars] at h
  | n + 1, .lam _ _, _, _, _, h => by simp [ConLeche.openPisAtFvars] at h
  | n + 1, .letE _ _ _, _, _, _, h => by simp [ConLeche.openPisAtFvars] at h
  | n + 1, .lit _, _, _, _, h => by simp [ConLeche.openPisAtFvars] at h
  | n + 1, .proj _ _ _, _, _, _, h => by simp [ConLeche.openPisAtFvars] at h

section Link

open ConLecheX86.Link.Ind

variable {σ : Type} [ConLecheX86.Model.Ind.IndCtx σ] [IndLaw σ]

end Link

end ConLecheX86.Prove.F11.Dgen
