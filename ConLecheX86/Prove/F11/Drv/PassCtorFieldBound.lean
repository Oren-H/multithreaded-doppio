import ConLecheX86.Prove.F11.DgenNIdx
import ConLecheX86.M4b.BlockInstall

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Drv.CtorField

variable {σ : Type} [IndCtx σ]

/-! ## 1. One constructor: an accepting strip bounds the field count -/

theorem stripPis_arg_live {n : Nat} {h : Handle} {q : List Handle × Handle} {s s' : σ}
    (hr : (stripPis (σ := σ) (n + 1) h) s = .ok (some q, s')) : LiveE (IndCtx.store s) h := by
  rcases hvs : (IndCtx.store s).viewE? h with _ | v
  · rw [stripPis.eq_2] at hr
    obtain ⟨e, he⟩ := Dgen.tagOf_err (s := s) (h := h) hvs
    rw [Dgen.am_bind_err he] at hr
    exact nomatch hr
  · simp only [LiveE, hvs, Option.isSome_some]

/-- **One constructor's field count has the room the size conjunct asks for**: an accepting
`stripPis (nP + nF) ty` run at a well-formed store means `nP + nF` real `∀` nodes stand above `ty`, each three
words or more below the one above it (`Dgen.three_stripPis_le`), and a live handle of a well-formed store is
below `2 ^ 32` (`LiveE.lt32`). -/
theorem three_field_lt {nP nF : Nat} {ty : Handle} {q : List Handle × Handle} {s s' : σ}
    (hwf : (IndCtx.store s).WF) (hr : (stripPis (σ := σ) (nP + nF) ty) s = .ok (some q, s')) :
    3 * nF < 2 ^ 32 := by
  have hle := Dgen.three_stripPis_le hwf (nP + nF) ty hr
  by_cases h0 : nP + nF = 0
  · have : nF = 0 := by omega
    subst this
    omega
  · obtain ⟨m, hm⟩ : ∃ m, nP + nF = m + 1 := ⟨nP + nF - 1, by omega⟩
    have hr' : (stripPis (σ := σ) (m + 1) ty) s = .ok (some q, s') := by rw [← hm]; exact hr
    have h32 := LiveE.lt32 hwf (stripPis_arg_live hr')
    (try simp only [Handle] at *)
    omega

/-! ## 2. The whole block, in the form the supplier consumes -/

/-! ## 3. The strips, read out of the pass's own constructors' check -/

end ConLecheX86.Prove.F11.Drv.CtorField
