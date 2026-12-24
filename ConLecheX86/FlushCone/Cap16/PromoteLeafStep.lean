import ConLecheX86.FlushCone.Cap16.PromoteGo
import ConLecheX86.M1.LinkLit
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open X86WP
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Model.Cap16 (agree_e agree_l agree_n)

namespace ConLecheX86.Prove.Cap16.GoLeaf

variable [XHost]

/-! ## Store facts -/

omit [XHost] in
theorem some_of_isSome {α : Type} {o : Option α} (h : o.isSome = true) : ∃ a, o = some a :=
  Option.isSome_iff_exists.mp h

omit [XHost] in
theorem opt2_some {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}
    (h : (opt2 f a b).isSome = true) : (∃ x, a = some x) ∧ (∃ y, b = some y) := by
  rw [opt2_isSome, Bool.and_eq_true] at h
  exact ⟨some_of_isSome h.1, some_of_isSome h.2⟩

/-! ## Expression arms -/

/-! ## Level arms -/

/-! ## Name arms -/

end ConLecheX86.Prove.Cap16.GoLeaf
