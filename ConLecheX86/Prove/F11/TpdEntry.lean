import ConLecheX86.Prove.F11.TpdForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.PartTpd

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)

variable (T : TierI) [XHost]

omit [XHost] in
/-- A memory that satisfies `∃∗ x, P x` satisfies `P x` for some `x`. -/
theorem satisfies_sepExists {α : Sort _} {P : α → SepProp} {m : Mem 64} (h : m ⊨ ∃∗ x, P x) :
    ∃ x, m ⊨ P x := by
  obtain ⟨hp, ⟨x, hx⟩, hk⟩ := h
  exact ⟨x, hp, hx, hk⟩

omit [XHost] in
/-- A memory that satisfies `⌜φ⌝ ∗ P` witnesses `φ`. -/
theorem satisfies_pure {φ : Prop} {P : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ P) : φ := by
  obtain ⟨hh, hQ, -⟩ := h
  simp only [pure_sepConj] at hQ
  exact hQ.1

end ConLecheX86.Prove.F11.PartTpd
