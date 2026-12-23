import ConLecheX86.Prove.F10.BiInit.MakerModelPf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.BiInit

theorem frel_names {st : Store} : ∀ {fs : List (Handle × Nat)} {gs : List (Name × Nat)}, FRel st fs gs →
    ∀ p ∈ fs, (st.decodeN p.1).isSome :=
  frel_names_pf

/-! ## The memo words: `ElW2` and `ConstW3` after a maker and after FLAG -/

/-- `omega` after unfolding `Handle` (omega reads `Nat` facts only). -/
local macro "mwomega" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-- Expression and level nodes have at least three words. -/
theorem el_words (u : Node) (hu : (∃ e, u = .e e) ∨ (∃ l, u = .l l)) : 2 < u.words := by
  rcases hu with ⟨e, rfl⟩ | ⟨l, rfl⟩
  · cases e <;> simp only [Node.words] <;> (try split) <;> omega
  · simp only [Node.words] <;> omega

end ConLecheX86.Prove.F10.BiInit
