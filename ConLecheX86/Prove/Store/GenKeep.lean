import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.Store.StoreLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

theorem gen_name_words (n : NodeN) : 3 ≤ (Node.n n).words := by
  cases n <;> simp [Node.words]

/-- Word `j` of node `v` is one `PayloadOK` does not read: not the header; for a fixed node not word 1 and not
word 3 when it is key; for a chunk before its key part; for a big literal not its link words 1 and 3. -/
structure FreeWord (v : Node) (j : Nat) : Prop where
  lt : j < v.words
  ne0 : j ≠ 0
  fix : genFixed v = true → j ≠ 1 ∧ (genKey3 v = true → j ≠ 3)
  var : genVar v = true → j < genOff v + 1
  big : ∀ n, v = .e (.natLit n) → 2 ^ 64 ≤ n → j ≠ 1 ∧ j ≠ 3

/-- Word 2 of every name and every expression node is free (a name's declaration/flag word, an expression's
cache word). -/
theorem freeWord_two {v : Node} (hv : (∃ n, v = .n n) ∨ (∃ e, v = .e e)) : FreeWord v 2 := by
  refine ⟨?_, by decide, fun _ => ⟨by decide, fun _ => by decide⟩, ?_, fun _ _ _ => ⟨by decide, by decide⟩⟩
  · rcases hv with ⟨n, rfl⟩ | ⟨e, rfl⟩
    · have := gen_name_words n; omega
    · rcases e <;> simp only [Node.words] <;> (try split) <;> omega
  · intro hvar
    rcases hv with ⟨n, rfl⟩ | ⟨e, rfl⟩
    · simp [genVar] at hvar
    · rcases e <;> simp [genVar, genOff] at hvar ⊢

end ConLecheX86.Prove.Store
