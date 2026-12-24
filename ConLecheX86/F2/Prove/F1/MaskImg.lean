import Init.Data.BitVec.Basic
import Init.Data.List.Basic

namespace ConLecheX86.F2.Prove.F1.Masks

/-- The 64-bit word with `lo` in its low half and `hi` in its high half. -/
def pack (lo hi : BitVec 32) : BitVec 64 := hi ++ lo

/-- The words `lo[i], hi[i]` packed. -/
def packs (lo hi : List (BitVec 32)) : List (BitVec 64) := List.zipWith pack lo hi

structure NTab where
  keys : List (BitVec 32)
  bits : List (BitVec 32)
  n : Nat

namespace NTab

/-- The key of place `i`. -/
abbrev key (T : NTab) (i : Nat) : BitVec 32 := T.keys.getD i 0#32

/-- The bits of place `i`. -/
abbrev bit (T : NTab) (i : Nat) : BitVec 32 := T.bits.getD i 0#32

/-- **The table only grows**: a taken place keeps its key and its bits. -/
def Le (T T' : NTab) : Prop := ∀ i, T.key i ≠ 0#32 → T'.key i = T.key i ∧ T'.bit i = T.bit i

theorem Le.refl (T : NTab) : T.Le T := fun _ _ => ⟨rfl, rfl⟩

theorem Le.trans {A B C : NTab} (h : A.Le B) (h' : B.Le C) : A.Le C := fun i hi => by
  obtain ⟨h1, h2⟩ := h i hi
  obtain ⟨h3, h4⟩ := h' i (by rw [h1]; exact hi)
  exact ⟨h3.trans h1, h4.trans h2⟩

end NTab

end ConLecheX86.F2.Prove.F1.Masks
