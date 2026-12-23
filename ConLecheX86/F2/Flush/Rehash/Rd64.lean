import X86WP.Heap.Words
import X86WP.Heap.Store
import X86WP.Heap.Narrow
import ConLecheX86.Prove.Env.Halves

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Flush.Rehash

/-- Two adjacent 32-bit cells are the 64-bit cell of their concatenation (low cell first). -/
theorem pts32_pair (a : BitVec 64) (lo hi : BitVec 32) :
    ((a ↦₃₂ lo) ∗ ((a + 4#64) ↦₃₂ hi)) = (a ↦₆₄ (hi ++ lo)) := by
  rw [pointsTo64_halves, ConLecheX86.Prove.Env.Halves.extract_lo, ConLecheX86.Prove.Env.Halves.extract_hi]

/-- The list of 32-bit cells, split at units `j`, `j + 1` as one 64-bit cell. -/
theorem words32_pair (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) (hb : j + 1 < vs.length) :
    (a ↦₃₂* vs) = ((a + BitVec.ofNat 64 (4 * j)) ↦₆₄ (vs.getD (j + 1) 0#32 ++ vs.getD j 0#32)) ∗
      ((a ↦₃₂* vs.take j) ∗ ((a + BitVec.ofNat 64 (4 * j) + 4#64 + 4#64) ↦₃₂* vs.drop (j + 1 + 1))) := by
  rw [WordList.words32_cell a vs j (by omega), List.drop_eq_getElem_cons hb, pointsToWords32_cons,
    sepConj_left_comm (a ↦₃₂* vs.take j), ← sepConj_assoc, pts32_pair]
  congr 3
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]

/-- **`movq c(%a,%idx,4)`**: a 64-bit load at a scaled index of a list of 32-bit cells (`c % 4 = 0`), the value
`vs[j + 1] ++ vs[j]` with `j = idx + c / 4`. -/
@[xside] theorem MemRd.of_words32_ix_w64 {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    {c j : Nat} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0)
    (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hb : j + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (vs.getD (j + 1) 0#32 ++ vs.getD j 0#32) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix4_addr a idx c hc, hj]
  rw [words32_pair a vs j hb, sepConj_assoc] at h
  exact MemRd.of_pts64 h

/-- **`movq (%a,%idx,4)`**: the same at offset 0. -/
@[xside] theorem MemRd.of_words32_ix0_w64 {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    (hk : ea = e) (hf : Ix0Form e a idx 4) (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hb : idx.toNat + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (vs.getD (idx.toNat + 1) 0#32 ++ vs.getD idx.toNat 0#32) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [WordList.ix4_addr0]
  rw [words32_pair a vs idx.toNat hb, sepConj_assoc] at h
  exact MemRd.of_pts64 h

/-- **`movzbl (%a,%idx,4)`, `movzwl`**: a load of at most 4 bytes at the start of a cell of a list of 32-bit cells
(scaled index, offset 0): the cell's low bits. -/
@[xside] theorem MemRd.of_words32_ix0_low {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    {w : Width} (hk : ea = e) (hf : Ix0Form e a idx 4) (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hw : w.bytes ≤ 4)
    (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) ea w ((vs.getD idx.toNat 0#32).setWidth w.bits) := by
  subst hk; simp only [Ix0Form] at hf; subst hf
  rw [WordList.ix4_addr0]
  rw [WordList.words32_cell a vs _ hb, sepConj_assoc] at h
  exact MemRd.of_pts32_low h hw

/-- **`movzbl c(%a,%idx,4)`** (`c % 4 = 0`): the same at a cell `idx + c / 4`. -/
@[xside] theorem MemRd.of_words32_ix_low {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    {c j : Nat} {w : Width} (hk : ea = e) (hf : IxForm e a idx 4 c) (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0)
    (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hw : w.bytes ≤ 4) (hb : j < vs.length) :
    X86WP.MemRd (Satisfies P) ea w ((vs.getD j 0#32).setWidth w.bits) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [WordList.ix4_addr a idx c hc, hj]
  rw [WordList.words32_cell a vs _ hb, sepConj_assoc] at h
  exact MemRd.of_pts32_low h hw

end ConLecheX86.F2.Flush.Rehash
