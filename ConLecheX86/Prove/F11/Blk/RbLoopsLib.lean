import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.StreamRO

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons words32RO_append)
open ConLecheX86.Prove.F9.Pin (halves halves_cons halves_length halves_getD unpack64_split add4_add4)
open ConLecheX86.Prove.F11 (Exact Exact.emp Exact.sepConj Exact.pointsTo8RO Exact.merge)

namespace ConLecheX86.Prove.F11.Blk.RbLoops

/-! ## Read-only u32 lists -/

theorem exact_bytesRO : ∀ (a : BitVec 64) (bs : List (BitVec 8)), Exact (a ↦ᵣ bs)
  | a, [] => by rw [pointsToBytesRO_nil]; exact Exact.emp
  | a, b :: bs => by rw [pointsToBytesRO_cons]; exact (Exact.pointsTo8RO a b).sepConj (exact_bytesRO _ bs)

theorem exact_words32RO : ∀ (a : BitVec 64) (vs : List (BitVec 32)), Exact (a ↦₃₂ᵣ* vs)
  | a, [] => by rw [pointsToWords32RO_nil]; exact Exact.emp
  | a, v :: vs => by
    rw [pointsToWords32RO_cons, pointsTo32RO_eq_pointsToBytesRO]
    exact (exact_bytesRO a _).sepConj (exact_words32RO _ vs)

theorem roPlain_words32RO : ∀ (a : BitVec 64) (vs : List (BitVec 32)), ROPlain (a ↦₃₂ᵣ* vs)
  | a, [] => by rw [pointsToWords32RO_nil]; exact ROPlain.emp
  | a, v :: vs => by
    rw [pointsToWords32RO_cons]
    exact (ROPlain.pointsTo32RO a v).sepConj (roPlain_words32RO _ vs)

/-- A read-only u32 list: the cells before `i`, the `n` cells from `i`, the cells after. -/
theorem words32RO_slice (a : BitVec 64) (vs : List (BitVec 32)) (i n : Nat) (h : i + n ≤ vs.length) :
    (a ↦₃₂ᵣ* vs) = (a ↦₃₂ᵣ* vs.take i) ∗ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* (vs.drop i).take n) ∗
      ((a + BitVec.ofNat 64 (4 * (i + n))) ↦₃₂ᵣ* vs.drop (i + n)) := by
  have e1 := words32RO_append a (vs.take i) (vs.drop i)
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at e1
  have e2 := words32RO_append (a + BitVec.ofNat 64 (4 * i)) ((vs.drop i).take n) ((vs.drop i).drop n)
  rw [List.take_append_drop, List.length_take_of_le (by simp; omega), List.drop_drop] at e2
  rw [e1, e2]
  have e3 : a + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * n) = a + BitVec.ofNat 64 (4 * (i + n)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  rw [e3]

/-- **A copy of a run of a read-only u32 list**, the list staying whole. -/
theorem ro32_take (a : BitVec 64) (vs : List (BitVec 32)) (i : Nat) (D : List (BitVec 32))
    (h : i + D.length ≤ vs.length) (hD : (vs.drop i).take D.length = D) :
    (a ↦₃₂ᵣ* vs) ⊢ (a ↦₃₂ᵣ* vs) ∗ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* D) := by
  rw [words32RO_slice a vs i D.length h, hD]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (Lend.dup (roPlain_words32RO _ D)))) ?_
  xent

/-- **A copy of a run of a read-only u32 list given back.** -/
theorem ro32_give (a : BitVec 64) (vs : List (BitVec 32)) (i : Nat) (D : List (BitVec 32))
    (h : i + D.length ≤ vs.length) (hD : (vs.drop i).take D.length = D) :
    (a ↦₃₂ᵣ* vs) ∗ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ᵣ* D) ⊢ (a ↦₃₂ᵣ* vs) := by
  rw [words32RO_slice a vs i D.length h, hD]
  refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (exact_words32RO _ D).merge))
  xent

/-! ## A level-parameter list of BLOCK -/

/-- The u32 cells of a list of handles. -/
def lpsCells (lps : List Handle) : List (BitVec 32) := lps.map (BitVec.ofNat 32)

@[simp] theorem lpsCells_length (lps : List Handle) : (lpsCells lps).length = lps.length := by
  simp [lpsCells]

/-! ## The split of a BLOCK entry (E1's `split_some`, `parts_len`, from the records' kinds) -/

end ConLecheX86.Prove.F11.Blk.RbLoops
