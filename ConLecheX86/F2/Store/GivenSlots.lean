import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Store.Given

section
variable {P F : SepProp} {B ea : BitVec 64} {us : List (BitVec 32)}

/-- Word `k` of the list, at an address equal to the list's start and `4 k` bytes. -/
theorem UnitsIn.word [XHost] (hU : UnitsIn P B us) (k : Nat) (he : ea = B + BitVec.ofNat 64 (4 * k)) (hk : k < us.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (us.getD k 0#32) ∧ RdOK ea 4 := by
  obtain ⟨⟨F, h⟩, hR⟩ := hU
  subst he
  exact ⟨MemRd.of_pts32 (by rw [WordList.words32_cell B us _ hk, sepConj_assoc] at h; exact h), hR.sub _ 4 (by omega)⟩

/-- `movzbl c(%B,%i,4)`: the lowest byte of unit `i + k`, for `c = 4 k`. -/
theorem UnitsIn.low8 [XHost] (hU : UnitsIn P B us) (i : BitVec 64) (c k : Nat) (hc : c = 4 * k) (hj : i.toNat + k < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64 + BitVec.ofNat 64 c) .W8 (BitVec.setWidth 8 (us.getD (i.toNat + k) 0#32)) ∧
      RdOK (B + i * 4#64 + BitVec.ofNat 64 c) 1 := by
  obtain ⟨⟨F, h⟩, hR⟩ := hU
  refine ⟨rd_low8 c k h hc hj, ?_⟩
  subst hc
  rw [WordList.ix4_addr _ _ _ (by omega)]; exact hR.sub _ 1 (by omega)

/-- A list of 32-bit words as the store layer writes it is the same list as the rule library writes it. -/
theorem words32_store (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, ConLecheX86.Prove.Store.pointsToWords32_nil]
  | cons v vs ih => rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]

/-- A 32-bit store at word `k`. -/
theorem wr_cell {k : Nat} {v : BitVec 32} (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (he : (ea - B).toNat = 4 * k) (hk : k < us.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (X86WP.Heap.pointsToWords32 B (us.set k v) ∗ F)) := by
  have r := X86WP.Heap.MemWr.of_words32_in (v := v) h he (by omega) (by omega)
  rwa [Nat.mul_div_cancel_left k (by decide : 0 < 4)] at r
end

end ConLecheX86.F2.Store.Given
