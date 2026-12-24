import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store ConLecheX86.F2.Store.Given

namespace ConLecheX86.F2.Store.Given

/-- The assertion `P` holds the units `us` at `B`, and they may be read. -/
structure UnitsIn [XHost] (P : SepProp) (B : BitVec 64) (us : List (BitVec 32)) : Prop where
  ent : ∃ F, P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F
  acc : RdOK B (4 * us.length)

section
variable [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
  {P F : SepProp} {B i : BitVec 64} {us : List (BitVec 32)}

/-- The fact, before the next step. -/
theorem wpS_units (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hR : RdOK B (4 * us.length))
    (k : UnitsIn P B us → X86WP.wpS p Q E s (Satisfies P)) : X86WP.wpS p Q E s (Satisfies P) := k ⟨⟨F, h⟩, hR⟩

/-- `cmpb $t, (%B,%i,4)`, `movzbl (%B,%i,4)`: the lowest byte of unit `i`. -/
theorem UnitsIn.tag (hU : UnitsIn P B us) (i : BitVec 64) (hj : i.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64) .W8 (BitVec.setWidth 8 (us.getD i.toNat 0#32)) ∧ RdOK (B + i * 4#64) 1 := by
  obtain ⟨⟨F, h⟩, hR⟩ := hU
  refine ⟨rd_tag h hj, ?_⟩
  rw [WordList.ix4_addr0]; exact hR.sub _ 1 (by omega)

/-- `cmpw $n, 2(%B,%i,4)`: the upper half of unit `i`. -/
theorem UnitsIn.high (hU : UnitsIn P B us) (i : BitVec 64) (hj : i.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64 + 2#64) .W16 (BitVec.setWidth 16 (us.getD i.toNat 0#32 >>> 16)) ∧
      RdOK (B + i * 4#64 + 2#64) 2 := by
  obtain ⟨⟨F, h⟩, hR⟩ := hU
  refine ⟨rd_high16 h hj, ?_⟩
  rw [WordList.ix4_addr0, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hR.sub _ 2 (by omega)

/-- `testl $n, (%B,%i,4)`, `movl (%B,%i,4)`: unit `i`. -/
theorem UnitsIn.unit0 (hU : UnitsIn P B us) (i : BitVec 64) (hj : i.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64) .W32 (us.getD i.toNat 0#32) ∧ RdOK (B + i * 4#64) 4 := by
  obtain ⟨⟨F, h⟩, hR⟩ := hU
  refine ⟨MemRd.of_words32_ix0 rfl rfl h hj, ?_⟩
  rw [WordList.ix4_addr0]; exact hR.sub _ 4 (by omega)

/-- `movl c(%B,%i,4)`: unit `i + k`, for `c = 4 k`. -/
theorem UnitsIn.unit (hU : UnitsIn P B us) (i : BitVec 64) (c k : Nat) (hc : c = 4 * k) (hj : i.toNat + k < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64 + BitVec.ofNat 64 c) .W32 (us.getD (i.toNat + k) 0#32) ∧
      RdOK (B + i * 4#64 + BitVec.ofNat 64 c) 4 := by
  obtain ⟨⟨F, h⟩, hR⟩ := hU
  refine ⟨rd_unit c k h hc hj, ?_⟩
  subst hc
  rw [WordList.ix4_addr _ _ _ (by omega)]; exact hR.sub _ 4 (by omega)

/-- `cmpq $n, c(%B,%i,4)`, `movq c(%B,%i,4)`: the 64-bit word in units `i + k` and `i + k + 1`, for `c = 4 k`. -/
theorem UnitsIn.pair (hU : UnitsIn P B us) (i : BitVec 64) (c k : Nat) (hc : c = 4 * k) (hj : i.toNat + k + 1 < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64 + BitVec.ofNat 64 c) .W64 (u64At us (i.toNat + k)) ∧
      RdOK (B + i * 4#64 + BitVec.ofNat 64 c) 8 := by
  obtain ⟨⟨F, h⟩, hR⟩ := hU
  refine ⟨rd_pair c k h hc hj, ?_⟩
  subst hc
  rw [WordList.ix4_addr _ _ _ (by omega)]; exact hR.sub _ 8 (by omega)
end

end ConLecheX86.F2.Store.Given
