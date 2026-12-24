import X86WP.Loop.Tactic
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Store.Given

section Step
variable [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}

/-- A load's fact before the next step. -/
theorem wpS_rd {P : SepProp} {ea : BitVec 64} {w : Width} {v : w.type} (h : X86WP.MemRd (Satisfies P) ea w v)
    (k : X86WP.MemRd (Satisfies P) ea w v → X86WP.wpS p Q E s (Satisfies P)) : X86WP.wpS p Q E s (Satisfies P) := k h

/-- A store's fact before the next step. -/
theorem wpS_wr {P : SepProp} {ea : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop}
    (h : X86WP.MemWr (Satisfies P) ea w v M)
    (k : X86WP.MemWr (Satisfies P) ea w v M → X86WP.wpS p Q E s (Satisfies P)) : X86WP.wpS p Q E s (Satisfies P) := k h

theorem wpS_frame {P A G : SepProp} (he : P ⊢ A ∗ G) (h : ∀ F, F = G → X86WP.wpS p Q E s (Satisfies (A ∗ F))) :
    X86WP.wpS p Q E s (Satisfies P) := fun m hm => h G rfl m (Satisfies.mono he hm)

/-- The same at an exit, for the block it goes to. -/
theorem exit_frame {a : Int64} {P A G : SepProp} (he : P ⊢ A ∗ G) (h : ∀ F, F = G → X86WP.ExitS E a s (Satisfies (A ∗ F))) :
    X86WP.ExitS E a s (Satisfies P) := fun m hm => h G rfl m (Satisfies.mono he hm)

/-- The access check of a load of `n` bytes at `c(%B,%i,4)`. -/
theorem acc_unit {B i : BitVec 64} {L : Nat} (c n : Nat) (h : RdOK B (4 * L)) (hj : 4 * i.toNat + c + n ≤ 4 * L)
    (hL : 4 * L < 2 ^ 64) : RdOK (B + i * 4#64 + BitVec.ofNat 64 c) n :=
  RdOK.within h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)

/-- The access check of a load of `n` bytes at `(%B,%i,4)`. -/
theorem acc_unit0 {B i : BitVec 64} {L : Nat} (n : Nat) (h : RdOK B (4 * L)) (hj : 4 * i.toNat + n ≤ 4 * L)
    (hL : 4 * L < 2 ^ 64) : RdOK (B + i * 4#64) n :=
  RdOK.within h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
end Step

section Arena
variable {P F : SepProp} {B i : BitVec 64} {us : List (BitVec 32)}

/-- `movl c(%B,%i,4)`: unit `i + k`, for `c = 4 k`. -/
theorem rd_unit (c k : Nat) (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hc : c = 4 * k) (hj : i.toNat + k < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64 + BitVec.ofNat 64 c) .W32 (us.getD (i.toNat + k) 0#32) := by
  subst hc
  rw [WordList.ix4_addr _ _ _ (by omega), show 4 * k / 4 = k by omega]
  exact MemRd.of_pts32 (by rw [WordList.words32_cell B us _ hj, sepConj_assoc] at h; exact h)

/-- `movl (%B,%i,4)`: unit `i`. -/
theorem rd_unit0 (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hj : i.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64) .W32 (us.getD i.toNat 0#32) := by
  rw [WordList.ix4_addr0]
  exact MemRd.of_pts32 (by rw [WordList.words32_cell B us _ hj, sepConj_assoc] at h; exact h)

/-- `cmpb $t, (%B,%i,4)`: the lowest byte of unit `i`. -/
theorem rd_tag (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hj : i.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64) .W8 (BitVec.setWidth 8 (us.getD i.toNat 0#32)) := by
  rw [WordList.ix4_addr0]
  exact MemRd.of_words32_unit_lowU h (by decide) hj

/-- A load of the lowest byte of unit `i + k`, for `c = 4 k`. -/
theorem rd_low8 (c k : Nat) (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hc : c = 4 * k) (hj : i.toNat + k < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64 + BitVec.ofNat 64 c) .W8 (BitVec.setWidth 8 (us.getD (i.toNat + k) 0#32)) := by
  subst hc
  rw [WordList.ix4_addr _ _ _ (by omega), show 4 * k / 4 = k by omega]
  exact MemRd.of_words32_unit_lowU h (by decide) hj

/-- `cmpw %r, 2(%B,%i,4)`: the upper half of unit `i`. -/
theorem rd_high16 (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hj : i.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64 + 2#64) .W16 (BitVec.setWidth 16 (us.getD i.toNat 0#32 >>> 16)) := by
  rw [WordList.ix4_addr0]
  exact MemRd.of_words32_unitU (o := 2) (w := .W16) h (by decide) hj

/-- A load of the 64-bit word in units `i + k`, `i + k + 1`, for `c = 4 k`. -/
theorem rd_pair (c k : Nat) (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hc : c = 4 * k) (hj : i.toNat + k + 1 < us.length) :
    X86WP.MemRd (Satisfies P) (B + i * 4#64 + BitVec.ofNat 64 c) .W64 (u64At us (i.toNat + k)) := by
  subst hc
  rw [WordList.ix4_addr _ _ _ (by omega), show 4 * k / 4 = k by omega]
  exact MemRd.of_words32_pairU h hj
end Arena

end ConLecheX86.F2.Store.Given
