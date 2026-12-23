import ConLecheX86.Prove.F7.WcR1Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

namespace ConLecheX86.Prove.F7.WhnfCore
namespace EntryAux

open ConLecheX86.Prove.F7

/-- The stack area split below the frame of 120 bytes, top-relative. -/
theorem area_split120 {lo r : BitVec 64} (h : lo.toNat + 120 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 120) 120 ∗ memRegion lo ((r - 120#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 120) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The locals' 64 bytes and the pad (`[b + 16, b + 88)`) as the frame's locals, any values, and the pad. -/
theorem locs_eq (b : BitVec 64) :
    memRegion (b + 16#64) 72 = ∃∗ l : Loc, LocCells b l ∗ memRegion (b + 80#64) 8 := by
  rw [R1Aux.split8 _ 64 72 rfl (by decide), R1Aux.split8 _ 56 64 rfl (by decide),
    R1Aux.split8 _ 48 56 rfl (by decide), R1Aux.split8 _ 40 48 rfl (by decide),
    R1Aux.split8 _ 32 40 rfl (by decide), R1Aux.split8 _ 24 32 rfl (by decide),
    R1Aux.split8 _ 16 24 rfl (by decide), R1Aux.split8 _ 8 16 rfl (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_eight (b + 16#64), memRegion_eight (b + 24#64), memRegion_eight (b + 32#64),
    memRegion_eight (b + 40#64), memRegion_eight (b + 48#64), memRegion_eight (b + 56#64),
    memRegion_eight (b + 64#64), memRegion_eight (b + 72#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, LocCells, sepConj_assoc]
  ext h
  simp only [holds_sepExists_iff]
  constructor
  · rintro ⟨v1, v2, v3, v4, v5, v6, v7, v8, hh⟩
    exact ⟨⟨v8, v7, v6, v5, v4, v3, v2, v1⟩, hh⟩
  · rintro ⟨⟨v1, v2, v3, v4, v5, v6, v7, v8⟩, hh⟩
    exact ⟨v8, v7, v6, v5, v4, v3, v2, v1, hh⟩

/-- The measure at the loop head after the entry. -/
theorem meas_entry {φ : Nat} (h : φ ≤ fuelTop) : (φ - 1) * 2 ^ 66 + 0 < 2 ^ 200 := by
  have h1 : (φ - 1) * 2 ^ 66 ≤ fuelTop * 2 ^ 66 := Nat.mul_le_mul_right _ (by omega)
  have h3 : fuelTop * 2 ^ 66 = 2 ^ 128 := by unfold fuelTop; rfl
  have h2 : fuelTop * 2 ^ 66 < 2 ^ 200 := by rw [h3]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  rw [Nat.add_zero]
  exact Nat.lt_of_le_of_lt h1 h2

end EntryAux
end ConLecheX86.Prove.F7.WhnfCore
