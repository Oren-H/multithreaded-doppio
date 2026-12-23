import X86WP.Heap.Store
import X86WP.Heap.Bridge

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F11.Cells233

/-- A 32-bit cell is four owned bytes. -/
theorem cell32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h
  simp only [bytesW_length, Width.bytes] at h
  exact h

/-- A written 32-bit array is its bytes. -/
theorem words32_region : ∀ (vs : List (BitVec 32)) (L : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    (L ↦₃₂* vs) ⊢ memRegion L (4 * vs.length)
  | [], L, _ => by
    rw [pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact Entails.refl _
  | v :: vs, L, hle => by
    rw [List.length_cons] at hle
    have hl : 4 * vs.length ≤ 2 ^ 64 := by omega
    rw [pointsToWords32_cons, show (v :: vs).length = vs.length + 1 from rfl,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length from by omega,
      memRegion_split L 4 (4 * vs.length) (by omega)]
    exact sepConj_mono (cell32_region L v) (words32_region vs (L + 4#64) hl)

/-- A written 64-bit array is its bytes. -/
theorem words64_region : ∀ (vs : List (BitVec 64)) (L : BitVec 64), 8 * vs.length ≤ 2 ^ 64 →
    (L ↦₆₄* vs) ⊢ memRegion L (8 * vs.length)
  | [], L, _ => by
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact Entails.refl _
  | v :: vs, L, hle => by
    rw [List.length_cons] at hle
    have hl : 8 * vs.length ≤ 2 ^ 64 := by omega
    rw [pointsToWords64_cons, show (v :: vs).length = vs.length + 1 from rfl,
      show 8 * (vs.length + 1) = 8 + 8 * vs.length from by omega,
      memRegion_split L 8 (8 * vs.length) (by omega)]
    exact sepConj_mono (pointsTo64_memRegion L v) (words64_region vs (L + 8#64) hl)

end ConLecheX86.Prove.F11.Cells233
