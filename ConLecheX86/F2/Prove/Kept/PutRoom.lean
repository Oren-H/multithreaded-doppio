import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.Prove.Kept.CtPut
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells)
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.PutRoom

/-- **The access facts of the larger area.** -/
theorem area_join [XHost] {lo r : BitVec 64} (h : StackArea lo (r - 72#64)) (hs : StackAt 72 r) (hl : lo.toNat + 72 ≤ r.toNat) : StackArea lo (r - 48#64) := by
  have hr := r.isLt
  have e72 : (r - 72#64).toNat = r.toNat - 72 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e48 : (r - 48#64).toNat = r.toNat - 48 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨-, -, h3⟩ := h
  rw [e72] at h3
  refine ⟨by lia, by lia, ?_⟩
  rw [e48]
  intro j hj
  rcases Nat.lt_or_ge j (r.toNat - 72 + 8 - lo.toNat) with h1 | h1
  · exact h3 j h1
  · have h2 := hs.2 (j - (r.toNat - 72 - lo.toNat)) (by lia)
    rw [show (r - BitVec.ofNat 64 72).toNat = r.toNat - 72 from e72, show r.toNat - 72 + (j - (r.toNat - 72 - lo.toNat)) = lo.toNat + j by lia] at h2
    exact h2

/-- **The store's cells with the larger area.** -/
theorem fCells_room {B S : BitVec 64} {x : FArgs} {img : StoreImg2} {r : BitVec 64} (hl : x.lo.toNat + 72 ≤ r.toNat) :
    fCells B S x img (r - 32#64) = (memRegion (r - 72#64) 24 ∗ fCells B S x img (r - 56#64)) := by
  have hr := r.isLt
  have e48 : (r - 32#64 - 16#64).toNat = r.toNat - 48 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e72 : (r - 56#64 - 16#64).toNat = r.toNat - 72 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h := memRegion_split_below (lo := x.lo) (r := r - 32#64 - 16#64) (n := 24) (by lia)
  rw [show r - 32#64 - 16#64 - BitVec.ofNat 64 24 = r - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  simp only [fCells]
  rw [h, e72, e48, show r.toNat - 48 - 24 - x.lo.toNat = r.toNat - 72 - x.lo.toNat by lia]
  ac_rfl

theorem region72 (r : BitVec 64) : memRegion (r - 72#64) 72 = (memRegion (r - 72#64) 24 ∗ memRegion (r - 48#64) 48) := by
  rw [show (72 : Nat) = 24 + 48 from rfl, memRegion_split _ 24 48 (by decide), show r - 72#64 + BitVec.ofNat 64 24 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The pieces of the way through `kr_fresh`. -/
theorem frame72 (r a b : BitVec 64) :
    (memRegion (r - 72#64) 24 ∗ (memRegion (r - 48#64) 16 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ ((r - 16#64) ↦₆₄ a) ∗ ((r - 8#64) ↦₆₄ b))) ⊢ memRegion (r - 72#64) 72 := by
  rw [region72]
  exact sepConj_mono_right (ConLecheX86.Prove.Kept.CtPut.frame48 r a b)

end ConLecheX86.F2.Prove.Kept.PutRoom
