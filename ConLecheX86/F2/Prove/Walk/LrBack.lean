import ConLecheX86.F2.Prove.Walk.GoMCuts

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.Walk.GoM (frame3 frame5)

namespace ConLecheX86.F2.Prove.Walk.Lr

theorem room_back (r : BitVec 64) (w1 w0 : BitVec 64) {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    ((r - 32#64) ↦₆₄ w1) ∗ ((r - 40#64) ↦₆₄ w0) ∗ memRegion (r - 40#64 - BitVec.ofNat 64 (dd - 40)) (dd - 40) ⊢
      memRegion (r - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) := by
  have e1 : r - 40#64 - BitVec.ofNat 64 (dd - 40) = r - 24#64 - BitVec.ofNat 64 (dd - 24) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have e2 : r - 24#64 - BitVec.ofNat 64 (dd - 24) + BitVec.ofNat 64 (dd - 40) = r - 40#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have e3 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, show dd - 24 = (dd - 40) + (8 + 8) by lia, memRegion_split _ (dd - 40) (8 + 8) (by lia),
    show dd - 40 + (8 + 8) = dd - 24 by lia, e2, memRegion_split (r - 40#64) 8 8 (by lia), e3]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
  rw [sepConj_comm, sepConj_assoc, sepConj_comm]
  rw [sepConj_assoc]
  refine sepConj_mono_right ?_
  rw [sepConj_comm]
  exact entails_refl _

/-- **The frame of a compound arm is the frame of `out`.** -/
theorem frame_back (r ra key sa bx w1 w0 : BitVec 64) {dd : Nat} (h40 : 40 ≤ dd) (hd : dd < 2 ^ 64) :
    frame5 r ra key sa bx w1 w0 dd ⊢ frame3 r ra key sa bx dd := by
  simp only [frame5, frame3]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (room_back r w1 w0 h40 hd))))

end ConLecheX86.F2.Prove.Walk.Lr
