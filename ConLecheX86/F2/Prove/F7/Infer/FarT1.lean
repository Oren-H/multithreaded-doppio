import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.SideWalk

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.F7.Infer

/-- `kr_type_get`'s cells but for T1M's address, mask and slots. -/
def T1Side (S B : BitVec 64) (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) : SepProp :=
  X86WP.Heap.pointsToWords32 B a.us ∗ (XCells S a.xt ∗ TowerCell S a.e) ∗ (((S + 536#64) ↦₆₄ BitVec.ofNat 64 a.n) ∗ ((S + 3888#64) ↦₃₂ BitVec.ofNat 32 a.n)) ∗ (LCells S a.l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 a.l.gen)) ∗
    ((S + 1552#64) ↦₆₄ BitVec.ofNat 64 (61 - a.t1.lg)) ∗ ((S + 1560#64) ↦₆₄ BitVec.ofNat 64 a.t1.count) ∗ ((S + 1568#64) ↦₆₄ BitVec.ofNat 64 a.t1.limit) ∗
    X86WP.Heap.pointsToWords32 a.t1.bbase a.t1.bits

theorem far_t1 (S B : BitVec 64) (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) :
    ConLecheX86.F2.Prove.Kept.TypeGet.Cells S B a = (ConLecheX86.F2.Prove.Kept.KrFarX.FarCells 1536#64 1544#64 S (ConLecheX86.F2.Prove.Kept.SX a.t1) ∗ T1Side S B a) := by
  show (X86WP.Heap.pointsToWords32 B a.us ∗ (XCells S a.xt ∗ TowerCell S a.e) ∗ (((S + 536#64) ↦₆₄ BitVec.ofNat 64 a.n) ∗ ((S + 3888#64) ↦₃₂ BitVec.ofNat 32 a.n)) ∗ (LCells S a.l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 a.l.gen)) ∗
      (((S + 1536#64) ↦₆₄ a.t1.base) ∗ ((S + 1544#64) ↦₆₄ BitVec.ofNat 64 ((a.t1.n - 1) * 8)) ∗ ((S + 1552#64) ↦₆₄ BitVec.ofNat 64 (61 - a.t1.lg)) ∗
        ((S + 1560#64) ↦₆₄ BitVec.ofNat 64 a.t1.count) ∗ ((S + 1568#64) ↦₆₄ BitVec.ofNat 64 a.t1.limit) ∗ (a.t1.base ↦₆₄* a.t1.slots)) ∗ X86WP.Heap.pointsToWords32 a.t1.bbase a.t1.bits) =
    ((((S + 1544#64) ↦₆₄ BitVec.ofNat 64 ((a.t1.n - 1) * 8)) ∗ ((S + 1536#64) ↦₆₄ a.t1.base) ∗ (a.t1.base ↦₆₄* a.t1.slots)) ∗ T1Side S B a)
  unfold T1Side
  ac_rfl

/-- The stack area below a lower stack pointer. -/
theorem area_below [XHost] {lo r q : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ q.toNat) (h2 : q.toNat ≤ r.toNat) : StackArea lo q := by
  obtain ⟨_, hr, hw⟩ := h
  refine ⟨h1, by lia, hw.within ?_⟩
  have := q.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]; lia

/-- **The room of the call at `infer`'s entry**, where nothing is pushed: an 8-byte pad below the return cell, then `kr_far`'s 64 bytes, taken from the stack area below `r`. -/
theorem far_room {S B lo r : BitVec 64} {a : ConLecheX86.F2.Prove.Kept.TypeGet.Args} {F0 : SepProp} (hr : lo.toNat + 72 ≤ r.toNat) :
    (ConLecheX86.F2.Prove.Kept.TypeGet.Cells S B a ∗ (F0 ∗ memRegion lo (r.toNat - lo.toNat))) =
      (memRegion (r - 8#64 - 64#64) 64 ∗ (ConLecheX86.F2.Prove.Kept.KrFarX.FarCells 1536#64 1544#64 S (ConLecheX86.F2.Prove.Kept.SX a.t1) ∗
        (memRegion (r - 8#64) 8 ∗ T1Side S B a ∗ F0 ∗ memRegion lo (r.toNat - 72 - lo.toNat)))) := by
  have h72 : memRegion (r - BitVec.ofNat 64 72) 72 = (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - 64#64) 64) := by
    have h := memRegion_split_top (r := r) (n := 8) (d := 72) (by decide) (by decide)
    rw [h, show r - 8#64 - 64#64 = r - BitVec.ofNat 64 72 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [far_t1, ConLecheX86.F2.Prove.Kept.area_top 72 hr, h72]
  ac_rfl

/-- **The same inside the body**, at a stack pointer whose return slot lies apart: the slot's area below `r`. -/
theorem far_room_in {S B lo r : BitVec 64} {a : ConLecheX86.F2.Prove.Kept.TypeGet.Args} {F0 : SepProp} (hr : lo.toNat + 56 ≤ r.toNat) :
    (ConLecheX86.F2.Prove.Kept.TypeGet.Cells S B a ∗ (F0 ∗ memRegion lo (r.toNat - lo.toNat))) =
      (memRegion (r - 56#64) 56 ∗ (ConLecheX86.F2.Prove.Kept.KrFarX.FarCells 1536#64 1544#64 S (ConLecheX86.F2.Prove.Kept.SX a.t1) ∗
        (T1Side S B a ∗ F0 ∗ memRegion lo (r.toNat - 56 - lo.toNat)))) := by
  rw [far_t1, ConLecheX86.F2.Prove.Kept.area_top 56 hr, show r - BitVec.ofNat 64 56 = r - 56#64 from rfl]
  ac_rfl

end ConLecheX86.F2.Prove.F7.Infer
