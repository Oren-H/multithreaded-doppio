import ConLecheX86.Prove.F11.Nest.ROForms
import X86WP.Tactic

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F11.Nest.Frame

open ConLecheX86.Prove.F11.Nest (frame4)

variable [XHost]

/-! ## The general forms -/

omit [XHost] in
/-- The `b`-relative offsets of the four saved words and of the base, from `b + (m + 32)`. -/
theorem offs (b : BitVec 64) (m : Nat) :
    b + BitVec.ofNat 64 (m + 32) - 8#64 = b + BitVec.ofNat 64 (m + 24) ∧
    b + BitVec.ofNat 64 (m + 32) - 16#64 = b + BitVec.ofNat 64 (m + 16) ∧
    b + BitVec.ofNat 64 (m + 32) - 24#64 = b + BitVec.ofNat 64 (m + 8) ∧
    b + BitVec.ofNat 64 (m + 32) - 32#64 = b + BitVec.ofNat 64 m ∧
    b + BitVec.ofNat 64 (m + 32) - BitVec.ofNat 64 (m + 32) = b := by
  refine ⟨?_, ?_, ?_, ?_, BitVec.add_sub_cancel _ _⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The stack area split into the frame's five parts (the slot bytes, the four saved words) and the area below
(`ROForms.frame4`). -/
theorem frameM {lo r : BitVec 64} {m : Nat} (h : lo.toNat + (m + 32) ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 (m + 32)) m ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - BitVec.ofNat 64 (m + 32)).toNat - lo.toNat))))) :=
  frame4 h

omit [XHost] in
/-- The whole frame (`m + 32` bytes) taken off the top of the stack area. -/
theorem area_splitM {lo r : BitVec 64} {m : Nat} (h : lo.toNat + (m + 32) ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 (m + 32)) (m + 32) ∗
        memRegion lo ((r - BitVec.ofNat 64 (m + 32)).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := m + 32) h]
  have hr := r.isLt
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **The memory at the return**: the frame given back to the stack area, the return cell apart. -/
theorem ret_memM {m : Nat} {μ : DataMem} {r lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (hf : lo.toNat + (m + 32) ≤ r.toNat)
    (hm : μ ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗
      ((r - 32#64) ↦₆₄ v4) ∗ memRegion (r - BitVec.ofNat 64 (m + 32)) m ∗
      memRegion lo ((r - BitVec.ofNat 64 (m + 32)).toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    μ ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frameM hf]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-- `ret_memM` in the frame's `b`-relative form. -/
theorem ret_mem_bM {m : Nat} {μ : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (hf : lo.toNat + (m + 32) ≤ (b + BitVec.ofNat 64 (m + 32)).toNat)
    (hm : μ ⊨ ((b + BitVec.ofNat 64 (m + 32)) ↦₆₄ ra) ∗ ((b + BitVec.ofNat 64 (m + 24)) ↦₆₄ v1) ∗
      ((b + BitVec.ofNat 64 (m + 16)) ↦₆₄ v2) ∗ ((b + BitVec.ofNat 64 (m + 8)) ↦₆₄ v3) ∗
      ((b + BitVec.ofNat 64 m) ↦₆₄ v4) ∗ memRegion b m ∗ memRegion lo (b.toNat - lo.toNat) ∗
      A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    μ ⊨ memRegion (b + BitVec.ofNat 64 (m + 32)) 8 ∗
      ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo ((b + BitVec.ofNat 64 (m + 32)).toNat - lo.toNat)) ∗ R) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := offs b m
  have h := @ret_memM _ m μ (b + BitVec.ofNat 64 (m + 32)) lo ra v1 v2 v3 v4 A B C D E R hf
  rw [e1, e2, e3, e4, e5] at h
  exact h hm

/-! ## The 72-byte frame: four pushes and `subq $40` (`ib_nest_fields`, `ib_nest_cont_key`) -/

/-- `ret_mem72` in the frame's `b`-relative form. -/
theorem ret_mem_b72 {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (h72 : lo.toNat + 72 ≤ (b + 72#64).toNat)
    (hm : m ⊨ ((b + 72#64) ↦₆₄ ra) ∗ ((b + 64#64) ↦₆₄ v1) ∗ ((b + 56#64) ↦₆₄ v2) ∗ ((b + 48#64) ↦₆₄ v3) ∗
      ((b + 40#64) ↦₆₄ v4) ∗ memRegion b 40 ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    m ⊨ memRegion (b + 72#64) 8 ∗ ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo ((b + 72#64).toNat - lo.toNat)) ∗ R) :=
  ret_mem_bM (m := 40) h72 hm

/-- The 104 bytes of the frame, out of the stack area. -/
theorem frame104 {lo r : BitVec 64} (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 104#64) 72 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 104#64).toNat - lo.toNat))))) :=
  frameM (m := 72) h

/-- `ret_mem104` in the frame's `b`-relative form. -/
theorem ret_mem_b104 {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (h104 : lo.toNat + 104 ≤ (b + 104#64).toNat)
    (hm : m ⊨ ((b + 104#64) ↦₆₄ ra) ∗ ((b + 96#64) ↦₆₄ v1) ∗ ((b + 88#64) ↦₆₄ v2) ∗ ((b + 80#64) ↦₆₄ v3) ∗
      ((b + 72#64) ↦₆₄ v4) ∗ memRegion b 72 ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    m ⊨ memRegion (b + 104#64) 8 ∗ ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo ((b + 104#64).toNat - lo.toNat)) ∗ R) :=
  ret_mem_bM (m := 72) h104 hm

/-! ## The 232-byte frame: four pushes and `subq $200` (`ib_nest_frame`) -/

omit [XHost] in
/-- The 232 bytes of the frame taken off the top of the stack area. -/
theorem area_split232 {lo r : BitVec 64} (h : lo.toNat + 232 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 232) 232 ∗ memRegion lo ((r - 232#64).toNat - lo.toNat) :=
  area_splitM (m := 200) h

/-- `ret_mem232` in the frame's `b`-relative form. -/
theorem ret_mem_b232 {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (h232 : lo.toNat + 232 ≤ (b + 232#64).toNat)
    (hm : m ⊨ ((b + 232#64) ↦₆₄ ra) ∗ ((b + 224#64) ↦₆₄ v1) ∗ ((b + 216#64) ↦₆₄ v2) ∗
      ((b + 208#64) ↦₆₄ v3) ∗ ((b + 200#64) ↦₆₄ v4) ∗ memRegion b 200 ∗ memRegion lo (b.toNat - lo.toNat) ∗
      A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    m ⊨ memRegion (b + 232#64) 8 ∗ ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo ((b + 232#64).toNat - lo.toNat)) ∗ R) :=
  ret_mem_bM (m := 200) h232 hm

end ConLecheX86.Prove.F11.Nest.Frame
