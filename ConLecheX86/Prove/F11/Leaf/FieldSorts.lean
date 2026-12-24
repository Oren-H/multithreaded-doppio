import ConLecheX86.Prove.F11.Leaf.FieldSortsModel
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.KOut
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf

namespace ConLecheX86.Prove.F11.Leaf.FieldSorts

/-! ## Small lemmas -/

theorem area_split72 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 72#64) 72 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 72) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- The three local words at `16`, `24`, `32` of the frame (`b` the loop's `rsp`), as one region of 24 bytes. -/
theorem locals_split (b : BitVec 64) (hb : b.toNat + 72 < 2 ^ 64) :
    memRegion (b + 16#64) 24 = memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 := by
  rw [show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : b + 16#64 + BitVec.ofNat 64 8 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 24#64 + BitVec.ofNat 64 8 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]

/-- One cell of 8 bytes taken off the bottom of a region. -/
theorem split8 {a a' : BitVec 64} {n m : Nat} (hm : m = 8 + n) (ha : a + 8#64 = a') (h : 8 + n ≤ 2 ^ 64) :
    memRegion a m = memRegion a 8 ∗ memRegion a' n := by
  subst hm; rw [memRegion_split a 8 n h, ← ha]

/-- The whole frame of 72 bytes below the return cell and the stack area below it: the stack area at the return. -/
theorem ret_mem72 {m : DataMem} {b lo ra v1 v2 v3 v4 X mw : BitVec 64} {A B C R : SepProp}
    (h72 : lo.toNat ≤ b.toNat) (hb : b.toNat + 80 ≤ 2 ^ 64)
    (hm : m ⊨ (((b + 72#64) ↦₆₄ ra) ∗ ((b + 64#64) ↦₆₄ v1) ∗ ((b + 56#64) ↦₆₄ v2) ∗ ((b + 48#64) ↦₆₄ v3) ∗
      ((b + 40#64) ↦₆₄ v4) ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      ((b + 8#64) ↦₆₄ X) ∗ (b ↦₆₄ mw)) ∗ ((A ∗ B ∗ C ∗ memRegion lo (b.toNat - lo.toNat)) ∗ R)) :
    m ⊨ memRegion (b + 72#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 72#64).toNat - lo.toNat)) ∗ R) := by
  have hbt : (b + 72#64).toNat = b.toNat + 72 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion lo ((b + 72#64).toNat - lo.toNat) = memRegion lo (b.toNat - lo.toNat) ∗
      memRegion b 72 := by
    rw [hbt, show b.toNat + 72 - lo.toNat = (b.toNat - lo.toNat) + 72 by lia,
      memRegion_split lo _ 72 (by lia)]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := lo.isLt
    lia
  have hcells : memRegion b 72 = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 ∗
      memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8 := by
    rw [split8 (a := b) (a' := b + 8#64) (m := 72) (n := 64) rfl rfl (by decide),
      split8 (a := b + 8#64) (a' := b + 16#64) (m := 64) (n := 56) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
      split8 (a := b + 16#64) (a' := b + 24#64) (m := 56) (n := 48) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
      split8 (a := b + 24#64) (a' := b + 32#64) (m := 48) (n := 40) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
      split8 (a := b + 32#64) (a' := b + 40#64) (m := 40) (n := 32) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
      split8 (a := b + 40#64) (a' := b + 48#64) (m := 32) (n := 24) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
      split8 (a := b + 48#64) (a' := b + 56#64) (m := 24) (n := 16) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide),
      split8 (a := b + 56#64) (a' := b + 64#64) (m := 16) (n := 8) rfl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide)]
  rw [hsplit, hcells]
  have hw : (((b + 72#64) ↦₆₄ ra) ∗ ((b + 64#64) ↦₆₄ v1) ∗ ((b + 56#64) ↦₆₄ v2) ∗ ((b + 48#64) ↦₆₄ v3) ∗
      ((b + 40#64) ↦₆₄ v4) ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      ((b + 8#64) ↦₆₄ X) ∗ (b ↦₆₄ mw)) ⊢
      (memRegion (b + 72#64) 8 ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 48#64) 8 ∗
      memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 8#64) 8 ∗ memRegion b 8) :=
    sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))))))
  have hm' := SepProp.Satisfies.mono (sepConj_mono_left hw) hm
  refine SepProp.Satisfies.mono ?_ hm'
  xent

/-- The index of an `fvar` node of a well-formed store is below `2^32` (`WF.fits`). -/
theorem fvar_idx_lt {st : Store} (hwf : st.WF) {h i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    i < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have := hwf.fits h ent he
  rw [hn] at this
  simpa [Node.fits] using this

/-- The outcomes of `xa c p` are those of `c`. -/
theorem out_xa {α : Type} {c : Contract α} {p : α → MachineData → Prop} {d : Nat} {x : α} {R : SepProp}
    {ra : Int64} {t : MachineData} {st : MachineState} (h : c.Outcome d x R ra t st) :
    (xa c p).Outcome d x R ra t st := h

/-- The low byte of the mode word: `isProp | large << 1`. -/
theorem mode_low (x : FieldA) :
    BitVec.setWidth 8 (BitVec.ofNat 64 x.modeWord) = BitVec.ofNat 8 (x.isProp.toNat + 2 * x.large.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, FieldA.modeWord, Nat.reducePow]
  have h1 := Bool.toNat_le x.isProp
  have h2 := Bool.toNat_le x.large
  lia

theorem prop_false {x : FieldA} (h : BitVec.setWidth 8 (BitVec.ofNat 64 x.modeWord) &&& 1#8 = 0#8) :
    x.isProp = false := by
  rw [mode_low] at h
  cases hp : x.isProp <;> cases hl : x.large <;> simp only [hp, hl] at h <;> first | rfl | exact absurd h (by decide)

theorem prop_true {x : FieldA} (h : (BitVec.setWidth 8 (BitVec.ofNat 64 x.modeWord) &&& 1#8 == 0#8) = false) :
    x.isProp = true := by
  rw [mode_low] at h
  cases hp : x.isProp <;> cases hl : x.large <;> simp only [hp, hl] at h <;> first | rfl | exact absurd h (by decide)

theorem large_false {x : FieldA} (h : BitVec.setWidth 8 (BitVec.ofNat 64 x.modeWord) &&& 2#8 = 0#8) :
    x.large = false := by
  rw [mode_low] at h
  cases hp : x.isProp <;> cases hl : x.large <;> simp only [hp, hl] at h <;> first | rfl | exact absurd h (by decide)

theorem large_true {x : FieldA} (h : (BitVec.setWidth 8 (BitVec.ofNat 64 x.modeWord) &&& 2#8 == 0#8) = false) :
    x.large = true := by
  rw [mode_low] at h
  cases hp : x.isProp <;> cases hl : x.large <;> simp only [hp, hl] at h <;> first | rfl | exact absurd h (by decide)

/-- The high half of the mode word: the number of indices. -/
theorem mode_hi (x : FieldA) (h : x.idx.length < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.modeWord >>> 32))).toNat = x.idx.length := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    FieldA.modeWord, Nat.reducePow]
  have h1 := Bool.toNat_le x.isProp
  have h2 := Bool.toNat_le x.large
  lia

/-- `eax = 1` is the code of `some true`. -/
theorem ob_true {ob : Option Bool} {r : BitVec 64} (h : (BitVec.setWidth 32 r).toNat = ob3K ob)
    (h1 : BitVec.setWidth 32 r = 1#32) : ob = some true := by
  rw [h1] at h
  cases ob with
  | none => simp [ob3K] at h
  | some b => cases b <;> simp [ob3K] at h ⊢

/-- A cell of 8 bytes given back as a region. -/
theorem weaken_cell {m : DataMem} {P Q : SepProp} {a v : BitVec 64} (hm : m ⊨ P) (h : P ⊢ (a ↦₆₄ v) ∗ Q) :
    m ⊨ memRegion a 8 ∗ Q :=
  SepProp.Satisfies.mono (SepProp.entails_trans h (sepConj_mono_left (pointsTo64_memRegion a v))) hm

/-! ## The invariant -/

section Regions

variable [XHost] (T : TierI) (c nd : Nat)

/-! ## The entry -/

/-! ## The loop head -/

/-! ## The field's type: `infer`, `ensure_sort`, the level check -/

end Regions

/-! ## The theorem -/

end ConLecheX86.Prove.F11.Leaf.FieldSorts
