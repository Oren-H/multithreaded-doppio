import ConLecheX86.F2.Prove.F7.Mask.MaskC
import ConLecheX86.F2.Prove.F7.Mask.WalkModel
import ConLecheX86.F2.Models.Head.MaskUse
import ConLecheX86.Hand.Kept.FrXs

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.MaskTop

open ConLecheX86.F2.Prove.F7.Mask (YBelow walkM RowOK)

/-! ## The four ways -/

section Model

variable {fe : EnvV} {W m : Nat} {σ σ1 : RState}

/-- The table's word for `W` before `m` arguments. -/
def wordAt (σ : RState) (W m : Nat) : BitVec 64 := σ.hm.mask.getD (maskIx W m) 0#64

/-- The word names `W` and `m`. -/
def Hit (σ : RState) (W m : Nat) : Prop := (wordAt σ W m).toNat % 2 ^ 32 = W ∧ (wordAt σ W m).toNat / 2 ^ 59 = m

/-- The state with another room. -/
def roomed (σ : RState) (r : Nat) : RState := { σ with hm := { σ.hm with room := r } }

/-- The word put for the number `y`. -/
def maskPut (σ : RState) (W m y : Nat) : RState :=
  if σ.store.resBit W then { σ with hm := { σ.hm with mask := σ.hm.mask.set (maskIx W m) (BitVec.ofNat 64 (y * 2 ^ 32 + W)) } } else σ

/-- The number that a walk's answer gives. -/
def yOf (b : Bool) (w : MW) (m : Nat) : Nat := (if b then rowW w.row else maskNone) + m * 2 ^ 27

theorem modify_run (f : RState → RState) (σ : RState) : (modify f : RM PUnit) σ = .ok (⟨⟩, f σ) := rfl

theorem m_hit (h : Hit σ W m) : projMaskHF2 fe W m σ = .ok ((wordAt σ W m).toNat / 2 ^ 32, σ) := by
  unfold projMaskHF2
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl]
  dsimp only
  rw [ite_eq_left (show (σ.hm.mask.getD (maskIx W m) 0#64).toNat % 2 ^ 32 = W ∧ (σ.hm.mask.getD (maskIx W m) 0#64).toNat / 2 ^ 59 = m from h)]
  rfl

theorem m_open (h : ¬ Hit σ W m) (h0 : σ.store.lbr W ≠ 0) : projMaskHF2 fe W m σ = .ok (maskNone, σ) := by
  unfold projMaskHF2
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl]
  dsimp only
  rw [ite_eq_right (show ¬ ((σ.hm.mask.getD (maskIx W m) 0#64).toNat % 2 ^ 32 = W ∧ (σ.hm.mask.getD (maskIx W m) 0#64).toNat / 2 ^ 59 = m) from h),
    RM.bind_ok (show lbrM W σ = .ok (σ.store.lbr W, σ) from rfl), ite_eq_left h0]
  rfl

theorem m_room (h : ¬ Hit σ W m) (h0 : σ.store.lbr W = 0) (hr : σ.hm.room < maskArea) : projMaskHF2 fe W m σ = .ok (maskNone, σ) := by
  unfold projMaskHF2
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl]
  dsimp only
  rw [ite_eq_right (show ¬ ((σ.hm.mask.getD (maskIx W m) 0#64).toNat % 2 ^ 32 = W ∧ (σ.hm.mask.getD (maskIx W m) 0#64).toNat / 2 ^ 59 = m) from h),
    RM.bind_ok (show lbrM W σ = .ok (σ.store.lbr W, σ) from rfl), ite_eq_right (fun h => h h0), RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_left hr]
  rfl

/-- A walk without an answer for want of a kept one: nothing is kept. -/
theorem m_wait {w : MW} (h : ¬ Hit σ W m) (h0 : σ.store.lbr W = 0) (hr : ¬ σ.hm.room < maskArea)
    (hw : maskWalkHF2 fe W m (roomed σ (σ.hm.room - maskArea)) = .ok ((false, w), σ1)) (hq : w.wait = true) :
    projMaskHF2 fe W m σ = .ok (maskNone, roomed σ1 (σ1.hm.room + maskArea)) := by
  unfold projMaskHF2
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl]
  dsimp only
  rw [ite_eq_right (show ¬ ((σ.hm.mask.getD (maskIx W m) 0#64).toNat % 2 ^ 32 = W ∧ (σ.hm.mask.getD (maskIx W m) 0#64).toNat / 2 ^ 59 = m) from h),
    RM.bind_ok (show lbrM W σ = .ok (σ.store.lbr W, σ) from rfl), ite_eq_right (fun h => h h0), RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_right hr,
    RM.bind_ok (modify_run _ σ)]
  simp only [roomed] at hw ⊢
  rw [RM.bind_ok hw]
  dsimp only
  rw [RM.bind_ok (modify_run _ σ1)]
  rw [ite_eq_left (by rw [hq]; rfl)]
  rfl

/-- Any other walk: its number is the answer, and is put. -/
theorem m_walk {b : Bool} {w : MW} (h : ¬ Hit σ W m) (h0 : σ.store.lbr W = 0) (hr : ¬ σ.hm.room < maskArea)
    (hw : maskWalkHF2 fe W m (roomed σ (σ.hm.room - maskArea)) = .ok ((b, w), σ1)) (hq : (!b && w.wait) = false) :
    projMaskHF2 fe W m σ = .ok (yOf b w m, maskPut (roomed σ1 (σ1.hm.room + maskArea)) W m (yOf b w m)) := by
  unfold projMaskHF2
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl]
  dsimp only
  rw [ite_eq_right (show ¬ ((σ.hm.mask.getD (maskIx W m) 0#64).toNat % 2 ^ 32 = W ∧ (σ.hm.mask.getD (maskIx W m) 0#64).toNat / 2 ^ 59 = m) from h),
    RM.bind_ok (show lbrM W σ = .ok (σ.store.lbr W, σ) from rfl), ite_eq_right (fun h => h h0), RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_right hr,
    RM.bind_ok (modify_run _ σ)]
  simp only [roomed] at hw ⊢
  rw [RM.bind_ok hw]
  dsimp only
  rw [RM.bind_ok (modify_run _ σ1)]
  rw [ite_eq_right (by rw [hq]; exact Bool.false_ne_true)]
  rfl

/-- The walk that `proj_mask` makes is the walk's model before `m` open arguments. -/
theorem walk_eq {A : BitVec 64} {ws : List (BitVec 64)} (hm : 1 ≤ m) (σ : RState) :
    maskWalkHF2 fe W m σ = walkM maskLevels fe ⟨A, ws, m, ⟨0, [], maskSteps, false⟩, W, [], m⟩ σ := by
  unfold maskWalkHF2 walkM
  rw [ite_eq_right (show ¬ m = 0 by omega)]

end Model

/-! ## The numbers -/

/-- A row that is said names what `YBelow` says. -/
theorem yBelow_of_row {y m : Nat} {r : List Nat} (h : rowR y = some r) (hr : ∀ j ∈ r, j < m) (ht : y % 2 ^ 24 < 16 ^ (y / 2 ^ 24 % 8)) : YBelow y m := by
  intro h7
  refine ⟨fun i hi => ?_, ht⟩
  unfold rowR at h
  rw [ite_eq_right h7] at h
  refine hr _ ?_
  rw [← Option.some.inj h]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem yBelow_none (m k : Nat) : YBelow (maskNone + k * 2 ^ 27) m := by
  intro h7
  exact absurd (by unfold maskNone; omega) h7

/-- The number of a row has its digits alone below bit 24. -/
theorem row_top {r : List Nat} {m : Nat} (hr : ∀ j ∈ r, j < 16) (hl : r.length ≤ 6) :
    (rowW r + m * 2 ^ 27) % 2 ^ 24 < 16 ^ ((rowW r + m * 2 ^ 27) / 2 ^ 24 % 8) := by
  have hlt := row_lt r hr
  have h6 : 16 ^ r.length ≤ 16 ^ 6 := Nat.pow_le_pow_right (by decide) hl
  have e6 : (16 : Nat) ^ 6 = 2 ^ 24 := by decide
  rw [e6] at h6
  have hc : (rowW r + m * 2 ^ 27) / 2 ^ 24 % 8 = r.length := by unfold rowW; omega
  have hz : (rowW r + m * 2 ^ 27) % 2 ^ 24 = r.foldr (fun j n => j + 16 * n) 0 := by unfold rowW; omega
  rw [hc, hz]
  exact hlt

theorem num_lt {c m : Nat} (hc : c < 2 ^ 27) (hm : m ≤ 16) : c + m * 2 ^ 27 < 2 ^ 32 ∧ (c + m * 2 ^ 27) / 2 ^ 27 = m := by omega

/-- What stands below `m`: a row of at most six numbers below 16, or the mark of no answer. -/
theorem low_lt {b : Bool} {w : MW} {m : Nat} (hm : m ≤ 16) (hr : b = true → RowOK m w.row) : (if b then rowW w.row else maskNone) < 2 ^ 27 := by
  cases b with
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    unfold maskNone
    decide
  | true =>
    obtain ⟨-, h6, hj⟩ := hr rfl
    rw [ite_eq_left rfl]
    exact rowW_lt (fun j h => Nat.lt_of_lt_of_le (hj j h) hm) h6

/-- The number of a walk: its row's arguments are below `m`, and `m` stands at bit 27. -/
theorem yOf_ok {b : Bool} {w : MW} {m : Nat} (hm : m ≤ 16) (hr : b = true → RowOK m w.row) :
    yOf b w m < 2 ^ 32 ∧ yOf b w m / 2 ^ 27 = m ∧ YBelow (yOf b w m) m := by
  obtain ⟨h1, h2⟩ := num_lt (low_lt hm hr) hm
  refine ⟨h1, h2, ?_⟩
  cases b with
  | false =>
    unfold yOf
    rw [ite_eq_right Bool.false_ne_true]
    exact yBelow_none m m
  | true =>
    obtain ⟨-, h6, hj⟩ := hr rfl
    unfold yOf
    rw [ite_eq_left rfl]
    exact yBelow_of_row (rowR_word (fun j h => Nat.lt_of_lt_of_le (hj j h) hm) h6) hj (row_top (fun j h => Nat.lt_of_lt_of_le (hj j h) hm) h6)

/-- A word of the table, read. -/
theorem word_below {x : BitVec 64} {m : Nat} (h : ConLecheX86.Hand.Kept.FrXs.RowBelow x) (hm : x.toNat / 2 ^ 59 = m) : YBelow (x.toNat / 2 ^ 32) m := by
  intro h7
  have e : x.toNat / 2 ^ 32 / 2 ^ 24 % 8 = x.toNat / 2 ^ 56 % 8 := by rw [Nat.div_div_eq_div_mul]
  rw [e] at h7 ⊢
  rw [← hm]
  exact h h7

/-- The word that is put. -/
theorem put_word {y W m : Nat} (hy : y < 2 ^ 32) (hW : W < 2 ^ 32) (hm : y / 2 ^ 27 = m) (h : YBelow y m) :
    (BitVec.ofNat 64 (y * 2 ^ 32 + W)).toNat = y * 2 ^ 32 + W ∧ ConLecheX86.Hand.Kept.FrXs.RowBelow (BitVec.ofNat 64 (y * 2 ^ 32 + W)) := by
  have e : (BitVec.ofNat 64 (y * 2 ^ 32 + W)).toNat = y * 2 ^ 32 + W := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨e, ?_⟩
  intro h7
  rw [e] at h7 ⊢
  have e1 : (y * 2 ^ 32 + W) / 2 ^ 32 = y := by omega
  have e2 : (y * 2 ^ 32 + W) / 2 ^ 56 % 8 = y / 2 ^ 24 % 8 := by omega
  have e3 : (y * 2 ^ 32 + W) / 2 ^ 59 = m := by omega
  rw [e2] at h7 ⊢
  rw [e1, e3]
  exact h h7

/-- **The place that the text computes**: the key's product with the factor, its 15 highest bits. -/
theorem mask_place {rs rd : BitVec 64} {W m : Nat} (hs : rs.toNat = m) (hd : rd.toNat = W) (hW : W < 2 ^ 32) (hm : m ≤ 16) :
    (11400714819323198485#64 * (rs <<< 48 ||| rd)) >>> 49 = BitVec.ofNat 64 (maskIx W m) ∧ maskIx W m < 32768 := by
  have h0 : (rs <<< 48 ||| rd) = BitVec.ofNat 64 (m * 2 ^ 48 + W) := by
    have e1 : rs = BitVec.ofNat 64 m := by rw [← hs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e2 : rd = BitVec.ofNat 64 W := by rw [← hd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e3 : rs <<< 48 &&& rd = 0#64 := by
      rw [e1, e2]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases h : i < 48
      · simp [h]
      · have : (BitVec.ofNat 64 W).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hW (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false]
        rw [this, Bool.and_false]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ e3, e1, e2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hix : maskIx W m < 32768 := by
    unfold maskIx
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by decide)) (by decide)
  refine ⟨?_, hix⟩
  rw [h0]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show maskIx W m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m * 2 ^ 48 + W < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 11400714819323198485 < 2 ^ 64 by decide),
    Nat.mul_comm]
  rfl

end ConLecheX86.F2.Prove.F7.MaskTop
