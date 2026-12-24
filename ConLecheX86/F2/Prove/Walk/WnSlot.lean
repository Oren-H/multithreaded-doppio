import ConLecheX86.F2.Prove.Walk.WnPut
import ConLecheX86.Pilot.WordArrays
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open ConLecheX86.Hand.Kept (wnStep)

namespace ConLecheX86.F2.Prove.Walk.Wn

/-- The table without the place `j`. -/
def wnHole (A : BitVec 64) (wn : List (BitVec 64)) (j : Nat) : SepProp :=
  (A ↦₆₄* wn.take (2 * j)) ∗ ((A + BitVec.ofNat 64 (16 * j + 16)) ↦₆₄* wn.drop (2 * j + 2))

theorem table_place (A : BitVec 64) {wn : List (BitVec 64)} {j : Nat} (h : 2 * j + 1 < wn.length) :
    (A ↦₆₄* wn) = ((A + BitVec.ofNat 64 (16 * j)) ↦₆₄ wn.getD (2 * j) 0#64) ∗ ((A + BitVec.ofNat 64 (16 * j + 8)) ↦₆₄ wn.getD (2 * j + 1) 0#64) ∗ wnHole A wn j := by
  have e : wn = wn.take (2 * j) ++ (wn.getD (2 * j) 0#64 :: wn.getD (2 * j + 1) 0#64 :: wn.drop (2 * j + 2)) := by
    conv => lhs; rw [← List.take_append_drop (2 * j) wn]
    congr 1
    rw [List.drop_eq_getElem_cons (by lia), List.drop_eq_getElem_cons (by lia)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 * j < wn.length by lia), List.getElem?_eq_getElem h, Option.getD_some]
  have hl : (wn.take (2 * j)).length = 2 * j := by rw [List.length_take]; lia
  conv => lhs; rw [e]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, hl, pointsToWords64_cons, pointsToWords64_cons, wnHole,
    show 8 * (2 * j) = 16 * j by lia, BitVec.add_assoc, BitVec.add_assoc]
  rw [show BitVec.ofNat 64 (16 * j) + 8#64 = BitVec.ofNat 64 (16 * j + 8) by rw [← BitVec.ofNat_add_ofNat],
    show BitVec.ofNat 64 (16 * j + 8) + 8#64 = BitVec.ofNat 64 (16 * j + 16) by rw [show 16 * j + 16 = 16 * j + 8 + 8 by lia, ← BitVec.ofNat_add_ofNat (16 * j + 8) 8]]
  ac_rfl

theorem eighths (j : Nat) : BitVec.ofNat 64 (2 * j) * 8#64 = BitVec.ofNat 64 (16 * j) := by
  rw [show 16 * j = 2 * j * 8 by lia, BitVec.ofNat_mul (2 * j) 8]

/-- The place's two words as the text addresses them, `Y` its offset. -/
theorem table_open {S Y : BitVec 64} {wn : List (BitVec 64)} {j : Nat} (h : 2 * j + 1 < wn.length) (hY : Y = BitVec.ofNat 64 (2 * j)) :
    ((S + oWn) ↦₆₄* wn) = ((S + Y * 8#64 + 278921216#64) ↦₆₄ wn.getD (2 * j) 0#64) ∗ ((S + Y * 8#64 + 278921224#64) ↦₆₄ wn.getD (2 * j + 1) 0#64) ∗
      wnHole (S + oWn) wn j := by
  rw [table_place _ h, hY]
  have e1 : S + oWn + BitVec.ofNat 64 (16 * j) = S + BitVec.ofNat 64 (2 * j) * 8#64 + 278921216#64 := by rw [eighths]; unfold oWn; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : S + oWn + BitVec.ofNat 64 (16 * j + 8) = S + BitVec.ofNat 64 (2 * j) * 8#64 + 278921224#64 := by
    rw [eighths]; unfold oWn; rw [BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]

/-- A put changes the place alone. -/
theorem wnHole_put (A : BitVec 64) (wn : List (BitVec 64)) (j : Nat) (key : BitVec 64) (res : BitVec 32) : wnHole A (nPut wn j key res) j = wnHole A wn j := by
  have h1 : (nPut wn j key res).take (2 * j) = wn.take (2 * j) := by
    apply List.ext_getElem?
    intro i
    simp only [nPut, List.getElem?_take, List.getElem?_set, List.length_set]
    split
    · rw [ite_eq_right (by lia), ite_eq_right (by lia)]
    · rfl
  have h2 : (nPut wn j key res).drop (2 * j + 2) = wn.drop (2 * j + 2) := by
    apply List.ext_getElem?
    intro i
    simp only [nPut, List.getElem?_drop, List.getElem?_set, List.length_set]
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  unfold wnHole
  rw [h1, h2]

/-- The table behind a put, by the place. -/
theorem table_put {S Y : BitVec 64} {wn : List (BitVec 64)} {j : Nat} (h : 2 * j + 1 < wn.length) (hY : Y = BitVec.ofNat 64 (2 * j)) (key : BitVec 64)
    (res : BitVec 32) :
    ((S + oWn) ↦₆₄* nPut wn j key res) = ((S + Y * 8#64 + 278921216#64) ↦₆₄ key) ∗ ((S + Y * 8#64 + 278921224#64) ↦₆₄ putW (wn.getD (2 * j + 1) 0#64) 0 .W32 res) ∗
      wnHole (S + oWn) wn j := by
  rw [table_open (by rw [length_nPut]; exact h) hY, wnHole_put]
  have e1 : (nPut wn j key res).getD (2 * j) 0#64 = key := by
    simp only [nPut, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
    simp [show ¬ (2 * j + 1 = 2 * j) by lia, show 2 * j < wn.length by lia]
  have e2 : (nPut wn j key res).getD (2 * j + 1) 0#64 = putW (wn.getD (2 * j + 1) 0#64) 0 .W32 res := by
    simp only [nPut, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
    simp [show ¬ (2 * j = 2 * j + 1) by lia, h]
  rw [e1, e2]

abbrev keyAt (S Y : BitVec 64) : BitVec 64 := S + Y * 8#64 + 278921216#64

abbrev ansAt (S Y : BitVec 64) : BitVec 64 := S + Y * 8#64 + 278921224#64

theorem place_wr [XHost] {S Y : BitVec 64} {j : Nat} (hw : WrOK (S + oWn) (8 * wnWords)) (hj : j < wnSlots) (hY : Y = BitVec.ofNat 64 (2 * j)) :
    WrOK (keyAt S Y) 8 ∧ WrOK (ansAt S Y) 8 := by
  simp only [wnSlots] at hj
  have h0 := hw.sub (16 * j) 8 (by simp only [wnWords, wnSlots]; lia)
  have h1 := hw.sub (16 * j + 8) 8 (by simp only [wnWords, wnSlots]; lia)
  rw [show S + oWn + BitVec.ofNat 64 (16 * j) = S + Y * 8#64 + 278921216#64 by rw [hY, eighths]; unfold oWn; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h0
  rw [show S + oWn + BitVec.ofNat 64 (16 * j + 8) = S + Y * 8#64 + 278921224#64 by rw [hY, eighths, ← BitVec.ofNat_add_ofNat]; unfold oWn; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  exact ⟨h0, h1⟩

theorem out_own (A B C K N H W : SepProp) : (A ∗ B ∗ C ∗ (K ∗ N ∗ H) ∗ W) = K ∗ N ∗ A ∗ B ∗ C ∗ H ∗ W := by ac_rfl

theorem out_far (A B C T K N H : SepProp) : (A ∗ B ∗ C ∗ T ∗ (K ∗ N ∗ H)) = K ∗ N ∗ A ∗ B ∗ C ∗ T ∗ H := by ac_rfl

theorem place_cells [XHost] {S : BitVec 64} {c : NumSt} (hok : NumOK c) (hw : WrOK (S + oWn) (8 * wnWords)) (hwk : WkAcc S) {i : Place} (hi : IsPlace i) :
    WrOK (keyAt S i.off) 8 ∧ WrOK (ansAt S i.off) 8 ∧
      ∃ (k a : BitVec 64) (Z : SepProp), NumCells S c = (keyAt S i.off ↦₆₄ k) ∗ (ansAt S i.off ↦₆₄ a) ∗ Z ∧
        ∀ (e d : Nat) (res : BitVec 32), NumCells S (c.put i e d res) =
          (keyAt S i.off ↦₆₄ keyN e d c.num) ∗ (ansAt S i.off ↦₆₄ putW a 0 .W32 res) ∗ Z := by
  cases i with
  | own j =>
    have hj : j < wnSlots := hi
    have h : 2 * j + 1 < c.wn.length := by rw [hok.len]; simp only [wnWords]; lia
    obtain ⟨w1, w2⟩ := place_wr hw hj rfl
    refine ⟨w1, w2, nKey c.wn j, c.wn.getD (2 * j + 1) 0#64,
      ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ wnStep) ∗ wnHole (S + oWn) c.wn j ∗ WkCells S c.wk, ?_, ?_⟩
    · rw [NumCells, table_open h rfl]; exact out_own ..
    · intro e d res
      show NumCells S { c with wn := nPut c.wn j (keyN e d c.num) res } = _
      rw [NumCells, table_put h rfl]; exact out_own ..
  | far p =>
    have h : IsSlot c.wk.tab p := WkPlace.slot hi hok.wk
    obtain ⟨w1, w2⟩ := hwk.slot hi
    refine ⟨w1, w2, kW c.wk.tab p, aW c.wk.tab p,
      ((S + 3640#64) ↦₃₂ numW c.num) ∗ ((S + 3644#64) ↦₃₂ numW c.old) ∗ ((S + 3648#64) ↦₆₄ wnStep) ∗ ((S + oWn) ↦₆₄* c.wn) ∗ wkRest S c.wk p, ?_, ?_⟩
    · rw [NumCells, wkCells_open S h]; exact out_far ..
    · intro e d res
      show NumCells S { c with wk := { c.wk with tab := putKA c.wk.tab p (keyN e d c.num) (ansW (aW c.wk.tab p) res) } } = _
      rw [NumCells, wkCells_put S h]; exact out_far ..

end ConLecheX86.F2.Prove.Walk.Wn
