import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.Prove.F9.ResolveC
import ConLecheX86.Prove.F11.G2.Forms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons words32RO_append)

namespace ConLecheX86.Compose.Bridge.B14

/-! ## A read-only word list as its u32 halves -/

/-- A read-only 64-bit cell is its two read-only u32 halves. -/
theorem pts64RO_halves (a w : BitVec 64) :
    (a ↦₆₄ᵣ w) = (a ↦₃₂ᵣ w.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ w.extractLsb' 32 32) := by
  rw [pointsTo64RO_eq_pointsToBytesRO, ConLecheX86.Prove.F9.Pin.unpack64_split, pointsToBytesRO_append,
    pointsTo32RO_eq_pointsToBytesRO, pointsTo32RO_eq_pointsToBytesRO, unpack32_length]

/-- **A read-only word list is its read-only u32 halves.** -/
theorem words64RO_halves (a : BitVec 64) (ws : List (BitVec 64)) :
    (a ↦₆₄ᵣ* ws) = (a ↦₃₂ᵣ* ConLecheX86.Prove.F9.Pin.halves ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [pointsToWords64RO_cons, ConLecheX86.Prove.F9.Pin.halves_cons, pointsToWords32RO_cons,
      pointsToWords32RO_cons, pts64RO_halves, ih, ConLecheX86.Prove.F9.Pin.add4_add4, sepConj_assoc]

/-! ## The counted list's words and its u32 cells -/

/-- KCallees' `u32At` is cell `i` of the halves. -/
theorem u32At_toNat (lw : List (BitVec 64)) (i : Nat) :
    (u32At lw i).toNat = ((ConLecheX86.Prove.F9.Pin.halves lw).getD i 0#32).toNat := by
  have hh := ConLecheX86.Prove.F9.Pin.halves_getD lw 0 i
  rw [show 2 * 0 + i = i by omega] at hh
  rw [hh]
  show (u32At lw i).toNat = (lw.getD (0 + i / 2) 0#64).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32
  rw [Nat.zero_add]
  unfold u32At
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · simp only [h0, ite_true, lo32, BitVec.toNat_setWidth, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · simp only [h1, show (1 : Nat) ≠ 0 by decide, ite_false, hi32, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_one]

theorem getD_eq_getElem' {l : List (BitVec 32)} {i : Nat} (h : i < l.length) : l.getD i 0#32 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem halves_len {lps : List Handle} {lw : List (BitVec 64)} (hl : LpsAt lps lw) :
    lps.length + 1 ≤ (ConLecheX86.Prove.F9.Pin.halves lw).length := by
  rw [ConLecheX86.Prove.F9.Pin.halves_length, hl.1]; omega

theorem lps_lt {lps : List Handle} {lw : List (BitVec 64)} (hl : LpsAt lps lw) : lps.length < 2 ^ 32 := by
  rw [← hl.2.1]; exact (u32At lw 0).isLt

theorem halves_getElem_toNat (lw : List (BitVec 64)) (i : Nat)
    (h : i < (ConLecheX86.Prove.F9.Pin.halves lw).length) :
    ((ConLecheX86.Prove.F9.Pin.halves lw)[i]).toNat = (u32At lw i).toNat := by
  rw [u32At_toNat, getD_eq_getElem' h]

/-- **The first `n + 1` halves are the count and the names.** -/
theorem halves_take {lps : List Handle} {lw : List (BitVec 64)} (hl : LpsAt lps lw) (vs : List (BitVec 32))
    (hvs : vs.map BitVec.toNat = lps) :
    (ConLecheX86.Prove.F9.Pin.halves lw).take (lps.length + 1) = BitVec.ofNat 32 lps.length :: vs := by
  have hlen := halves_len hl
  have hvl : vs.length = lps.length := by rw [← hvs, List.length_map]
  apply List.ext_getElem
  · rw [List.length_take, List.length_cons, hvl]; omega
  · intro i h1 h2
    rw [List.getElem_take]
    rcases i with _ | j
    · rw [List.getElem_cons_zero]
      apply BitVec.eq_of_toNat_eq
      rw [halves_getElem_toNat, hl.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lps_lt hl)]
    · rw [List.getElem_cons_succ]
      apply BitVec.eq_of_toNat_eq
      have hj : j < lps.length := by rw [List.length_cons, hvl] at h2; omega
      rw [halves_getElem_toNat, hl.2.2 j hj]
      subst hvs
      rw [List.getElem_map]

/-- The names as u32 cells: halves `1 .. n`. -/
def namesOf (lps : List Handle) (lw : List (BitVec 64)) : List (BitVec 32) :=
  ((ConLecheX86.Prove.F9.Pin.halves lw).drop 1).take lps.length

theorem namesOf_map {lps : List Handle} {lw : List (BitVec 64)} (hl : LpsAt lps lw) :
    (namesOf lps lw).map BitVec.toNat = lps := by
  have hlen := halves_len hl
  apply List.ext_getElem
  · rw [List.length_map, namesOf, List.length_take, List.length_drop]; omega
  · intro j h1 h2
    simp only [namesOf, List.getElem_map, List.getElem_take, List.getElem_drop]
    rw [halves_getElem_toNat]
    (try rw [show 1 + j = j + 1 by omega])
    exact hl.2.2 j h2

/-- The u32 cells of the words after the counted list (the high half of the last word, or nothing). -/
def lpsRest (L : BitVec 64) (lps : List Handle) (lw : List (BitVec 64)) : SepProp :=
  (L + BitVec.ofNat 64 (4 * (lps.length + 1))) ↦₃₂ᵣ* (ConLecheX86.Prove.F9.Pin.halves lw).drop (lps.length + 1)

theorem words_split (L : BitVec 64) {lps : List Handle} {lw : List (BitVec 64)} (hl : LpsAt lps lw) :
    (L ↦₆₄ᵣ* lw) = (L ↦₃₂ᵣ* (ConLecheX86.Prove.F9.Pin.halves lw).take (lps.length + 1)) ∗ lpsRest L lps lw := by
  rw [words64RO_halves, lpsRest]
  have e := words32RO_append L ((ConLecheX86.Prove.F9.Pin.halves lw).take (lps.length + 1))
    ((ConLecheX86.Prove.F9.Pin.halves lw).drop (lps.length + 1))
  rw [List.take_append_drop, List.length_take_of_le (halves_len hl)] at e
  exact e

variable [XHost]

/-- **A counted list's words are `LpsRO` and the rest.** -/
theorem lps_split {L : BitVec 64} {lps : List Handle} {lw : List (BitVec 64)} (hl : LpsAt lps lw)
    (hrd : RdOK L (4 * (lps.length + 1))) :
    (L ↦₆₄ᵣ* lw) ⊢ LpsRO L lps ∗ lpsRest L lps lw := by
  rw [words_split L hl, halves_take hl (namesOf lps lw) (namesOf_map hl)]
  refine sepConj_mono_left ?_
  delta LpsRO
  exact Entails.sepExists_right (namesOf lps lw) (pure_intro ⟨namesOf_map hl, lps_lt hl, hrd⟩)

/-- **`LpsRO` and the rest are the counted list's words.** -/
theorem lps_join {L : BitVec 64} {lps : List Handle} {lw : List (BitVec 64)} (hl : LpsAt lps lw) :
    LpsRO L lps ∗ lpsRest L lps lw ⊢ (L ↦₆₄ᵣ* lw) := by
  rw [words_split L hl]
  delta LpsRO
  rw [sepExists_sepConj]
  refine sepExists_elim fun vs => ?_
  rw [sepConj_assoc]
  refine pure_elim fun hp => ?_
  exact Entails.of_eq (by rw [halves_take hl vs hp.1])

theorem roacc_mem {R : RO} (h : ROAcc R) {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ R) :
    RdOK c.1 (8 * c.2.length) := by
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1
    · exact ih h2 hc

/-- The counted list of a record of the chunks is readable. -/
theorem lps_rdok {R : RO} {L : BitVec 64} {lps : List Handle} {lw : List (BitVec 64)} (hacc : ROAcc R)
    (hin : InRO R L lw) (hl : LpsAt lps lw) : RdOK L (4 * (lps.length + 1)) := by
  obtain ⟨c, hc, o, hL, hle, -⟩ := hin
  have h1 := (roacc_mem hacc hc).sub (8 * o) (4 * (lps.length + 1)) (by rw [hl.1] at hle; omega)
  rw [← hL] at h1
  exact h1

/-- The chunks give `LpsRO` and keep themselves, beside the rest. -/
theorem chunks_take {R : RO} {L : BitVec 64} {lps : List Handle} {lw : List (BitVec 64)} (hin : InRO R L lw)
    (hl : LpsAt lps lw) (hrd : RdOK L (4 * (lps.length + 1))) :
    ROCells R ⊢ LpsRO L lps ∗ (ROCells R ∗ lpsRest L lps lw) := by
  exact entails_trans (ro_take hin) (entails_trans (sepConj_mono_right (lps_split hl hrd))
    (Entails.of_eq (sepConj_left_comm _ _ _)))

/-- `LpsRO` and the rest given back to the chunks. -/
theorem chunks_give {R : RO} {L : BitVec 64} {lps : List Handle} {lw : List (BitVec 64)} (hin : InRO R L lw)
    (hl : LpsAt lps lw) :
    LpsRO L lps ∗ (ROCells R ∗ lpsRest L lps lw) ⊢ ROCells R := by
  exact entails_trans (Entails.of_eq (sepConj_left_comm _ _ _))
    (entails_trans (sepConj_mono_right (lps_join hl)) (ro_give hin))

end ConLecheX86.Compose.Bridge.B14
