import ConLecheX86.F2.Prove.Walk.WnMemo
import ConLecheX86.Pilot.WordArrays
import X86WP.Mech.Conseq
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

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

/-- The place's two words as the text addresses them, `Y` its offset. -/
theorem table_open {S Y : BitVec 64} {wn : List (BitVec 64)} {j : Nat} (h : 2 * j + 1 < wn.length) (hY : Y = BitVec.ofNat 64 (16 * j)) :
    ((S + oWn) ↦₆₄* wn) = ((S + Y + 278921216#64) ↦₆₄ wn.getD (2 * j) 0#64) ∗ ((S + Y + 278921224#64) ↦₆₄ wn.getD (2 * j + 1) 0#64) ∗
      wnHole (S + oWn) wn j := by
  rw [table_place _ h, hY]
  have e1 : S + oWn + BitVec.ofNat 64 (16 * j) = S + BitVec.ofNat 64 (16 * j) + 278921216#64 := by unfold oWn; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : S + oWn + BitVec.ofNat 64 (16 * j + 8) = S + BitVec.ofNat 64 (16 * j) + 278921224#64 := by
    unfold oWn; rw [BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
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
theorem table_put {S Y : BitVec 64} {wn : List (BitVec 64)} {j : Nat} (h : 2 * j + 1 < wn.length) (hY : Y = BitVec.ofNat 64 (16 * j)) (key : BitVec 64)
    (res : BitVec 32) :
    ((S + oWn) ↦₆₄* nPut wn j key res) = ((S + Y + 278921216#64) ↦₆₄ key) ∗ ((S + Y + 278921224#64) ↦₆₄ putW (wn.getD (2 * j + 1) 0#64) 0 .W32 res) ∗
      wnHole (S + oWn) wn j := by
  rw [table_open (by rw [length_nPut]; exact h) hY, wnHole_put]
  have e1 : (nPut wn j key res).getD (2 * j) 0#64 = key := by
    simp only [nPut, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
    simp [show ¬ (2 * j + 1 = 2 * j) by lia, show 2 * j < wn.length by lia]
  have e2 : (nPut wn j key res).getD (2 * j + 1) 0#64 = putW (wn.getD (2 * j + 1) 0#64) 0 .W32 res := by
    simp only [nPut, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
    simp [show ¬ (2 * j = 2 * j + 1) by lia, h]
  rw [e1, e2]

end ConLecheX86.F2.Prove.Walk.Wn
