import ConLecheX86.F2.Prove.Kept.SecondXCode
import ConLecheX86.F2.Prove.Kept.SecondUse
import ConLecheX86.Prove.Cap16.ZeroSide.Seen
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Prove.Kept
open ConLecheX86.Model.FormSets (Sets count setOf)
open ConLecheX86.Prove.Cap16.ZeroSide.Seen (words_app)

namespace ConLecheX86.F2.Prove.Kept.SecondX

theorem and_sets (n : Nat) : 4 * n &&& 134217696 = 32 * (n / 8 % 4194304) := by
  have e1 : (134217696 : Nat) = 4194303 <<< 5 := by decide
  have e2 : (n / 8 % 4194304) = (n / 8) &&& 4194303 := (Nat.and_two_pow_sub_one_eq_mod _ 22).symm
  rw [e2, e1, Nat.mul_comm 32, show (n / 8 &&& 4194303) * 32 = (n / 8 &&& 4194303) <<< 5 by rw [Nat.shiftLeft_eq]]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_and]
  by_cases hi : 5 ≤ i
  · have h1 : (4 * n).testBit i = (n / 8).testBit (i - 5) := by
      obtain ⟨j, rfl⟩ : ∃ j, i = 5 + j := ⟨i - 5, by lia⟩
      rw [show 5 + j - 5 = j by lia, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, show 4 * n / 2 ^ 5 = n / 8 by lia]
    rw [h1]; simp [hi]
  · simp [hi]

theorem set_addr {r b : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) : b + (r * 4#64 + 20992#64 &&& 134217696#64) = b + BitVec.ofNat 64 (8 * (4 * setOf h)) := by
  have e : r * 4#64 + 20992#64 &&& 134217696#64 = BitVec.ofNat 64 (8 * (4 * setOf h)) := by
    apply BitVec.eq_of_toNat_eq
    have hq := ConLecheX86.Model.FormSets.setOf_lt h
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_mul, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [show (h * (4 % 2 ^ 64) % 2 ^ 64 + 20992 % 2 ^ 64) % 2 ^ 64 = 4 * (h + 5248) by lia, show 134217696 % 2 ^ 64 = 134217696 by decide, and_sets]
    have h4 : setOf h = (h / 8 + 656) % 4194304 := ConLecheX86.Model.FormSets.setOf_eq h
    have h6 : (h + 5248) / 8 = h / 8 + 656 := by lia
    have h5 : count = 4194304 := rfl
    have e3 : 32 * ((h / 8 + 656) % 4194304) = 8 * (4 * setOf h) := by lia
    rw [h6, e3]
    exact (Nat.mod_eq_of_lt (by lia)).symm
  rw [e]

theorem four_cells (b w0 w1 w2 w3 : BitVec 64) (xs ys : List (BitVec 64)) :
    (b ↦₆₄* (xs ++ (w0 :: w1 :: w2 :: w3 :: ys))) = ((b ↦₆₄* xs) ∗ ((b + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄ w0) ∗ ((b + BitVec.ofNat 64 (8 * xs.length) + 8#64) ↦₆₄ w1) ∗
      ((b + BitVec.ofNat 64 (8 * xs.length) + 16#64) ↦₆₄ w2) ∗ ((b + BitVec.ofNat 64 (8 * xs.length) + 24#64) ↦₆₄ w3) ∗ ((b + BitVec.ofNat 64 (8 * xs.length) + 32#64) ↦₆₄* ys)) := by
  rw [words_app]
  simp only [pointsToWords64_cons, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem set_list {ws : List (BitVec 64)} {p : Nat} (hp : p + 4 ≤ ws.length) :
    ws = ws.take p ++ (ws.getD p 0#64 :: ws.getD (p + 1) 0#64 :: ws.getD (p + 2) 0#64 :: ws.getD (p + 3) 0#64 :: ws.drop (p + 4)) := by
  have g : ∀ i, (h : i < ws.length) → ws.getD i 0#64 = ws[i] := fun i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  rw [g p (by lia), g (p + 1) (by lia), g (p + 2) (by lia), g (p + 3) (by lia)]
  conv => lhs; rw [← List.take_append_drop p ws]
  rw [List.drop_eq_getElem_cons (by lia : p < ws.length), List.drop_eq_getElem_cons (by lia : p + 1 < ws.length), List.drop_eq_getElem_cons (by lia : p + 1 + 1 < ws.length),
    List.drop_eq_getElem_cons (by lia : p + 1 + 1 + 1 < ws.length)]

theorem set_cells (b : BitVec 64) {ws : List (BitVec 64)} {p : Nat} (hp : p + 4 ≤ ws.length) :
    (b ↦₆₄* ws) = ((b ↦₆₄* ws.take p) ∗ ((b + BitVec.ofNat 64 (8 * p)) ↦₆₄ ws.getD p 0#64) ∗ ((b + BitVec.ofNat 64 (8 * p) + 8#64) ↦₆₄ ws.getD (p + 1) 0#64) ∗
      ((b + BitVec.ofNat 64 (8 * p) + 16#64) ↦₆₄ ws.getD (p + 2) 0#64) ∗ ((b + BitVec.ofNat 64 (8 * p) + 24#64) ↦₆₄ ws.getD (p + 3) 0#64) ∗
      ((b + BitVec.ofNat 64 (8 * p) + 32#64) ↦₆₄* ws.drop (p + 4))) := by
  have hl : (ws.take p).length = p := by rw [List.length_take]; lia
  have e := four_cells b (ws.getD p 0#64) (ws.getD (p + 1) 0#64) (ws.getD (p + 2) 0#64) (ws.getD (p + 3) 0#64) (ws.take p) (ws.drop (p + 4))
  rw [← set_list hp, hl] at e
  exact e

theorem push_cells (b w : BitVec 64) {ws : List (BitVec 64)} {p : Nat} (hp : p + 4 ≤ ws.length) :
    (b ↦₆₄* pushW ws p w) = ((b ↦₆₄* ws.take p) ∗ ((b + BitVec.ofNat 64 (8 * p)) ↦₆₄ w) ∗ ((b + BitVec.ofNat 64 (8 * p) + 8#64) ↦₆₄ ws.getD p 0#64) ∗
      ((b + BitVec.ofNat 64 (8 * p) + 16#64) ↦₆₄ ws.getD (p + 1) 0#64) ∗ ((b + BitVec.ofNat 64 (8 * p) + 24#64) ↦₆₄ ws.getD (p + 2) 0#64) ∗
      ((b + BitVec.ofNat 64 (8 * p) + 32#64) ↦₆₄* ws.drop (p + 4))) := by
  have hl : (ws.take p).length = p := by rw [List.length_take]; lia
  have e := four_cells b w (ws.getD p 0#64) (ws.getD (p + 1) 0#64) (ws.getD (p + 2) 0#64) (ws.take p) (ws.drop (p + 4))
  rw [hl] at e
  exact e

theorem half_cells (a w : BitVec 64) : (a ↦₆₄ w) = ((a ↦₃₂ w.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ w.extractLsb' 32 32)) := pointsTo64_halves a w

theorem lo_nat (w : BitVec 64) : (w.extractLsb' 0 32).toNat = lo32 w := by simp [X86WP.Heap.fld]

theorem hi_nat (w : BitVec 64) : (BitVec.setWidth 64 (w.extractLsb' 32 32)).toNat = hi32 w := by
  have := w.isLt
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, X86WP.Heap.fld, Nat.shiftRight_eq_div_pow]
  lia

theorem half_eq {w r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) : w.extractLsb' 0 32 = BitVec.setWidth 32 r ↔ lo32 w = h := by
  rw [← BitVec.toNat_inj, lo_nat, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hh]

theorem place_word {h v : Nat} {r c : BitVec 64} (hr : r.toNat = h) (hh : h < 2 ^ 32) (hc : c.toNat % 2 ^ 32 = v) : (c <<< 32) ||| r = placeW h v := by
  unfold placeW
  apply BitVec.eq_of_toNat_eq
  have hv : v < 2 ^ 32 := by rw [← hc]; exact Nat.mod_lt _ (by decide)
  have e : (c <<< 32).toNat = 2 ^ 32 * v := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hc]; lia
  rw [BitVec.toNat_or, e, hr, ← Nat.two_pow_add_eq_or_of_lt hh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  lia

end ConLecheX86.F2.Prove.Kept.SecondX
