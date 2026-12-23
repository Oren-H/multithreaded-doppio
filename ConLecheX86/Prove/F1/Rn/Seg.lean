import ConLecheX86.Prove.F1.Rn.RnIds
import ConLecheX86.Pilot.WordArrays
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F1.Rn

def segOut (T : List (BitVec 32)) (W : List (BitVec 64)) (a n : Nat) : List (BitVec 64) :=
  W.take a ++ ((W.drop a).take n).map (wordOf T) ++ W.drop (a + n)

theorem segOut_length {T : List (BitVec 32)} {W : List (BitVec 64)} {a n : Nat} (h : a + n ≤ W.length) :
    (segOut T W a n).length = W.length := by
  simp only [segOut, List.length_append, List.length_take, List.length_map, List.length_drop]; omega

/-- **A word of the result**: replaced inside the part, unchanged outside. -/
theorem segOut_getD {T : List (BitVec 32)} {W : List (BitVec 64)} {a n : Nat} (h : a + n ≤ W.length) (j : Nat) :
    (segOut T W a n).getD j 0#64 =
      if a ≤ j ∧ j < a + n then wordOf T (W.getD j 0#64) else W.getD j 0#64 := by
  have h1 : (W.take a).length = a := by rw [List.length_take]; omega
  have h2 : (((W.drop a).take n).map (wordOf T)).length = n := by
    rw [List.length_map, List.length_take, List.length_drop]; omega
  simp only [segOut, List.getD_eq_getElem?_getD]
  by_cases hj : j < a
  · rw [ite_eq_right (by omega), List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj]
  · by_cases hj2 : j < a + n
    · rw [ite_eq_left ⟨by omega, hj2⟩, List.append_assoc, List.getElem?_append_right (by omega), h1,
        List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_take_of_lt (by omega),
        List.getElem?_drop, show a + (j - a) = j by omega, List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [ite_eq_right (by omega), List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append,
        h1, h2, List.getElem?_drop, show a + n + (j - (a + n)) = j by omega]

/-- The ghost value: the kind and its table, the array's address and words, the part. -/
structure SegArgs where
  k : Nat
  T : List (BitVec 32)
  b : BitVec 64
  W : List (BitVec 64)
  a : Nat
  n : Nat

variable [XHost]

/-- **`rn_ids`' contract on a part of an array.** -/
def segC : Contract SegArgs where
  pre y t := ConLecheX86.Prove.Store.pointsToWords32 (tabAt t.regs.r14.toBitVec y.k) y.T ∗ (y.b ↦₆₄* y.W)
  args y t := t.regs.rdi.toBitVec = y.b + BitVec.ofNat 64 (8 * y.a) ∧ t.regs.rsi.toBitVec.toNat = y.n ∧
    t.regs.rdx.toBitVec = BitVec.ofNat 64 y.k ∧ 1 ≤ y.k ∧ y.k ≤ 3 ∧ y.T.length = tabLen ∧
    y.a + y.n ≤ y.W.length ∧ y.n < 2 ^ 61
  post y t _ := ConLecheX86.Prove.Store.pointsToWords32 (tabAt t.regs.r14.toBitVec y.k) y.T ∗
    (y.b ↦₆₄* segOut y.T y.W y.a y.n)
  ends _ _ _ _ := False
  acc y t := RdOK (tabAt t.regs.r14.toBitVec y.k) (4 * tabLen) ∧
    WrOK (y.b + BitVec.ofNat 64 (8 * y.a)) (8 * y.n)

/-- `rn_ids` meets the contract on a part (the rest of the array in the frame). -/
theorem seg_meets (h : RnIds.rnIdsC.Meets 0 (Kraken.Labels.label! "rn_ids")) :
    segC.Meets 0 (Kraken.Labels.label! "rn_ids") := by
  refine h.refine (fun y t m R hargs hacc _ => ?_)
  obtain ⟨hdi, hsi, hdx, hk1, hk3, hT, hle, h32⟩ := hargs
  have hl : ((y.W.drop y.a).take y.n).length = y.n := by rw [List.length_take, List.length_drop]; omega
  have hta : (y.W.take y.a).length = y.a := by rw [List.length_take]; omega
  have hW : y.W = y.W.take y.a ++ ((y.W.drop y.a).take y.n ++ y.W.drop (y.a + y.n)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  refine ⟨⟨y.k, y.T, (y.W.drop y.a).take y.n⟩, (y.b ↦₆₄* y.W.take y.a) ∗
      ((y.b + BitVec.ofNat 64 (8 * y.a) + BitVec.ofNat 64 (8 * y.n)) ↦₆₄* y.W.drop (y.a + y.n)), ?_,
    ⟨by rw [hsi]; exact hl.symm, hdx, hk1, hk3, hT, by rw [hl]; exact h32⟩, ⟨hacc.1, ?_⟩, ?_, fun _ h => h, fun _ _ h => h⟩
  · simp only [segC, RnIds.rnIdsC]
    conv => lhs; rw [hW]
    rw [ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append, hta, hl, hdi]
    xent
  · show WrOK t.regs.rdi.toBitVec (8 * ((y.W.drop y.a).take y.n).length)
    rw [hl, hdi]; exact hacc.2
  · intro s
    simp only [segC, RnIds.rnIdsC, segOut]
    rw [List.append_assoc, ConLecheX86.WordArrays.pointsToWords64_append,
      ConLecheX86.WordArrays.pointsToWords64_append, hta, List.length_map, hl, hdi]
    xent

end ConLecheX86.Prove.F1.Rn
