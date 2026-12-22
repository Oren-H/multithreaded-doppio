module

import Init

@[expose] public section

namespace X86WP.Fold

theorem add_add_fold {n : Nat} (x a b c : BitVec n) (h : a + b = c) : x + a + b = x + c := by
  rw [BitVec.add_assoc, h]

theorem add_sub_fold {n : Nat} (x a b c : BitVec n) (h : a - b = c) : x + a - b = x + c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem sub_add_fold {n : Nat} (x a b c : BitVec n) (h : b - a = c) : x - a + b = x + c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-a) b]

theorem sub_sub_fold {n : Nat} (x a b c : BitVec n) (h : a + b = c) : x - a - b = x - c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.neg_add, BitVec.sub_eq_add_neg]

theorem add_neg_fold {n : Nat} (x a c : BitVec n) (h : -a = c) : x + a = x - c := by
  rw [← h, BitVec.sub_eq_add_neg, BitVec.neg_neg]

theorem sub_neg_fold {n : Nat} (x a c : BitVec n) (h : -a = c) : x - a = x + c := by
  rw [← h, BitVec.sub_eq_add_neg]

theorem add_zero_fold {n : Nat} (x z : BitVec n) (h : z = 0#n) : x + z = x := by
  rw [h, BitVec.add_zero]

theorem sub_zero_fold {n : Nat} (x z : BitVec n) (h : z = 0#n) : x - z = x := by
  rw [h, BitVec.sub_zero]

/-- A masked shift count is below the width (`(cl.take 8).toNat &&& 63 < 64`; w-sem, w-g36). -/
theorem land_lt (x m k : Nat) (h : m < k) : x &&& m < k := Nat.lt_of_le_of_lt Nat.and_le_right h

end X86WP.Fold
