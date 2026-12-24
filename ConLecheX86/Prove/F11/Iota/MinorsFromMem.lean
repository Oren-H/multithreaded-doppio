import ConLecheX86.Prove.F11.Iota.MinorsFromModel
import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.Prove.F10.PrepWords

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.F11.Iota.MinorsFrom

/-! ## Words and u32 cells -/

/-- The u32 cells of a word list, low half first. -/
def unpair64 : List (BitVec 64) → List (BitVec 32)
  | w :: r => w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: unpair64 r
  | [] => []

/-- Two u32 cells as one word (an odd last cell is dropped). -/
def pair32 : List (BitVec 32) → List (BitVec 64)
  | x :: y :: r => (y ++ x) :: pair32 r
  | _ => []

theorem unpair64_length : ∀ ws : List (BitVec 64), (unpair64 ws).length = 2 * ws.length
  | [] => rfl
  | w :: r => by simp only [unpair64, List.length_cons, unpair64_length r]; lia

theorem pair32_length : ∀ (cs : List (BitVec 32)), (pair32 cs).length = cs.length / 2
  | [] => rfl
  | [_] => by simp [pair32]
  | x :: y :: r => by simp only [pair32, List.length_cons, pair32_length r]; lia

theorem words64_unpair : ∀ (ws : List (BitVec 64)) (a : BitVec 64),
    (a ↦₆₄* ws) = X86WP.Heap.pointsToWords32 a (unpair64 ws)
  | [], a => rfl
  | w :: r, a => by
    rw [pointsToWords64_cons, unpair64, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons,
      pointsTo64_halves, sepConj_assoc, show a + 4#64 + 4#64 = a + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), words64_unpair r]

theorem words32_pair : ∀ (cs : List (BitVec 32)) (a : BitVec 64), cs.length % 2 = 0 →
    X86WP.Heap.pointsToWords32 a cs = (a ↦₆₄* pair32 cs)
  | [], a, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: r, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, ← sepConj_assoc,
      ConLecheX86.Prove.Store.cells32_pair, pair32, pointsToWords64_cons,
      show a + 4#64 + 4#64 = a + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      words32_pair r (a + 8#64) (by simp only [List.length_cons] at h; lia)]

theorem unpair_getD : ∀ (ws : List (BitVec 64)) (k : Nat), k < 2 * ws.length →
    ((unpair64 ws).getD k 0#32).toNat = segU32 ws k
  | [], k, h => by simp at h
  | w :: r, k, h => by
    rcases k with _ | _ | k
    · simp only [unpair64, List.getD_cons_zero, segU32, Nat.zero_div, Nat.zero_mod, Nat.mul_zero,
        BitVec.ushiftRight_zero, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    · simp only [unpair64, List.getD_cons_succ, List.getD_cons_zero, segU32, BitVec.extractLsb'_toNat,
        BitVec.toNat_ushiftRight]
      rfl
    · have ih := unpair_getD r k (by simp only [List.length_cons] at h; lia)
      simp only [unpair64, List.getD_cons_succ]
      rw [ih]
      unfold segU32
      have e1 : (k + 1 + 1) / 2 = k / 2 + 1 := by lia
      have e2 : (k + 1 + 1) % 2 = k % 2 := by lia
      rw [e1, e2, List.getD_cons_succ]

theorem segU32_pair : ∀ (cs : List (BitVec 32)) (k : Nat), k < cs.length → cs.length % 2 = 0 →
    segU32 (pair32 cs) k = (cs.getD k 0#32).toNat
  | [], k, h, _ => by simp at h
  | [_], _, _, h => by simp at h
  | x :: y :: r, k, h, he => by
    rcases k with _ | _ | k
    · simp only [pair32, segU32, Nat.zero_div, List.getD_cons_zero, Nat.zero_mod, Nat.mul_zero,
        BitVec.ushiftRight_zero, BitVec.toNat_append]
      have hx := x.isLt
      rw [Nat.shiftLeft_eq, Nat.or_mod_two_pow, Nat.mul_mod_left, Nat.zero_or, Nat.mod_eq_of_lt hx]
    · simp only [pair32, segU32, List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_ushiftRight]
      have hx := x.isLt
      have hy := y.isLt
      rw [show (0 + 1) / 2 = 0 from rfl, List.getD_cons_zero, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hx,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mod_eq_of_lt hy]
    · have ih := segU32_pair r k (by simp only [List.length_cons] at h; lia)
        (by simp only [List.length_cons] at he; lia)
      simp only [pair32, List.getD_cons_succ]
      rw [← ih]
      unfold segU32
      have e1 : (k + 1 + 1) / 2 = k / 2 + 1 := by lia
      have e2 : (k + 1 + 1) % 2 = k % 2 := by lia
      rw [e1, e2, List.getD_cons_succ]

/-! ## The segment split at a u32 list's address -/

/-- The segment `base ↦₆₄* ws` as u32 cells, cut at the cell `k0` of the address `r` (`r = base + 4 k0`). -/
theorem pre_split (base r : BitVec 64) (ws : List (BitVec 64)) (k0 : Nat) (hk : k0 ≤ 2 * ws.length)
    (hr : r.toNat = base.toNat + 4 * k0) :
    (base ↦₆₄* ws) = X86WP.Heap.pointsToWords32 base ((unpair64 ws).take k0) ∗
      X86WP.Heap.pointsToWords32 r ((unpair64 ws).drop k0) := by
  rw [words64_unpair]
  conv => lhs; rw [← List.take_append_drop k0 (unpair64 ws)]
  rw [X86WP.Heap.WordList.words32_append, List.length_take, unpair64_length, Nat.min_eq_left hk]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hr]
  have := r.isLt
  rw [Nat.mod_eq_of_lt (a := 4 * k0) (by lia), Nat.mod_eq_of_lt (by lia)]

/-- The u32 cell `q` from `P` on is the list's handle `q` (`segU32` at the cell `k0 + q`). -/
theorem drop_getD (ws : List (BitVec 64)) (k0 q : Nat) (h : k0 + q < 2 * ws.length) :
    (((unpair64 ws).drop k0).getD q 0#32).toNat = segU32 ws (k0 + q) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  exact unpair_getD ws (k0 + q) h

/-! ## The frame of seven words seen from the loop's `rsp` -/

theorem frame7s {lo r : BitVec 64} (h : lo.toNat + 56 ≤ (r + 56#64).toNat) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗ (memRegion (r + 40#64) 8 ∗
        (memRegion (r + 48#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))))) := by
  rw [ConLecheX86.Prove.F11.G4.P2.frame7 h]
  have e1 : r + 56#64 - 56#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 56#64 - 48#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 56#64 - 40#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 56#64 - 32#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 56#64 - 24#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 56#64 - 16#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 56#64 - 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

end ConLecheX86.Prove.F11.Iota.MinorsFrom
