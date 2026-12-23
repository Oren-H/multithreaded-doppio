import ConLecheX86.F2.Prove.Nat.View

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86 ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.View

theorem limbsAt_succ (us : List (BitVec 32)) (i k : Nat) :
    limbsAt us i (k + 1) = u64At us i :: limbsAt us (i + 2) k := by
  unfold limbsAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [List.cons.injEq]
  refine ⟨by rw [Nat.mul_zero, Nat.add_zero], ?_⟩
  apply List.map_congr_left
  intro j _
  show u64At us (i + 2 * (j + 1)) = u64At us (i + 2 + 2 * j)
  rw [show i + 2 * (j + 1) = i + 2 + 2 * j by omega]

theorem addr8_succ (A : BitVec 64) (k : Nat) :
    A + 8#64 + BitVec.ofNat 64 (8 * k) = A + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **Units `i .. i + 2 k` of a unit list from `A` are the `k` 64-bit words `limbsAt us i k`.** -/
theorem words32_drop_limbs (us : List (BitVec 32)) : ∀ (k i : Nat) (A : BitVec 64), i + 2 * k ≤ us.length →
    X86WP.Heap.pointsToWords32 A (us.drop i) =
      ((A ↦₆₄* limbsAt us i k) ∗ X86WP.Heap.pointsToWords32 (A + BitVec.ofNat 64 (8 * k)) (us.drop (i + 2 * k)))
  | 0, i, A, _ => by
    simp only [limbsAt_zero, X86WP.Heap.pointsToWords64_nil, emp_sepConj, Nat.mul_zero, Nat.add_zero]
    rw [show A + BitVec.ofNat 64 0 = A from BitVec.add_zero A]
  | k + 1, i, A, h => by
    have h0 : i < us.length := by omega
    have h1 : i + 1 < us.length := by omega
    have d0 : us.drop i = us[i] :: us.drop (i + 1) := List.drop_eq_getElem_cons h0
    have d1 : us.drop (i + 1) = us[i + 1] :: us.drop (i + 2) := List.drop_eq_getElem_cons h1
    have g0 : us.getD i 0#32 = us[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
    have g1 : us.getD (i + 1) 0#32 = us[i + 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    have ec : i + 2 + 2 * k = i + 2 * (k + 1) := by omega
    rw [d0, d1, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, WordsU.addr_pair,
      words32_drop_limbs us k (i + 2) (A + 8#64) (by omega), limbsAt_succ, X86WP.Heap.pointsToWords64_cons,
      X86WP.Heap.pointsTo64_halves, WordsU.u64At_lo, WordsU.u64At_hi, g0, g1, addr8_succ, ec]
    simp only [sepConj_assoc]

/-- **The arena around the limbs of `nat_view`**: the units before `i`, the `k` 64-bit words from unit `i`, the
units after `i + 2 k`. -/
theorem arena_limbs (B : BitVec 64) (us : List (BitVec 32)) (i k : Nat) (h : i + 2 * k ≤ us.length) :
    X86WP.Heap.pointsToWords32 B us = (X86WP.Heap.pointsToWords32 B (us.take i) ∗
      (((B + BitVec.ofNat 64 (4 * i)) ↦₆₄* limbsAt us i k) ∗
        X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (8 * k))
          (us.drop (i + 2 * k)))) := by
  conv => lhs; rw [← List.take_append_drop i us]
  rw [X86WP.Heap.WordList.words32_append, List.length_take, Nat.min_eq_left (by omega),
    words32_drop_limbs us k i _ h]

theorem noRO_words32U (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons]; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

theorem noRO_words32R (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

theorem noRO_store2 (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  unfold StoreCells2 HotCellsLam2 HotCellsPi2 HotCells HotCellsApp2
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo32 _ _ |
    exact SepProp.NoRO.pointsToWords64 _ _ |
    exact noRO_words32U _ _ | exact noRO_words32R _ _ | refine SepProp.NoRO.sepConj ?_ ?_)

/-- The limbs `nat_view` names are readable. -/
theorem slice_rd2 [XHost] {B : BitVec 64} {us : List (BitVec 32)} {i k : Nat} (hB : X86WP.WrOK B (4 * us.length))
    (hik : i + 2 * k ≤ us.length) (hus : us.length ≤ 2 ^ 32) :
    X86WP.RdOK (B + BitVec.ofNat 64 (4 * i)) (8 * (limbsAt us i k).length) :=
  X86WP.RdOK.within_wr hB (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, limbsAt_length]
    omega)

end ConLecheX86.F2.Prove.Nat.View
