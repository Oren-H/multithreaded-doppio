import ConLecheX86.F2.Prove.Nat.ViewSlice
import ConLecheX86.F2.Prove.Nat.Make

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86 ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Store.BigPlace (limb0)

namespace ConLecheX86.F2.Prove.Nat.View

/-- An operand below unit `n` is the same list in the units before `n`. -/
theorem limbsAt_take {us : List (BitVec 32)} {i k n : Nat} (h : i + 2 * k ≤ n) :
    limbsAt (us.take n) i k = limbsAt us i k := by
  unfold limbsAt
  apply List.map_congr_left
  intro j hj
  have hj' : j < k := List.mem_range.mp hj
  unfold u64At
  have h1 : (us.take n).getD (i + 2 * j + 1) 0 = us.getD (i + 2 * j + 1) 0 := by
    simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt (by omega)]
  have h2 : (us.take n).getD (i + 2 * j) 0 = us.getD (i + 2 * j) 0 := by
    simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt (by omega)]
  rw [h1, h2]

/-- The units of a list of words, low half first. -/
def units (ws : List (BitVec 64)) : List (BitVec 32) :=
  ws.flatMap fun w => [w.extractLsb' 0 32, w.extractLsb' 32 32]

theorem units_length (ws : List (BitVec 64)) : (units ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    show (w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: units ws).length = _
    simp only [List.length_cons, ih]; omega

theorem words_units (a : BitVec 64) (ws : List (BitVec 64)) :
    X86WP.Heap.pointsToWords32 a (units ws) = (a ↦₆₄* ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    have e : units (w :: ws) = w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: units ws := rfl
    rw [e]
    show ((a ↦₃₂ _) ∗ ((a + 4#64) ↦₃₂ _) ∗ X86WP.Heap.pointsToWords32 (a + 4#64 + 4#64) (units ws)) =
      ((a ↦₆₄ w) ∗ ((a + 8#64) ↦₆₄* ws))
    rw [WordsU.addr_pair, ih, X86WP.Heap.pointsTo64_halves, sepConj_assoc]

theorem limbsAt_put (xs ys : List (BitVec 32)) (ws : List (BitVec 64)) :
    limbsAt (xs ++ (units ws ++ ys)) xs.length ws.length = ws := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons, limbsAt_succ]
    have e : xs ++ (units (w :: ws) ++ ys) = (xs ++ [w.extractLsb' 0 32, w.extractLsb' 32 32]) ++ (units ws ++ ys) := by
      simp [units]
    have h2 := ih (xs ++ [w.extractLsb' 0 32, w.extractLsb' 32 32])
    rw [← e] at h2
    rw [show xs.length + 2 = (xs ++ [w.extractLsb' 0 32, w.extractLsb' 32 32]).length by simp, h2]
    congr 1
    have a0 : (xs ++ (units (w :: ws) ++ ys)).getD xs.length 0 = w.extractLsb' 0 32 := by
      simp [units, List.getD_eq_getElem?_getD]
    have a1 : (xs ++ (units (w :: ws) ++ ys)).getD (xs.length + 1) 0 = w.extractLsb' 32 32 := by
      simp [units, List.getD_eq_getElem?_getD]
    unfold u64At
    rw [a0, a1]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h : i < 32
    · simp [h]
    · simp [h, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

/-- Word `j` of a slice. -/
theorem limbsAt_getD (us : List (BitVec 32)) (i k j : Nat) (hj : j < k) :
    (limbsAt us i k).getD j 0#64 = u64At us (i + 2 * j) := by
  have hl : j < (limbsAt us i k).length := by rw [limbsAt_length]; exact hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simp only [limbsAt, List.getElem_map, List.getElem_range]

/-! ## The buffer of `C` words from unit `n` on -/

/-- The arena after the buffer `C` words long at unit `n` was filled with `o'`. -/
def putUs (us : List (BitVec 32)) (n : Nat) (o' : List (BitVec 64)) : List (BitVec 32) :=
  us.take n ++ (units o' ++ us.drop (n + 2 * o'.length))

theorem putUs_length {us : List (BitVec 32)} {n : Nat} {o' : List (BitVec 64)} (h : n + 2 * o'.length ≤ us.length) :
    (putUs us n o').length = us.length := by
  simp only [putUs, List.length_append, List.length_take, List.length_drop, units_length]; omega

theorem putUs_old {us : List (BitVec 32)} {n : Nat} {o' : List (BitVec 64)} (h : n + 2 * o'.length ≤ us.length) {j : Nat}
    (hj : j < n) : (putUs us n o').getD j 0 = us.getD j 0 := by
  have h1 : j < (us.take n).length := by rw [List.length_take]; omega
  simp only [putUs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left h1, List.getElem?_take_of_lt hj]

/-- **The arena with the buffer taken out**: the part below unit `n` (lent to the kernel for its operands), the `C` words
of the buffer, the rest. It is `arena_limbs` with the buffer named as the kernels name theirs. -/
theorem arena_place (B : BitVec 64) (us : List (BitVec 32)) (n C : Nat) (h : n + 2 * C ≤ us.length) :
    X86WP.Heap.pointsToWords32 B us = (X86WP.Heap.pointsToWords32 B (us.take n) ∗
      (((B + BitVec.ofNat 64 (4 * n)) ↦₆₄* limbsAt us n C) ∗
        X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * n) + BitVec.ofNat 64 (8 * C)) (us.drop (n + 2 * C)))) :=
  arena_limbs B us n C h

/-- **The arena with the buffer put back**, the kernel's words `o'` in it. -/
theorem arena_put (B : BitVec 64) (us : List (BitVec 32)) (n : Nat) (o' : List (BitVec 64))
    (h : n + 2 * o'.length ≤ us.length) :
    X86WP.Heap.pointsToWords32 B (putUs us n o') = (X86WP.Heap.pointsToWords32 B (us.take n) ∗
      (((B + BitVec.ofNat 64 (4 * n)) ↦₆₄* o') ∗
        X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * n) + BitVec.ofNat 64 (8 * o'.length))
          (us.drop (n + 2 * o'.length)))) := by
  unfold putUs
  rw [X86WP.Heap.WordList.words32_append, X86WP.Heap.WordList.words32_append, words_units, List.length_take,
    Nat.min_eq_left (by omega), units_length, show 4 * (2 * o'.length) = 8 * o'.length by omega]

/-- The address of unit `n` as `leaq (%r15,%rax,4)` leaves it and as the slices name it. -/
theorem unit_addr (B : BitVec 64) (n : Nat) : B + BitVec.ofNat 64 n * 4#64 = B + BitVec.ofNat 64 (4 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

/-- **The first `r` words the kernel left are limbs in their place.** -/
theorem inPlace_put {img : StoreImg2} {B a : BitVec 64} {o' : List (BitVec 64)} {r : Nat}
    (ha : a = B + BitVec.ofNat 64 (limb0 img) * 4#64) (hlim : img.limit = img.us.length)
    (h : limb0 img + 2 * o'.length ≤ img.us.length) (hr : r ≤ o'.length) :
    ConLecheX86.F2.Prove.Store.MkBigNat.InPlace { img with us := putUs img.us (limb0 img) o' } (o'.take r) B a := by
  have hl : (o'.take r).length = r := List.length_take_of_le hr
  refine ⟨ha, ?_, ?_⟩
  · show limb0 img + 2 * (o'.take r).length ≤ img.limit
    rw [hl, hlim]; omega
  · intro j hj
    rw [hl] at hj
    show u64At (putUs img.us (limb0 img) o') (limb0 img + 2 * j) = _
    have hn : (img.us.take (limb0 img)).length = limb0 img := by rw [List.length_take]; omega
    have e := limbsAt_put (img.us.take (limb0 img)) (img.us.drop (limb0 img + 2 * o'.length)) o'
    rw [hn] at e
    have e2 := limbsAt_getD (putUs img.us (limb0 img) o') (limb0 img) o'.length j (by omega)
    rw [← e2]
    unfold putUs
    rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

end ConLecheX86.F2.Prove.Nat.View
