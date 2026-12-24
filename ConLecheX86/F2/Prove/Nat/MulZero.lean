import ConLecheX86.F2.Prove.Nat.MulFour

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.F2.Prove.Nat.Mul

open ConLecheX86.Prove.Nat
open ConLecheX86.Prove.Nat.Mul (colLoop rowLoop colStep outW carry colLoop_length rowLoop_length rowLoop_zero colLoop_getD_of_ge)

/-- One zero word behind `c` cleared ones. -/
theorem rep_set (c : Nat) (o : List (BitVec 64)) (h : c < o.length) :
    (List.replicate c 0#64 ++ o.drop c).set c 0#64 = List.replicate (c + 1) 0#64 ++ o.drop (c + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self, drop_getD h, List.set_cons_zero, List.replicate_succ', List.append_assoc]
  rfl

/-- **Four zero words behind `c` cleared ones.** -/
theorem rep_set4 (c : Nat) (o : List (BitVec 64)) (h : c + 4 ≤ o.length) :
    set4 (List.replicate c 0#64 ++ o.drop c) c 0#64 0#64 0#64 0#64 = List.replicate (c + 4) 0#64 ++ o.drop (c + 4) := by
  unfold set4
  rw [rep_set c o (by omega), rep_set (c + 1) o (by omega), rep_set (c + 1 + 1) o (by omega), rep_set (c + 1 + 1 + 1) o (by omega)]

/-- A row whose word is zero changes no word and leaves no carry. -/
theorem colLoop_zero (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) :
    ∀ j, i + j ≤ W.length → colLoop 0#64 b i W j = (W, 0#64)
  | 0, _ => rfl
  | j + 1, h => by
    rw [colLoop, colLoop_zero b i W j (by omega)]
    simp only [colStep, BitVec.toNat_zero, Nat.mul_zero, Nat.zero_add]
    have hj : i + j < W.length := by omega
    refine Prod.ext ?_ ?_
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.set_getElem_self hj
    · simp only []
      rw [Nat.div_eq_of_lt (W.getD (i + j) 0#64).isLt]

/-- **A row whose word is zero**: the words are those of the rows before it. -/
theorem rowLoop_zero_row {a b : List (BitVec 64)} {i : Nat} (hi : i < a.length) (hz : a.getD i 0#64 = 0#64) : rowLoop a b (i + 1) = rowLoop a b i := by
  have hl := rowLoop_length a b i
  rw [rowLoop, hz, colLoop_zero b i (rowLoop a b i) b.length (by omega)]
  have h0 := rowLoop_zero a b i (i + b.length) (Nat.le_refl _)
  have hp : i + b.length < (rowLoop a b i).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at h0
  show (rowLoop a b i).set (i + b.length) 0#64 = _
  rw [← h0]
  exact List.set_getElem_self hp

/-- **`t` rows whose words are zero.** -/
theorem rowLoop_zero_rows {a b : List (BitVec 64)} {i : Nat} : ∀ {t : Nat}, i + t ≤ a.length → (∀ p, i ≤ p → p < i + t → a.getD p 0#64 = 0#64) →
    rowLoop a b (i + t) = rowLoop a b i
  | 0, _, _ => rfl
  | t + 1, h, hz => by
    rw [← Nat.add_assoc, rowLoop_zero_row (by omega) (hz (i + t) (by omega) (by omega))]
    exact rowLoop_zero_rows (by omega) fun p h1 h2 => hz p h1 (by omega)

/-- A read-only word array around the four cells from `i + j` on, the first at `q + j * 8` where `q = p + 8 i`. -/
theorem wordsRO_fourAt (p q j : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hq : q = p + BitVec.ofNat 64 (8 * i)) (hj : i + j.toNat + 4 ≤ ws.length) :
    (p ↦₆₄ᵣ* ws) =
      (p ↦₆₄ᵣ* ws.take (i + j.toNat)) ∗ ((q + j * 8#64) ↦₆₄ᵣ ws.getD (i + j.toNat) 0#64) ∗ ((q + j * 8#64 + 8#64) ↦₆₄ᵣ ws.getD (i + j.toNat + 1) 0#64) ∗
        ((q + j * 8#64 + 16#64) ↦₆₄ᵣ ws.getD (i + j.toNat + 2) 0#64) ∗ ((q + j * 8#64 + 24#64) ↦₆₄ᵣ ws.getD (i + j.toNat + 3) 0#64) ∗
        ((q + j * 8#64 + 32#64) ↦₆₄ᵣ* ws.drop (i + j.toNat + 4)) := by
  have e : p + BitVec.ofNat 64 (i + j.toNat) * 8#64 = q + j * 8#64 := by
    subst hq
    rw [ConLecheX86.WordArrays.ofNat_mul8, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul]
    omega
  rw [ConLecheX86.WordArrays.wordsRO_split p ws (i + j.toNat) (by omega), e, drop_getD (n := i + j.toNat + 1) (by omega), drop_getD (n := i + j.toNat + 1 + 1) (by omega),
    drop_getD (n := i + j.toNat + 1 + 1 + 1) (by omega), pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons]
  generalize q + j * 8#64 = p
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl, show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl]

/-- Two words put together are zero only if both are. -/
theorem or_zero {v w : BitVec 64} (h : v ||| w = 0#64) : v = 0#64 ∧ w = 0#64 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> have := congrArg (·.getLsbD i) h <;> simp_all

end ConLecheX86.F2.Prove.Nat.Mul
