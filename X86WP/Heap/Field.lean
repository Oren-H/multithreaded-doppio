module

public import X86WP.Heap.Store

open Kraken.X64

@[expose] public section

namespace X86WP.Heap

/-- The bit field of `n` bits at bit `lo` of `N`. -/
def fld (N lo n : Nat) : Nat := N / 2 ^ lo % 2 ^ n

theorem fld_def (N lo n : Nat) : fld N lo n = N / 2 ^ lo % 2 ^ n := rfl

theorem fld_lt (N lo n : Nat) : fld N lo n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem fld_zero_lo (N n : Nat) : fld N 0 n = N % 2 ^ n := by simp [fld]

theorem fld_of_lt {N lo : Nat} (n : Nat) (h : N < 2 ^ lo) : fld N lo n = 0 := by
  simp [fld, Nat.div_eq_of_lt h]

theorem testBit_fld (N lo n i : Nat) : (fld N lo n).testBit i = (decide (i < n) && N.testBit (i + lo)) := by
  rw [fld, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

theorem fld_div (N j lo n : Nat) : fld (N / 2 ^ j) lo n = fld N (j + lo) n := by
  unfold fld; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem fld_mod_low {N j lo n : Nat} (h : lo + n ≤ j) : fld (N % 2 ^ j) lo n = fld N lo n := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_fld, testBit_fld, Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · have : i + lo < j := by omega
    simp [hi, this]
  · simp [hi]

theorem fld_fld {N lo n lo' n' : Nat} (h : lo' + n' ≤ n) : fld (fld N lo n) lo' n' = fld N (lo + lo') n' := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_fld, testBit_fld, testBit_fld]
  by_cases hi : i < n'
  · have : i + lo' < n := by omega
    simp [hi, this, show i + lo' + lo = i + (lo + lo') by omega]
  · simp [hi]

/-- A field below bit `j` of `A + B * 2^j` is the field of `A`. -/
theorem fld_add_mul_low (A B : Nat) {j lo n : Nat} (h : lo + n ≤ j) : fld (A + B * 2 ^ j) lo n = fld A lo n := by
  unfold fld
  have e : B * 2 ^ j = B * 2 ^ (j - lo - n) * 2 ^ n * 2 ^ lo := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]

/-- A field at or above bit `j` of `A + B * 2^j` (with `A < 2^j`) is the field of `B`. -/
theorem fld_add_mul_high {A : Nat} (B : Nat) {j lo n : Nat} (hA : A < 2 ^ j) (h : j ≤ lo) :
    fld (A + B * 2 ^ j) lo n = fld B (lo - j) n := by
  have e : lo = j + (lo - j) := by omega
  conv => lhs; rw [e]
  rw [← fld_div, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hA, Nat.zero_add]

/-! ## Masks and disjoint `or` -/

/-- `and` with a low mask of `k` ones. -/
theorem land_mask (N : Nat) {m : Nat} (k : Nat) (hm : m = 2 ^ k - 1) : N &&& m = fld N 0 k := by
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, fld_zero_lo]

/-- `and` with a mask of `k` ones at bit `s` (`andl $268369920` = `(2^12 - 1) * 2^16`): the field, in place. -/
theorem land_shifted_mask (N : Nat) {m : Nat} (k s : Nat) (hm : m = (2 ^ k - 1) * 2 ^ s) :
    N &&& m = fld N s k * 2 ^ s := by
  subst hm
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, testBit_fld,
    Nat.testBit_two_pow_sub_one]
  by_cases hs : s ≤ i
  · simp only [hs, decide_true, Bool.true_and, Nat.sub_add_cancel hs]
    cases N.testBit i <;> simp
  · simp [hs]

/-- An `or` of a value below `2^k` and a value shifted by `k` is their sum. -/
theorem lor_mul_two_pow {a : Nat} (b : Nat) {k : Nat} (ha : a < 2 ^ k) : a ||| b * 2 ^ k = a + b * 2 ^ k := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.two_pow_add_eq_or_of_lt ha, Nat.or_comm]

theorem mul_two_pow_lor {a : Nat} (b : Nat) {k : Nat} (ha : a < 2 ^ k) : b * 2 ^ k ||| a = a + b * 2 ^ k :=
  (Nat.or_comm _ _).trans (lor_mul_two_pow b ha)

/-! ## Bridges from what instructions leave -/

/-- `movzbl k(word)` / `shr` then a narrow register: the field. -/
theorem toNat_shr_setWidth {w : Nat} (x : BitVec w) (s k : Nat) :
    ((x >>> s).setWidth k).toNat = fld x.toNat s k := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, fld]

/-! ## A field after a narrow store -/

private theorem put_eq (X V H P Q : Nat) :
    X % P + V * P + H * (P * Q) = X % P + (V + H * Q) * P := by
  rw [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc H Q P, Nat.mul_comm Q P]

theorem fld_putW_in (x : BitVec 64) {o : Nat} {w : Width} (v : w.type) (h : o + w.bytes ≤ 8) {l k : Nat}
    (hk : l + k ≤ w.bits) : fld (putW x o w v).toNat (8 * o + l) k = fld v.toNat l k := by
  rw [toNat_putW x o w v h, ← fld_div, NatBytes.pow8_add, put_eq, Nat.mul_comm _ (2 ^ (8 * o)),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),
    Nat.zero_add, fld_add_mul_low _ _ (by rw [Width.bits_eq] at hk; exact hk)]

theorem fld_putW_below (x : BitVec 64) {o : Nat} {w : Width} (v : w.type) (h : o + w.bytes ≤ 8) {lo k : Nat}
    (hk : lo + k ≤ 8 * o) : fld (putW x o w v).toNat lo k = fld x.toNat lo k := by
  rw [toNat_putW x o w v h, NatBytes.pow8_add, put_eq, fld_add_mul_low _ _ hk, fld_mod_low hk]

theorem fld_putW_above (x : BitVec 64) {o : Nat} {w : Width} (v : w.type) (h : o + w.bytes ≤ 8) {lo k : Nat}
    (hk : 8 * (o + w.bytes) ≤ lo) : fld (putW x o w v).toNat lo k = fld x.toNat lo k := by
  have hv : v.toNat < 2 ^ (8 * w.bytes) := by rw [← Width.bits_eq]; exact v.isLt
  have hmid : x.toNat % 2 ^ (8 * o) + v.toNat * 2 ^ (8 * o) < 2 ^ (8 * (o + w.bytes)) := by
    have := NatBytes.put_lt (x.toNat % 2 ^ (8 * o)) v.toNat o w.bytes 0 (by
      rw [Nat.add_zero]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega))) hv
    rw [Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_refl _)),
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_mul, Nat.add_zero] at this
    exact this
  rw [toNat_putW x o w v h, fld_add_mul_high _ hmid hk, fld_div, Nat.add_sub_cancel' hk]

/-- **Reading back a narrow store**: the stored bytes are the value stored. -/
theorem putW_read (x : BitVec 64) {o : Nat} {w : Width} (v : w.type) (h : o + w.bytes ≤ 8) :
    ((putW x o w v >>> (8 * o)).setWidth w.bits) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_shr_setWidth, show 8 * o = 8 * o + 0 from rfl, fld_putW_in x v h (by omega),
    fld_zero_lo, Nat.mod_eq_of_lt v.isLt]

theorem fld_intro (N s k : Nat) : N / 2 ^ s % 2 ^ k = fld N s k := rfl

theorem fld_intro0 (N k : Nat) : N % 2 ^ k = fld N 0 k := by rw [fld_zero_lo]

theorem fld_div' (N s lo k : Nat) : fld (N / 2 ^ s) lo k = fld N (s + lo) k := fld_div N s lo k

theorem fld_fld_min (N lo n lo' n' : Nat) : fld (fld N lo n) lo' n' = fld N (lo + lo') (min n' (n - lo')) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_fld, testBit_fld, testBit_fld]
  by_cases hi : i < n'
  · by_cases hn : i + lo' < n
    · have : i < min n' (n - lo') := by omega
      simp [hi, hn, this, show i + lo' + lo = i + (lo + lo') by omega]
    · have : ¬ i < min n' (n - lo') := by omega
      simp [hi, hn, this]
  · have : ¬ i < min n' (n - lo') := by omega
    simp [hi, this]

theorem fld_width_zero (N lo : Nat) : fld N lo 0 = 0 := by simp [fld, Nat.mod_one]

/-- A field of a `w`-bit value that reaches past bit `w` is cut at `w`. -/
theorem fld_toNat_top {w : Nat} (x : BitVec w) (lo k : Nat) (h : w < lo + k) :
    fld x.toNat lo k = fld x.toNat lo (w - lo) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_fld, testBit_fld]
  by_cases hi : i + lo < w
  · have h1 : i < k := by omega
    have h2 : i < w - lo := by omega
    simp [h1, h2]
  · have : x.toNat.testBit (i + lo) = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

theorem fld_putW_in' (x : BitVec 64) {o : Nat} {w : Width} (v : w.type) {lo k : Nat} (h : o + w.bytes ≤ 8)
    (h1 : 8 * o ≤ lo) (h2 : lo + k ≤ 8 * o + w.bits) :
    fld (putW x o w v).toNat lo k = fld v.toNat (lo - 8 * o) k := by
  have e : lo = 8 * o + (lo - 8 * o) := by omega
  conv => lhs; rw [e]
  exact fld_putW_in x v h (by omega)

theorem getD_set_ne {α : Type} (l : List α) {i j : Nat} (v d : α) (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- The whole of a `w`-bit value. -/
theorem fld_toNat_full {w : Nat} (x : BitVec w) : fld x.toNat 0 w = x.toNat := by
  rw [fld_zero_lo, Nat.mod_eq_of_lt x.isLt]

/-! ## 32-bit halves of a word in concatenation form -/

private theorem lor_mul_two_pow' {a : Nat} {b : Nat} (hb : b < 2 ^ 32) : a * 2 ^ 32 ||| b = b + a * 2 ^ 32 :=
  mul_two_pow_lor a hb

theorem putW_lo32 (x : BitVec 64) (v : BitVec 32) : putW x 0 .W32 v = x.extractLsb' 32 32 ++ v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW x _ .W32 v (by decide), BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq]
  have hv := v.isLt
  have hx := x.isLt
  simp only [Width.bytes, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_add]
  rw [lor_mul_two_pow' hv]
  omega

theorem putW_hi32 (x : BitVec 64) (v : BitVec 32) : putW x 4 .W32 v = v ++ x.extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putW x _ .W32 v (by decide), BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq]
  have hv := v.isLt
  have hx := x.isLt
  have hl : x.toNat >>> 0 % 2 ^ 32 < 2 ^ 32 := by rw [Nat.shiftRight_zero]; exact Nat.mod_lt _ (by decide)
  rw [mul_two_pow_lor _ hl, Nat.shiftRight_zero]
  simp only [Width.bytes]
  omega

end X86WP.Heap
