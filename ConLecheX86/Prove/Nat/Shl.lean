import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Nat.F3bSpecs
import ConLecheX86.Prove.Nat.ShlCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Shl

/-- `n` zero words. -/
def zeros (n : Nat) : List (BitVec 64) := List.replicate n 0#64

@[simp] theorem zeros_length (n : Nat) : (zeros n).length = n := List.length_replicate

theorem zeros_zero : zeros 0 = [] := List.replicate_zero

theorem natOfWords_zeros (n : Nat) : natOfWords (zeros n) = 0 := by
  induction n with
  | zero => rw [zeros_zero, natOfWords_nil]
  | succ n ih =>
    rw [zeros, List.replicate_succ, natOfWords_cons, ← zeros, ih, Nat.mul_zero, Nat.add_zero, BitVec.toNat_zero]

theorem natOfWords_zeros_append (n : Nat) (l : List (BitVec 64)) :
    natOfWords (zeros n ++ l) = 2 ^ (64 * n) * natOfWords l := by
  rw [natOfWords_append, natOfWords_zeros, zeros_length, Nat.zero_add]

theorem getD_len_le (l : List (BitVec 64)) {i : Nat} (h : l.length ≤ i) : l.getD i 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

/-- The word below word `j` of `a` (0 below word 0): what a left shift carries into word `j`. -/
def prevW (a : List (BitVec 64)) (j : Nat) : BitVec 64 := if j = 0 then 0#64 else a.getD (j - 1) 0#64

/-- Word `j` of `A * 2^k` for `0 < k < 64`: the low part of word `j` shifted up, the high part of word `j - 1`
shifted down. -/
def shlWord (a : List (BitVec 64)) (k j : Nat) : BitVec 64 := (a.getD j 0#64 <<< k) ||| (prevW a j >>> (64 - k))

/-- The `la + 1` words of `A * 2^k` for `0 < k < 64`. -/
def shlW (a : List (BitVec 64)) (k : Nat) : List (BitVec 64) := (List.range (a.length + 1)).map (shlWord a k)

@[simp] theorem shlW_length (a : List (BitVec 64)) (k : Nat) : (shlW a k).length = a.length + 1 := by
  simp [shlW]

theorem shlW_getD (a : List (BitVec 64)) (k : Nat) {j : Nat} (hj : j < a.length + 1) :
    (shlW a k).getD j 0#64 = shlWord a k j := by
  rw [List.getD_eq_getElem?_getD, shlW, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]

theorem shlW_getD_zero (a : List (BitVec 64)) (k : Nat) : (shlW a k).getD 0 0#64 = a.getD 0 0#64 <<< k := by
  rw [shlW_getD a k (by omega), shlWord, prevW, ite_eq_left_of_eq_true _ _ (eq_true rfl), BitVec.zero_ushiftRight,
    BitVec.or_zero]

theorem shlW_getD_mid (a : List (BitVec 64)) (k : Nat) {j : Nat} (h1 : j ≠ 0) (hj : j < a.length + 1) :
    (shlW a k).getD j 0#64 = (a.getD j 0#64 <<< k) ||| (a.getD (j - 1) 0#64 >>> (64 - k)) := by
  rw [shlW_getD a k hj, shlWord, prevW, ite_eq_right_of_eq_false _ _ (eq_false h1)]

theorem shlW_getD_top (a : List (BitVec 64)) (k : Nat) (h : 0 < a.length) :
    (shlW a k).getD a.length 0#64 = a.getD (a.length - 1) 0#64 >>> (64 - k) := by
  rw [shlW_getD_mid a k (by omega) (by omega), getD_len_le a (Nat.le_refl _)]
  rw [BitVec.zero_shiftLeft, BitVec.zero_or]

/-- The two parts of a word of the shift do not overlap: the OR is a sum. -/
theorem or_shift_toNat (u v : BitVec 64) {k : Nat} (hk0 : 0 < k) (hk : k < 64) :
    ((u <<< k) ||| (v >>> (64 - k))).toNat = u.toNat * 2 ^ k % 2 ^ 64 + v.toNat / 2 ^ (64 - k) := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have e64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hv : v.toNat / 2 ^ (64 - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← e64]; exact v.isLt
  rw [e64, Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hv]

theorem mul_pow_div (u : Nat) {k : Nat} (hk : k < 64) : u * 2 ^ k / 2 ^ 64 = u / 2 ^ (64 - k) := by
  have e64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  rw [e64, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]

theorem shlW_take_value (a : List (BitVec 64)) {k : Nat} (hk0 : 0 < k) (hk : k < 64) :
    ∀ j, j ≤ a.length + 1 →
      natOfWords ((shlW a k).take j) + 2 ^ (64 * j) * ((prevW a j).toNat / 2 ^ (64 - k)) =
        natOfWords (a.take j) * 2 ^ k
  | 0, _ => by simp [prevW]
  | j + 1, hj => by
    have ih := shlW_take_value a hk0 hk j (by omega)
    rw [natOfWords_take_succ, natOfWords_take_succ, shlW_getD a k (by omega), shlWord,
      or_shift_toNat _ _ hk0 hk]
    have hp : prevW a (j + 1) = a.getD j 0#64 := by simp [prevW]
    rw [hp]
    have hu := Nat.div_add_mod ((a.getD j 0#64).toNat * 2 ^ k) (2 ^ 64)
    rw [mul_pow_div _ hk] at hu
    have hpow : 2 ^ (64 * (j + 1)) = 2 ^ (64 * j) * 2 ^ 64 := by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow]
    generalize (a.getD j 0#64).toNat = u at hu ⊢
    generalize (prevW a j).toNat / 2 ^ (64 - k) = c at ih ⊢
    generalize u * 2 ^ k % 2 ^ 64 = q at hu ⊢
    generalize u / 2 ^ (64 - k) = d at hu ⊢
    generalize 2 ^ (64 * j) = P at ih ⊢
    generalize natOfWords ((shlW a k).take j) = X at ih ⊢
    generalize natOfWords (a.take j) = A at ih ⊢
    rw [Nat.add_mul, Nat.mul_assoc P u, ← hu, Nat.mul_add, Nat.mul_add, Nat.mul_assoc P (2 ^ 64) d]
    rw [← ih]
    omega

/-- **The value of the shifted words:** `N (shlW a k) = N a * 2^k` for `0 < k < 64`. -/
theorem natOfWords_shlW (a : List (BitVec 64)) {k : Nat} (hk0 : 0 < k) (hk : k < 64) :
    natOfWords (shlW a k) = natOfWords a * 2 ^ k := by
  have h := shlW_take_value a hk0 hk (a.length + 1) (Nat.le_refl _)
  have hp : prevW a (a.length + 1) = 0#64 := by
    simp only [prevW, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact getD_len_le a (Nat.le_refl _)
  rw [hp, List.take_of_length_le (by simp), List.take_of_length_le (by omega)] at h
  simpa using h

/-! ### The out buffer as a list, one store at a time -/

/-- The zero loop's state: `j` zeros written over `o`. -/
theorem zeros_set (o : List (BitVec 64)) {j : Nat} (hj : j < o.length) :
    (zeros j ++ o.drop j).set j 0#64 = zeros (j + 1) ++ o.drop (j + 1) := by
  rw [List.set_append_right _ _ (by simp), zeros_length, Nat.sub_self, List.drop_eq_getElem_cons hj,
    List.set_cons_zero, zeros, zeros, List.replicate_succ', List.append_assoc, List.singleton_append]

/-- A loop that copies `P` upward over `L`: after `j` words. -/
def mixU (P L : List (BitVec 64)) (j : Nat) : List (BitVec 64) := P.take j ++ L.drop j

theorem mixU_set (P L : List (BitVec 64)) {j : Nat} (hP : j < P.length) (hL : j < L.length) :
    (mixU P L j).set j (P.getD j 0#64) = mixU P L (j + 1) := by
  unfold mixU
  rw [List.set_append_right _ _ (by simp; omega), List.length_take_of_le (by omega), Nat.sub_self,
    List.drop_eq_getElem_cons hL, List.set_cons_zero, List.take_add_one, List.getElem?_eq_getElem hP,
    Option.toList_some, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hP,
    Option.getD_some, List.singleton_append]

theorem mixU_full (P L : List (BitVec 64)) : mixU P L P.length = P ++ L.drop P.length := by
  simp [mixU]

theorem mixU_length (P L : List (BitVec 64)) {j : Nat} (hP : j ≤ P.length) (hL : j ≤ L.length) :
    (mixU P L j).length = L.length := by
  simp [mixU]; omega

/-- A loop that writes `W` downward over `L` (`W` at most as long as `L`): the words from `j` up are `W`'s. -/
def mixD (L W : List (BitVec 64)) (j : Nat) : List (BitVec 64) := L.take j ++ W.drop j ++ L.drop W.length

theorem mixD_set (L W : List (BitVec 64)) {i : Nat} (hi : i < W.length) (hW : W.length ≤ L.length) :
    (mixD L W (i + 1)).set i (W.getD i 0#64) = mixD L W i := by
  unfold mixD
  have hiL : i < L.length := by omega
  rw [List.take_add_one, List.getElem?_eq_getElem hiL, Option.toList_some, List.append_assoc,
    List.append_assoc, List.set_append_right _ _ (by simp; omega), List.length_take_of_le (by omega),
    Nat.sub_self, List.singleton_append, List.set_cons_zero, List.drop_eq_getElem_cons hi (l := W),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.append_assoc,
    List.cons_append]

theorem mixD_length (L W : List (BitVec 64)) {j : Nat} (hj : j ≤ W.length) (hW : W.length ≤ L.length) :
    (mixD L W j).length = L.length := by
  simp [mixD]; omega

theorem mixD_full (L W : List (BitVec 64)) : mixD L W W.length = L := by
  simp [mixD]

theorem mixD_zero (L W : List (BitVec 64)) : mixD L W 0 = W ++ L.drop W.length := by
  simp [mixD]

/-! ### Values and lengths at the returns -/

theorem shiftLeft_split (A s : Nat) : Nat.shiftLeft A s = 2 ^ (64 * (s / 64)) * (A * 2 ^ (s % 64)) := by
  rw [show Nat.shiftLeft A s = A <<< s from rfl, Nat.shiftLeft_eq]
  conv => lhs; rw [← Nat.div_add_mod s 64, Nat.pow_add]
  rw [Nat.mul_left_comm]

/-- The out buffer after the code: `Q` in front, the rest as it was. -/
theorem drop_front (Q o : List (BitVec 64)) {m : Nat} (hm : Q.length ≤ m) :
    (Q ++ o.drop Q.length).drop m = o.drop m := by
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
  congr 1; omega

theorem length_front (Q o : List (BitVec 64)) (h : Q.length ≤ o.length) :
    (Q ++ o.drop Q.length).length = o.length := by
  simp; omega

theorem take_zeros_append (n m : Nat) (L : List (BitVec 64)) :
    (zeros n ++ L).take (n + m) = zeros n ++ L.take m := by
  rw [List.take_append, List.take_of_length_le (by simp), zeros_length, Nat.add_sub_cancel_left]

theorem canonical_of_value (l : List (BitVec 64)) (_hne : l ≠ []) (h : 2 ^ (64 * (l.length - 1)) ≤ natOfWords l) :
    Canonical l := canonical_of_ge l (Or.inr h)

theorem words_setB (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat < ws.length) (v : BitVec 64) :
    (a ↦₆₄* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ v) ∗ ((a + j * 8#64 + 8#64) ↦₆₄* ws.drop (j.toNat + 1)) =
      (a ↦₆₄* ws.set j.toNat v) := by
  have e : BitVec.ofNat 64 j.toNat = j := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := ConLecheX86.WordArrays.words_set a ws j.toNat hj v
  rw [e] at this; exact this

/-- A read-only array around the two cells `j - 1` and `j` (`-8(%b,%i,8)` and `(%b,%i,8)`). -/
theorem wordsRO_split2B (a j : BitVec 64) (ws : List (BitVec 64)) (h1 : 1 ≤ j.toNat) (hj : j.toNat < ws.length) :
    (a ↦₆₄ᵣ* ws) =
      (a ↦₆₄ᵣ* ws.take (j.toNat - 1)) ∗ ((a + j * 8#64 - 8#64) ↦₆₄ᵣ ws.getD (j.toNat - 1) 0#64) ∗
        ((a + j * 8#64) ↦₆₄ᵣ ws.getD j.toNat 0#64) ∗ ((a + j * 8#64 + 8#64) ↦₆₄ᵣ* ws.drop (j.toNat + 1)) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a ws (j.toNat - 1) (by omega), Nat.sub_add_cancel h1,
    List.drop_eq_getElem_cons hj, pointsToWords64RO_cons]
  have e1 : a + BitVec.ofNat 64 (j.toNat - 1) * 8#64 = a + j * 8#64 - 8#64 := by bv_omega
  have e2 : a + j * 8#64 - 8#64 + 8#64 = a + j * 8#64 := by bv_omega
  rw [e1, e2, List.getD_eq_getElem?_getD (i := j.toNat), List.getElem?_eq_getElem hj, Option.getD_some]

/-- A read-only array around its cell `j - 1` (`-8(%b,%i,8)`), `j ≤ len`. -/
theorem wordsRO_splitTopB (a j : BitVec 64) (ws : List (BitVec 64)) (h1 : 1 ≤ j.toNat)
    (hj : j.toNat ≤ ws.length) :
    (a ↦₆₄ᵣ* ws) =
      (a ↦₆₄ᵣ* ws.take (j.toNat - 1)) ∗ ((a + j * 8#64 - 8#64) ↦₆₄ᵣ ws.getD (j.toNat - 1) 0#64) ∗
        ((a + j * 8#64) ↦₆₄ᵣ* ws.drop j.toNat) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a ws (j.toNat - 1) (by omega), Nat.sub_add_cancel h1]
  have e1 : a + BitVec.ofNat 64 (j.toNat - 1) * 8#64 = a + j * 8#64 - 8#64 := by bv_omega
  have e2 : a + j * 8#64 - 8#64 + 8#64 = a + j * 8#64 := by bv_omega
  rw [e1, e2]

/-- A read-only array around its first cell (`(%b)`). -/
theorem wordsRO_head (a : BitVec 64) (ws : List (BitVec 64)) (h : 0 < ws.length) :
    (a ↦₆₄ᵣ* ws) = (a ↦₆₄ᵣ ws.getD 0 0#64) ∗ ((a + 8#64) ↦₆₄ᵣ* ws.drop 1) := by
  conv => lhs; rw [List.drop_eq_getElem_cons h (i := 0) |>.symm.trans (List.drop_zero) |>.symm]
  rw [pointsToWords64RO_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- An owned array around its first cell (`(%b)`). -/
theorem words_head (a : BitVec 64) (ws : List (BitVec 64)) (h : 0 < ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄ ws.getD 0 0#64) ∗ ((a + 8#64) ↦₆₄* ws.drop 1) := by
  conv => lhs; rw [List.drop_eq_getElem_cons h (i := 0) |>.symm.trans (List.drop_zero) |>.symm]
  rw [pointsToWords64_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem words_head_set (a : BitVec 64) (ws : List (BitVec 64)) (h : 0 < ws.length) (v : BitVec 64) :
    (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄* ws.drop 1) = (a ↦₆₄* ws.set 0 v) := by
  have h' : 0 < (ws.set 0 v).length := by simpa using h
  rw [words_head a (ws.set 0 v) h', List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some,
    List.drop_set_of_lt (by omega)]

/-- The shift counts: `movl %r, %ecx` then `shlq %cl` / `shrq %cl` with `r` below 64. -/
theorem cnt_eq (v : BitVec 64) (h : v.toNat < 64) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 v))).toNat &&& 63 = v.toNat := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_zero,
    show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## The results at the returns -/

open ConLecheX86.Prove.Nat in
theorem result_zero (x : ShlArgs) (h0 : x.a.length = 0) : ShlResult x 0#64 x.o := by
  have ha : x.a = [] := List.eq_nil_of_length_eq_zero h0
  unfold ShlResult
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  refine ⟨by simp, by simp, ?_, rfl, fun _ => Or.inl (by simp)⟩
  rw [ha]; simp

open ConLecheX86.Prove.Nat in
theorem result_nofit (x : ShlArgs) (h0 : 0 < x.a.length) (h : x.o.length ≤ x.a.length + x.s.toNat / 64) :
    ShlResult x NOFIT x.o := by
  unfold ShlResult
  exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, h⟩)]; exact ⟨rfl, rfl⟩⟩

open ConLecheX86.Prove.Nat in
/-- `k = 0`: the words of `a` after `w` zeros. -/
theorem result_k0 (x : ShlArgs) (h0 : 0 < x.a.length) (hfit : x.a.length + x.s.toNat / 64 < x.o.length)
    (hk : x.s.toNat % 64 = 0) (r : BitVec 64) (hr : r.toNat = x.a.length + x.s.toNat / 64) :
    ShlResult x r ((zeros (x.s.toNat / 64) ++ x.a) ++ x.o.drop (zeros (x.s.toNat / 64) ++ x.a).length) := by
  have hQ : (zeros (x.s.toNat / 64) ++ x.a).length = x.a.length + x.s.toNat / 64 := by simp; omega
  unfold ShlResult
  refine ⟨length_front _ _ (by omega), ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hr]
  have htake : ((zeros (x.s.toNat / 64) ++ x.a) ++ x.o.drop (zeros (x.s.toNat / 64) ++ x.a).length).take
      (x.a.length + x.s.toNat / 64) = zeros (x.s.toNat / 64) ++ x.a := List.take_left' hQ
  have hval : natOfWords (zeros (x.s.toNat / 64) ++ x.a) = Nat.shiftLeft (natOfWords x.a) x.s.toNat := by
    rw [natOfWords_zeros_append, shiftLeft_split, hk, Nat.pow_zero, Nat.mul_one]
  refine ⟨by omega, by unfold ShlArgs.n1; omega, by rw [htake, hval],
    drop_front _ _ (by rw [hQ]; unfold ShlArgs.n1; omega), ?_⟩
  intro hca
  rw [htake]
  have hane : x.a ≠ [] := fun h => by rw [h] at h0; simp at h0
  have hge := natOfWords_ge_of_canonical x.a hca hane
  apply canonical_of_value _ (List.ne_nil_of_length_pos (by rw [hQ]; omega))
  rw [hQ, natOfWords_zeros_append]
  have : 2 ^ (64 * (x.a.length + x.s.toNat / 64 - 1)) = 2 ^ (64 * (x.s.toNat / 64)) * 2 ^ (64 * (x.a.length - 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [this]
  exact Nat.mul_le_mul_left _ hge

/-- The returned length of the main path: `n`, or `n + 1` when the spilled top word is not 0. -/
def spill (x : ConLecheX86.Prove.Nat.ShlArgs) : BitVec 64 := x.a.getD (x.a.length - 1) 0#64 >>> (64 - x.s.toNat % 64)

def rr (x : ConLecheX86.Prove.Nat.ShlArgs) : Nat := x.a.length + x.s.toNat / 64 + (spill x != 0#64).toNat

open ConLecheX86.Prove.Nat in
/-- `0 < k`: the `la + 1` words of `A * 2^k` after `w` zeros. -/
theorem result_k (x : ShlArgs) (h0 : 0 < x.a.length) (hfit : x.a.length + x.s.toNat / 64 < x.o.length)
    (hk : 0 < x.s.toNat % 64) (r : BitVec 64) (hr : r.toNat = rr x) :
    ShlResult x r ((zeros (x.s.toNat / 64) ++ shlW x.a (x.s.toNat % 64)) ++
      x.o.drop (zeros (x.s.toNat / 64) ++ shlW x.a (x.s.toNat % 64)).length) := by
  have hk64 : x.s.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hQ : (zeros (x.s.toNat / 64) ++ shlW x.a (x.s.toNat % 64)).length = x.a.length + x.s.toNat / 64 + 1 := by
    simp; omega
  have hW := natOfWords_shlW x.a hk hk64
  have htop := shlW_getD_top x.a (x.s.toNat % 64) h0
  have hsplit : natOfWords (shlW x.a (x.s.toNat % 64)) =
      natOfWords ((shlW x.a (x.s.toNat % 64)).take x.a.length) + 2 ^ (64 * x.a.length) * (spill x).toNat := by
    have := natOfWords_take_succ (shlW x.a (x.s.toNat % 64)) x.a.length
    rw [List.take_of_length_le (by simp)] at this
    rw [this, htop, spill]
  have hv0 : Nat.shiftLeft (natOfWords x.a) x.s.toNat =
      2 ^ (64 * (x.s.toNat / 64)) * natOfWords (shlW x.a (x.s.toNat % 64)) := by
    rw [shiftLeft_split, hW]
  unfold ShlResult
  refine ⟨length_front _ _ (by omega), ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hr]
  have hrr : rr x ≤ x.a.length + x.s.toNat / 64 + 1 := by
    unfold rr; cases (spill x != 0#64) <;> simp
  have hlen : rr x ≤ (zeros (x.s.toNat / 64) ++ shlW x.a (x.s.toNat % 64)).length := by rw [hQ]; exact hrr
  rw [List.take_append_of_le_length hlen]
  refine ⟨by omega, by unfold ShlArgs.n1; omega, ?_, drop_front _ _ (by rw [hQ]; unfold ShlArgs.n1; omega), ?_⟩ <;>
    unfold rr at * <;> by_cases hs : spill x = 0#64
  · rw [hs, show (0#64 != 0#64).toNat = 0 by simp, Nat.add_zero, Nat.add_comm, take_zeros_append,
      natOfWords_zeros_append, hv0, hsplit, hs]
    simp
  · rw [show (spill x != 0#64).toNat = 1 by simp [hs], List.take_of_length_le (by rw [hQ]; omega), hv0,
      natOfWords_zeros_append]
  · intro hca
    rw [hs, show (0#64 != 0#64).toNat = 0 by simp, Nat.add_zero, Nat.add_comm, take_zeros_append]
    have hane : x.a ≠ [] := fun h => by rw [h] at h0; simp at h0
    have hge := natOfWords_ge_of_canonical x.a hca hane
    have hlt : (List.take x.a.length (shlW x.a (x.s.toNat % 64))).length = x.a.length := by simp
    apply canonical_of_value _ (List.ne_nil_of_length_pos (by rw [List.length_append, zeros_length, hlt]; omega))
    rw [natOfWords_zeros_append, List.length_append, zeros_length, hlt]
    rw [hs, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, hW] at hsplit
    rw [← hsplit]
    have e : 2 ^ (64 * (x.s.toNat / 64 + x.a.length - 1)) =
        2 ^ (64 * (x.s.toNat / 64)) * 2 ^ (64 * (x.a.length - 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [e]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans hge (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  · intro _
    rw [show (spill x != 0#64).toNat = 1 by simp [hs], List.take_of_length_le (by rw [hQ]; omega)]
    have hs1 : 1 ≤ (spill x).toNat := by
      rcases Nat.eq_zero_or_pos (spill x).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_zero])) hs
      · exact h
    apply canonical_of_value _ (List.ne_nil_of_length_pos (by rw [hQ]; omega))
    rw [natOfWords_zeros_append, hQ, hsplit]
    have e : 2 ^ (64 * (x.a.length + x.s.toNat / 64 + 1 - 1)) =
        2 ^ (64 * (x.s.toNat / 64)) * 2 ^ (64 * x.a.length) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [e]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left (2 ^ (64 * x.a.length)) hs1
    omega

/-! ## The cut table -/

inductive Cut | entry | zloop | zend | loop | k0loop

section Machine

variable [XHost]

/-- The caller's frame at a cut: the stack pointer, the saved registers, the direction flag, the kept state. -/
abbrev Frame (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

/-- The access facts at the cuts before `ob` is set: `a` readable at `rdi`, `out` writable at `r10`,
the return cell readable. -/
def AccZ (x : ShlArgs) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) ∧ X86WP.WrOK s.regs.r10.toBitVec (8 * x.o.length) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8

/-- The access facts at the loops writing `ob = po + 8 w` (in `r10`): `out[w, cap)` writable there. -/
def AccB (x : ShlArgs) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) ∧
  X86WP.WrOK s.regs.r10.toBitVec (8 * (x.o.length - x.s.toNat / 64)) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

/-- The bounds every cut past the entry carries. -/
abbrev Fit (x : ShlArgs) : Prop :=
  0 < x.a.length ∧ x.a.length + x.s.toNat / 64 < x.o.length ∧ x.o.length < 2 ^ 53 ∧ x.s.toNat < 2 ^ 32

def cuts (x : ShlArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_shl" | .zloop => "nat_shl__z_loop" | .zend => "nat_shl__z_end"
      | .loop => "nat_shl__loop" | .k0loop => "nat_shl__k0_loop"
  pre
    | .entry => fun s => Frame t s ∧ natShlC.args x s ∧ natShlC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .zloop => fun s => Frame t s ∧ s.regs.rdi.toBitVec = x.pa ∧ s.regs.rsi.toBitVec.toNat = x.a.length ∧
        s.regs.rdx.toBitVec = x.s ∧ s.regs.r10.toBitVec = x.po ∧ s.regs.rax.toBitVec.toNat = x.s.toNat / 64 ∧
        s.regs.r9.toBitVec.toNat = x.a.length + x.s.toNat / 64 ∧ s.regs.r11.toBitVec.toNat ≤ x.s.toNat / 64 ∧
        Fit x ∧ AccZ x s
    | .zend => fun s => Frame t s ∧ s.regs.rdi.toBitVec = x.pa ∧ s.regs.rsi.toBitVec.toNat = x.a.length ∧
        s.regs.rdx.toBitVec = x.s ∧ s.regs.r10.toBitVec = x.po ∧ s.regs.rax.toBitVec.toNat = x.s.toNat / 64 ∧
        s.regs.r9.toBitVec.toNat = x.a.length + x.s.toNat / 64 ∧ Fit x ∧ AccZ x s
    | .loop => fun s => Frame t s ∧ s.regs.rdi.toBitVec = x.pa ∧ s.regs.rsi.toBitVec.toNat < x.a.length ∧
        s.regs.r8.toBitVec.toNat = x.s.toNat % 64 ∧ s.regs.r11.toBitVec.toNat = 64 - x.s.toNat % 64 ∧
        0 < x.s.toNat % 64 ∧ s.regs.r9.toBitVec.toNat = rr x ∧
        s.regs.r10.toBitVec = x.po + BitVec.ofNat 64 (8 * (x.s.toNat / 64)) ∧ Fit x ∧ AccB x s
    | .k0loop => fun s => Frame t s ∧ s.regs.rdi.toBitVec = x.pa ∧ s.regs.rsi.toBitVec.toNat = x.a.length ∧
        s.regs.r11.toBitVec.toNat ≤ x.a.length ∧ x.s.toNat % 64 = 0 ∧
        s.regs.r9.toBitVec.toNat = x.a.length + x.s.toNat / 64 ∧
        s.regs.r10.toBitVec = x.po + BitVec.ofNat 64 (8 * (x.s.toNat / 64)) ∧ Fit x ∧ AccB x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natShlC.pre x t.noMem ∗ R))
    | .zloop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗
          (s.regs.r10.toBitVec ↦₆₄* (zeros s.regs.r11.toBitVec.toNat ++ x.o.drop s.regs.r11.toBitVec.toNat))) ∗ R))
    | .zend => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗
          (s.regs.r10.toBitVec ↦₆₄* (zeros (x.s.toNat / 64) ++ x.o.drop (x.s.toNat / 64)))) ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* zeros (x.s.toNat / 64)) ∗
          (s.regs.r10.toBitVec ↦₆₄* mixD (x.o.drop (x.s.toNat / 64)) (shlW x.a (x.s.toNat % 64))
            (s.regs.rsi.toBitVec.toNat + 1))) ∗ R))
    | .k0loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* zeros (x.s.toNat / 64)) ∗
          (s.regs.r10.toBitVec ↦₆₄* mixU x.a (x.o.drop (x.s.toNat / 64)) s.regs.r11.toBitVec.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .zloop => fun s => x.s.toNat / 64 - s.regs.r11.toBitVec.toNat + x.a.length + 2
    | .zend => fun _ => x.a.length + 1
    | .loop => fun s => s.regs.rsi.toBitVec.toNat
    | .k0loop => fun s => x.a.length - s.regs.r11.toBitVec.toNat

omit [XHost] in
theorem fit_iff (la o : Nat) (s : BitVec 64) (hla : la < 2 ^ 53) (ho : o < 2 ^ 53) (hs : s.toNat < 2 ^ 32) :
    BitVec.ult (BitVec.ofNat 64 la + s >>> 6) (BitVec.ofNat 64 o) = decide (la + s.toNat / 64 < o) := by
  unfold BitVec.ult
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  simp only [decide_eq_decide]
  omega

omit [XHost] in
theorem toNat_shr6 (s : BitVec 64) : (s >>> 6).toNat = s.toNat / 64 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [XHost] in
/-- The out buffer at a return, as the result relations name it. -/
theorem front_eq (Z W o : List (BitVec 64)) :
    Z ++ (W ++ (o.drop Z.length).drop W.length) = (Z ++ W) ++ o.drop (Z ++ W).length := by
  rw [List.drop_drop, List.append_assoc, List.length_append]

/-- A return of `nat_shl`: what the contract's outcome asks, from the result relation and the memory. -/
theorem sh_ret {x : ShlArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (o' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ShlResult x st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o')) ∗ R)) :
    natShlC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [natShlC_eq, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right o' (SepProp.pure_intro hres)

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : ShlArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natShlC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, ⟨hdi, hsi, hdx, hcx, hr8, ha53, ho53, hs32⟩, ⟨hra, hwo⟩, hrS⟩ := hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hwO : X86WP.WrOK s.regs.rcx.toBitVec (8 * x.o.length) := hcx ▸ hwo
  simp only [natShlC_eq] at hmem
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i hnz _ _ hfit _ _ _
    have hla : 0 < x.a.length := by
      rcases Nat.eq_zero_or_pos x.a.length with h | h
      · rw [hsi, h] at hnz; exact absurd hnz (by decide)
      · exact h
    rw [hsi, hdx, hr8, fit_iff _ _ _ ha53 ho53 hs32] at hfit
    simp only [decide_eq_true_eq] at hfit
    xcut .zloop
    · refine ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hsn, hdx, hcx, ?_, ?_, ?_, ⟨hla, hfit, ho53, hs32⟩, hrA, hwO, hrS⟩
      · rw [hdx, toNat_shr6]
      · rw [BitVec.toNat_add, hdx, toNat_shr6, hsn]; omega
      · simp
    · simp only [natShlC_eq] at hm
      rw [hdi, hcx]
      simp only [zeros_zero, List.drop_zero, List.nil_append]
      xsep hm
    · omega
  ·
    rename_i hz _
    have hla : x.a.length = 0 := by
      rw [hz, BitVec.toNat_zero] at hsn; omega
    xend
    simp only [natShlC_eq] at hm
    rw [hsp] at hm
    exact sh_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (result_zero x hla) hm
  ·
    rename_i hnz _ _ hfit
    have hla : 0 < x.a.length := by
      rcases Nat.eq_zero_or_pos x.a.length with h | h
      · rw [hsi, h] at hnz; exact absurd hnz (by decide)
      · exact h
    rw [hsi, hdx, hr8, fit_iff _ _ _ ha53 ho53 hs32] at hfit
    simp only [decide_eq_false_iff_not] at hfit
    xend
    simp only [natShlC_eq] at hm
    rw [hsp] at hm
    exact sh_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (result_nofit x hla (by omega)) hm

theorem r_zloop {k : Nat} (hk : XInfixAt code k) (x : ShlArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natShlC.Outcome 0 x R ra t) .zloop := by
  xenter hk
  obtain ⟨hfr, hdi, hsi, hdx, hr10, hax, hr9, hj, hfit, hacc⟩ := hpre
  obtain ⟨hla, hno, ho53, hs32⟩ := hfit
  obtain ⟨hrA, hwO, hrS⟩ := hacc
  xrun hk
  ·
    rename_i hge
    simp only [BitVec.ult, decide_eq_false_iff_not, hax] at hge
    have hjw : s.regs.r11.toBitVec.toNat = x.s.toNat / 64 := by omega
    xcut .zend
    · exact ⟨hfr, hdi, hsi, hdx, hr10, hax, hr9, ⟨hla, hno, ho53, hs32⟩, hrA, hwO, hrS⟩
    · rw [hjw] at hm; exact hm
    · omega
  ·
    rename_i hlt
    simp only [BitVec.ult, decide_eq_true_eq, hax] at hlt
    have hlen : s.regs.r11.toBitVec.toNat <
        (zeros s.regs.r11.toBitVec.toNat ++ x.o.drop s.regs.r11.toBitVec.toNat).length := by
      rw [List.length_append, zeros_length, List.length_drop]; omega
    rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen]
    have hi1 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .zloop
    · exact ⟨hfr, hdi, hsi, hdx, hr10, hax, hr9, by rw [hi1]; omega, ⟨hla, hno, ho53, hs32⟩, hrA, hwO, hrS⟩
    · rw [hi1, ← zeros_set _ (by omega), ← words_setB _ _ _ hlen]
      xsep hm
    · rw [hi1]; omega

omit [XHost] in
theorem k32_toNat (v : BitVec 64) : (BitVec.setWidth 32 v &&& 63#32).toNat = v.toNat % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (63#32).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]

omit [XHost] in
/-- A shift count `cl` of a register below 64. -/
theorem cnt_eq' (v : BitVec 64) (h : v.toNat < 64) : (BitVec.extractLsb' 0 8 v).toNat &&& 63 = v.toNat := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [XHost] in
theorem sub1_toNat (v : BitVec 64) (h : 1 ≤ v.toNat) : (v - 1#64).toNat = v.toNat - 1 := by bv_omega

omit [XHost] in
theorem addr_w (r : BitVec 64) (ax : BitVec 64) (w : Nat) (h : ax.toNat = w) :
    r + BitVec.ofNat 64 (8 * w) = r + ax * 8#64 := by
  subst h; bv_omega

theorem r_zend {k : Nat} (hk : XInfixAt code k) (x : ShlArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natShlC.Outcome 0 x R ra t) .zend := by
  xenter hk
  obtain ⟨hfr, hdi, hsi, hdx, hr10, hax, hr9, hfit, hacc⟩ := hpre
  obtain ⟨hla, hno, ho53, hs32⟩ := hfit
  obtain ⟨hrA, hwO, hrS⟩ := hacc
  rw [ConLecheX86.WordArrays.pointsToWords64_append, zeros_length, addr_w _ _ _ hax]
  have hwB : X86WP.WrOK (s.regs.r10.toBitVec + s.regs.rax.toBitVec * 8#64) (8 * (x.o.length - x.s.toNat / 64)) := by
    rw [← addr_w _ _ _ hax]
    exact hwO.sub (8 * (x.s.toNat / 64)) _ (by omega)
  have hK : (BitVec.setWidth 32 s.regs.rdx.toBitVec &&& 63#32).toNat = x.s.toNat % 64 := by
    rw [k32_toNat, hdx]
  have hk64 : x.s.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hLlen : (x.o.drop (x.s.toNat / 64)).length = x.o.length - x.s.toNat / 64 := List.length_drop
  xrun hk
  ·
    rename_i hnz
    have hk0 : x.s.toNat % 64 ≠ 0 := by
      intro h0
      have : BitVec.setWidth 32 s.regs.rdx.toBitVec &&& 63#32 = 0#32 :=
        BitVec.eq_of_toNat_eq (by rw [hK, h0, BitVec.toNat_zero])
      rw [this] at hnz; exact absurd hnz (by decide)
    have h1 : 1 ≤ s.regs.rsi.toBitVec.toNat := by omega
    rw [wordsRO_splitTopB _ s.regs.rsi.toBitVec x.a h1 (by omega)]
    have hlenL : s.regs.rsi.toBitVec.toNat < (x.o.drop (x.s.toNat / 64)).length := by omega
    rw [ConLecheX86.WordArrays.words_splitB _ s.regs.rsi.toBitVec _ hlenL]
    xrun hk
    have h64 : (BitVec.setWidth 64 (64#32 - (BitVec.setWidth 32 s.regs.rdx.toBitVec &&& 63#32))).toNat =
        64 - x.s.toNat % 64 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, hK]; simp only [BitVec.toNat_ofNat]; omega
    have hc : (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (64#32 - (BitVec.setWidth 32 s.regs.rdx.toBitVec &&&
        63#32)))).toNat &&& 63 = 64 - x.s.toNat % 64 := by
      rw [cnt_eq' _ (by omega), h64]
    have hsp : x.a.getD (s.regs.rsi.toBitVec.toNat - 1) 0#64 >>> (64 - x.s.toNat % 64) = spill x := by
      rw [hsi, spill]
    xcut .loop
    · refine ⟨hfr, hdi, ?_, ?_, h64, by omega, ?_, ?_, ⟨hla, hno, ho53, hs32⟩, hrA, hwB, hrS⟩
      · rw [sub1_toNat _ h1]; omega
      · rw [BitVec.toNat_setWidth, hK]; omega
      · rw [hc, hsp, BitVec.toNat_add, BitVec.toNat_ofNat, hr9]
        unfold rr
        have : (spill x != 0#64).toNat ≤ 1 := Bool.toNat_le _
        omega
      · rw [hr10, ← addr_w _ _ _ hax]
    · have hv : (shlW x.a (x.s.toNat % 64)).getD s.regs.rsi.toBitVec.toNat 0#64 =
          x.a.getD (s.regs.rsi.toBitVec.toNat - 1) 0#64 >>> ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64
            (64#32 - (BitVec.setWidth 32 s.regs.rdx.toBitVec &&& 63#32)))).toNat &&& 63) := by
        rw [hc, hsi, shlW_getD_top _ _ hla]
      rw [sub1_toNat _ h1, Nat.sub_add_cancel h1,
        ← mixD_set _ _ (i := s.regs.rsi.toBitVec.toNat) (by rw [shlW_length]; omega)
          (by rw [shlW_length, hLlen]; omega),
        show s.regs.rsi.toBitVec.toNat + 1 = (shlW x.a (x.s.toNat % 64)).length by rw [shlW_length]; omega,
        mixD_full, hv, ← words_setB _ s.regs.rsi.toBitVec _ hlenL,
        wordsRO_splitTopB _ s.regs.rsi.toBitVec x.a h1 (by omega), ← hr10]
      xsep hm
    · rw [sub1_toNat _ h1]; omega
  ·
    rename_i hz _
    have hk0 : x.s.toNat % 64 = 0 := by rw [← hK, hz, BitVec.toNat_zero]
    xcut .k0loop
    · exact ⟨hfr, hdi, hsi, Nat.zero_le _, hk0, hr9, by rw [hr10, ← addr_w _ _ _ hax], ⟨hla, hno, ho53, hs32⟩,
        hrA, hwB, hrS⟩
    · rw [show mixU x.a (x.o.drop (x.s.toNat / 64)) 0 = x.o.drop (x.s.toNat / 64) by simp [mixU], ← hr10]
      xsep hm
    · omega

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : ShlArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natShlC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hfr, hdi, hsi, hr8, hr11, hk0, hr9, hr10, hfit, hacc⟩ := hpre
  obtain ⟨hla, hno, ho53, hs32⟩ := hfit
  obtain ⟨hrA, hwB, hrS⟩ := hacc
  have hk64 : x.s.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hLlen : (x.o.drop (x.s.toNat / 64)).length = x.o.length - x.s.toNat / 64 := List.length_drop
  have hWL : (shlW x.a (x.s.toNat % 64)).length ≤ (x.o.drop (x.s.toNat / 64)).length := by
    rw [shlW_length, hLlen]; omega
  have hc1 : (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec))).toNat &&& 63 =
      x.s.toNat % 64 := by rw [cnt_eq _ (by omega), hr8]
  have hc2 : (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec))).toNat &&& 63 =
      64 - x.s.toNat % 64 := by rw [cnt_eq _ (by omega), hr11]
  have hlen : s.regs.rsi.toBitVec.toNat < (mixD (x.o.drop (x.s.toNat / 64)) (shlW x.a (x.s.toNat % 64))
      (s.regs.rsi.toBitVec.toNat + 1)).length := by
    rw [mixD_length _ _ (by rw [shlW_length]; omega) hWL, hLlen]; omega
  xrun hk
  ·
    rename_i hnz
    have h1 : 1 ≤ s.regs.rsi.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rsi.toBitVec.toNat with h | h
      · have : s.regs.rsi.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_zero])
        rw [this] at hnz; exact absurd hnz (by decide)
      · exact h
    rw [wordsRO_split2B _ s.regs.rsi.toBitVec x.a h1 hsi,
      ConLecheX86.WordArrays.words_splitB _ s.regs.rsi.toBitVec _ hlen]
    xrun hk
    xcut .loop
    · exact ⟨hfr, hdi, by rw [sub1_toNat _ h1]; omega, hr8, hr11, hk0, hr9, hr10, ⟨hla, hno, ho53, hs32⟩,
        hrA, hwB, hrS⟩
    · have hv : (shlW x.a (x.s.toNat % 64)).getD s.regs.rsi.toBitVec.toNat 0#64 =
          (x.a.getD s.regs.rsi.toBitVec.toNat 0#64 <<<
            ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec))).toNat &&& 63)) |||
          (x.a.getD (s.regs.rsi.toBitVec.toNat - 1) 0#64 >>>
            ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec))).toNat &&& 63)) := by
        rw [hc1, hc2, shlW_getD_mid _ _ (by omega) (by omega)]
      rw [sub1_toNat _ h1, Nat.sub_add_cancel h1,
        ← mixD_set _ _ (i := s.regs.rsi.toBitVec.toNat) (by rw [shlW_length]; omega) hWL,
        hv, ← words_setB _ s.regs.rsi.toBitVec _ hlen, wordsRO_split2B _ s.regs.rsi.toBitVec x.a h1 hsi]
      xsep hm
    · rw [sub1_toNat _ h1]; omega
  ·
    rename_i hz
    have hi0 : s.regs.rsi.toBitVec.toNat = 0 := by rw [hz, BitVec.toNat_zero]
    rw [wordsRO_head _ x.a (by omega), words_head s.regs.r10.toBitVec _ (by omega)]
    xrun hk
    xend
    simp only [hi0, Nat.zero_add] at hm
    rw [hfr.1] at hm
    have hv0 : (shlW x.a (x.s.toNat % 64)).getD 0 0#64 = x.a.getD 0 0#64 <<<
        ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec))).toNat &&& 63) := by
      rw [hc1, shlW_getD_zero]
    refine sh_ret ((zeros (x.s.toNat / 64) ++ shlW x.a (x.s.toNat % 64)) ++
        x.o.drop (zeros (x.s.toNat / 64) ++ shlW x.a (x.s.toNat % 64)).length)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hfr.1]) hfr.2.2.1 hfr.2.1 hfr.2.2.2 ?_ ?_
    · exact result_k x hla hno hk0 _ hr9
    · show m ⊨ _
      have h0len : 0 < (mixD (x.o.drop (x.s.toNat / 64)) (shlW x.a (x.s.toNat % 64)) 1).length := by
        rw [mixD_length _ _ (by rw [shlW_length]; omega) hWL, hLlen]; omega
      rw [← front_eq, ConLecheX86.WordArrays.pointsToWords64_append, zeros_length, ← hr10, ← mixD_zero,
        ← mixD_set _ _ (i := 0) (by rw [shlW_length]; omega) hWL, hv0, Nat.zero_add,
        ← words_head_set s.regs.r10.toBitVec _ h0len, ← hdi, wordsRO_head _ x.a (by omega)]
      xsep hm

theorem r_k0loop {k : Nat} (hk : XInfixAt code k) (x : ShlArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natShlC.Outcome 0 x R ra t) .k0loop := by
  xenter hk
  obtain ⟨hfr, hdi, hsi, hj, hk0, hr9, hr10, hfit, hacc⟩ := hpre
  obtain ⟨hla, hno, ho53, hs32⟩ := hfit
  obtain ⟨hrA, hwB, hrS⟩ := hacc
  have hLlen : (x.o.drop (x.s.toNat / 64)).length = x.o.length - x.s.toNat / 64 := List.length_drop
  xrun hk
  ·
    rename_i hlt
    simp only [BitVec.ult, decide_eq_true_eq, hsi] at hlt
    have hlen : s.regs.r11.toBitVec.toNat <
        (mixU x.a (x.o.drop (x.s.toNat / 64)) s.regs.r11.toBitVec.toNat).length := by
      rw [mixU_length _ _ (by omega) (by omega), hLlen]; omega
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hlt,
      ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen]
    have hi1 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .k0loop
    · exact ⟨hfr, hdi, hsi, by rw [hi1]; omega, hk0, hr9, hr10, ⟨hla, hno, ho53, hs32⟩, hrA, hwB, hrS⟩
    · rw [hi1, ← mixU_set _ _ hlt (by omega), ← words_setB _ s.regs.r11.toBitVec _ hlen,
        ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hlt]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge
    simp only [BitVec.ult, decide_eq_false_iff_not, hsi] at hge
    have hil : s.regs.r11.toBitVec.toNat = x.a.length := by omega
    xend
    rw [hil, mixU_full, hfr.1] at hm
    refine sh_ret ((zeros (x.s.toNat / 64) ++ x.a) ++ x.o.drop (zeros (x.s.toNat / 64) ++ x.a).length)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hfr.1]) hfr.2.2.1 hfr.2.1 hfr.2.2.2 ?_ ?_
    · exact result_k0 x hla hno hk0 _ hr9
    · show m ⊨ _
      rw [← front_eq, ConLecheX86.WordArrays.pointsToWords64_append, zeros_length, ← hr10, ← hdi]
      xsep hm

/-- **`nat_shl` meets its contract** on every host that holds its code, at every placement `k`: the composition
of the five regions. -/
theorem nat_shl_meets_code {k : Nat} (hk : XInfixAt code k) :
    natShlC.Meets 0 (Kraken.Labels.label! "nat_shl") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .zloop => r_zloop hk x R ra t | .zend => r_zend hk x R ra t
         | .loop => r_loop hk x R ra t | .k0loop => r_k0loop hk x R ra t)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end Machine

/-- **`nat_shl` meets `natShlC`.** The code the reader reads from the pinned text of `nat_shl`, placed anywhere in any host program, meets the contract: for every input, every
caller's frame and return address, the call returns with the System V registers kept and `rax`, `out` as
`ShlResult` says (`Nat.shiftLeft` through `natOfWords`, or NOFIT exactly when the buffer is too short), nothing
outside `out[0, la + s/64 + 1)` changed. -/
theorem nat_shl_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Nat4.fn.nat_shl k) :
    natShlC.Meets 0 (Kraken.Labels.label! "nat_shl") :=
  nat_shl_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Nat.Shl
