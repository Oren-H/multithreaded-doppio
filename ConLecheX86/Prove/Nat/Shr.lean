import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Nat.Cells
import ConLecheX86.Prove.Nat.F3bSpecs
import ConLecheX86.Prove.Nat.ShrCode

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Shr

open ConLecheX86

/-- Word `i` of `N L / 2^k` (`k ≤ 64`), from words `i` and `i + 1` of `L` (a missing word reads as 0). -/
def shrWord (L : List (BitVec 64)) (k i : Nat) : BitVec 64 :=
  (L.getD i 0#64 >>> k) ||| (L.getD (i + 1) 0#64 <<< (64 - k))

/-- The first `n` words of `N L / 2^k`. -/
def shrWords (L : List (BitVec 64)) (k n : Nat) : List (BitVec 64) := (List.range n).map (shrWord L k)

theorem shrWords_length (L : List (BitVec 64)) (k n : Nat) : (shrWords L k n).length = n := by
  simp [shrWords]

theorem shrWords_succ (L : List (BitVec 64)) (k n : Nat) :
    shrWords L k (n + 1) = shrWords L k n ++ [shrWord L k n] := by
  simp [shrWords, List.range_succ]

theorem shrWords_cons (x : BitVec 64) (xs : List (BitVec 64)) (k n : Nat) :
    shrWords (x :: xs) k (n + 1) = shrWord (x :: xs) k 0 :: shrWords xs k n := by
  simp only [shrWords, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1

/-- With `k = 0` the words are the words of `L`. -/
theorem shrWord_zero (L : List (BitVec 64)) (i : Nat) : shrWord L 0 i = L.getD i 0#64 := by
  simp only [shrWord, BitVec.ushiftRight_zero, Nat.sub_zero]
  rw [BitVec.shiftLeft_eq_zero (Nat.le_refl 64), BitVec.or_zero]

theorem shrWords_zero (L : List (BitVec 64)) {n : Nat} (hn : n ≤ L.length) : shrWords L 0 n = L.take n := by
  apply List.ext_getElem
  · simp [shrWords_length, List.length_take, Nat.min_eq_left hn]
  · intro j h1 h2
    simp only [shrWords, List.getElem_map, List.getElem_range, shrWord_zero, List.getElem_take,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by rw [shrWords_length] at h1; omega)]
    rfl

/-- The two parts of a word of `N L / 2^k` do not overlap: the OR is a sum. -/
theorem shift_or_toNat (x y : BitVec 64) (k : Nat) (hk : k ≤ 64) :
    ((x >>> k) ||| (y <<< (64 - k))).toNat = x.toNat / 2 ^ k + 2 ^ (64 - k) * (y.toNat % 2 ^ k) := by
  have hP : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hl : (y <<< (64 - k)).toNat = 2 ^ (64 - k) * (y.toNat % 2 ^ k) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hP, Nat.mul_mod_mul_right, Nat.mul_comm]
  have hr : (x >>> k).toNat = x.toNat / 2 ^ k := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt : x.toNat / 2 ^ k < 2 ^ (64 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.mul_comm, hP]; exact x.isLt
  rw [BitVec.toNat_or, hl, hr, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hlt, Nat.add_comm]

theorem natOfWords_mod (L : List (BitVec 64)) : natOfWords L % 2 ^ 64 = (L.getD 0 0#64).toNat := by
  cases L with
  | nil => rw [natOfWords_nil, Nat.zero_mod]; rfl
  | cons w ws =>
    simp only [natOfWords_cons, List.getD_cons_zero]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]

/-- **The shift of a number by `k ≤ 64` bits, word by word.** -/
theorem natOfWords_shrWords (L : List (BitVec 64)) {k : Nat} (hk : k ≤ 64) :
    natOfWords (shrWords L k L.length) = natOfWords L / 2 ^ k := by
  induction L with
  | nil => simp [shrWords]
  | cons x xs ih =>
    have hP : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    have hPpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [List.length_cons, shrWords_cons, natOfWords_cons, ih]
    simp only [shrWord, List.getD_cons_zero, List.getD_cons_succ]
    rw [shift_or_toNat _ _ _ hk, natOfWords_cons]
    have hy : (xs.getD 0 0#64).toNat % 2 ^ k = natOfWords xs % 2 ^ k := by
      rw [← natOfWords_mod, Nat.mod_mod_of_dvd _ ⟨2 ^ (64 - k), hP.symm⟩]
    rw [hy]
    generalize natOfWords xs = X
    generalize x.toNat = a
    have h1 : (a + 2 ^ 64 * X) / 2 ^ k = a / 2 ^ k + 2 ^ (64 - k) * X := by
      rw [← hP, Nat.mul_assoc, Nat.add_mul_div_left _ _ hPpos]
    have h2 : 2 ^ (64 - k) * X = 2 ^ 64 * (X / 2 ^ k) + 2 ^ (64 - k) * (X % 2 ^ k) := by
      conv => lhs; rw [← Nat.div_add_mod X (2 ^ k)]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (64 - k)) (2 ^ k), hP]
    rw [h1, h2]
    omega

/-- Dropping `w` words divides by `2^(64 w)`. -/
theorem natOfWords_drop (L : List (BitVec 64)) {w : Nat} (hw : w ≤ L.length) :
    natOfWords (L.drop w) = natOfWords L / 2 ^ (64 * w) := by
  have hsplit := natOfWords_append (L.take w) (L.drop w)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hw] at hsplit
  have hlt := natOfWords_lt (L.take w)
  rw [List.length_take, Nat.min_eq_left hw] at hlt
  rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- `N L >>> s` from the words past `s / 64`, shifted by `s % 64`. -/
theorem shiftRight_words (L : List (BitVec 64)) (s : Nat) (hw : s / 64 ≤ L.length) :
    Nat.shiftRight (natOfWords L) s = natOfWords (L.drop (s / 64)) / 2 ^ (s % 64) := by
  rw [natOfWords_drop _ hw, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  show natOfWords L >>> s = _
  rw [Nat.shiftRight_eq_div_pow]
  congr 2
  omega

/-- A shift by at least the number's words gives 0. -/
theorem shiftRight_words_zero (L : List (BitVec 64)) (s : Nat) (hw : L.length ≤ s / 64) :
    Nat.shiftRight (natOfWords L) s = 0 := by
  show natOfWords L >>> s = 0
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_eq_of_lt
  have h := natOfWords_lt L
  have : 2 ^ (64 * L.length) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The strip's step: a zero top word adds nothing. -/
theorem strip_step (O : List (BitVec 64)) {l : Nat} (hl : 0 < l) (h0 : O.getD (l - 1) 0#64 = 0#64) :
    natOfWords (O.take (l - 1)) = natOfWords (O.take l) := by
  have := natOfWords_take_succ O (l - 1)
  rw [Nat.sub_add_cancel hl, h0] at this
  rw [this]; simp

/-- The strip's exit: a prefix whose top word is not zero is canonical. -/
theorem strip_canonical (O : List (BitVec 64)) {l : Nat} (hlO : l ≤ O.length)
    (h : l = 0 ∨ O.getD (l - 1) 0#64 ≠ 0#64) : Canonical (O.take l) := by
  by_cases hl0 : l = 0
  · subst hl0; exact Or.inl rfl
  rcases h with h | h
  · exact absurd h hl0
  · right
    rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hlO, List.getElem?_take]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), List.getElem?_eq_getElem (by omega)]
    intro he
    apply h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    exact Option.some.inj he

/-! ## The ghost quantities of a call -/

/-- The whole words of the shift: `w = s / 64`. -/
def wq (x : ShrArgs) : Nat := x.s.toNat / 64
/-- The bits of the shift within a word: `k = s % 64`. -/
def kq (x : ShrArgs) : Nat := x.s.toNat % 64
/-- The words the loops read and write: `m = la - w`. -/
def mq (x : ShrArgs) : Nat := x.a.length - wq x
/-- The words the loops read: `A' = a.drop w`, at `ap = pa + 8 w`. -/
def Aq (x : ShrArgs) : List (BitVec 64) := x.a.drop (wq x)
/-- The out buffer after the loops: `m` words of `N A' / 2^k`, then the caller's words. -/
def outW (x : ShrArgs) : List (BitVec 64) := shrWords (Aq x) (kq x) (mq x) ++ x.o.drop (mq x)

theorem kq_lt (x : ShrArgs) : kq x < 64 := Nat.mod_lt _ (by decide)

theorem Aq_length (x : ShrArgs) : (Aq x).length = mq x := by simp [Aq, mq]

theorem mq_le (x : ShrArgs) : mq x ≤ x.a.length := Nat.sub_le _ _

theorem outW_length (x : ShrArgs) (h : x.a.length ≤ x.o.length) : (outW x).length = x.o.length := by
  have := mq_le x
  simp only [outW, List.length_append, shrWords_length, List.length_drop]; omega

theorem outW_drop (x : ShrArgs) : (outW x).drop x.a.length = x.o.drop x.a.length := by
  have := mq_le x
  rw [outW, List.drop_append, shrWords_length, List.drop_eq_nil_of_le (by rw [shrWords_length]; omega),
    List.nil_append, List.drop_drop]
  congr 1; omega

theorem outW_value (x : ShrArgs) (hw : wq x ≤ x.a.length) :
    natOfWords ((outW x).take (mq x)) = Nat.shiftRight (natOfWords x.a) x.s.toNat := by
  rw [outW, List.take_left' (shrWords_length _ _ _), ← Aq_length x,
    natOfWords_shrWords _ (Nat.le_of_lt (by have := kq_lt x; omega)), shiftRight_words _ _ hw]
  rfl

theorem outW_k0 (x : ShrArgs) (hk : kq x = 0) : outW x = (Aq x).take (mq x) ++ x.o.drop (mq x) := by
  rw [outW, hk, shrWords_zero _ (Nat.le_of_eq (Aq_length x).symm)]

/-- The out buffer after the main loop and the top word. -/
theorem outW_top (x : ShrArgs) (hm : 0 < mq x) :
    outW x = (shrWords (Aq x) (kq x) (mq x - 1) ++ [shrWord (Aq x) (kq x) (mq x - 1)]) ++
      x.o.drop (mq x - 1 + 1) := by
  rw [outW, ← shrWords_succ, Nat.sub_add_cancel hm]

/-- The top word: no word above it. -/
theorem shrWord_top (L : List (BitVec 64)) (k i : Nat) (hL : L.length = i + 1) :
    shrWord L k i = L.getD i 0#64 >>> k := by
  rw [shrWord, List.getD_eq_getElem?_getD (i := i + 1), List.getElem?_eq_none (by omega)]
  simp

/-- The read-only input apart at `w`: the words the loops read at `ap = pa + 8 w`. -/
theorem a_split (x : ShrArgs) (hw : wq x ≤ x.a.length) :
    (x.pa ↦₆₄ᵣ* x.a) = (x.pa ↦₆₄ᵣ* x.a.take (wq x)) ∗ ((x.pa + BitVec.ofNat 64 (8 * wq x)) ↦₆₄ᵣ* Aq x) := by
  conv => lhs; rw [← List.take_append_drop (wq x) x.a]
  rw [ConLecheX86.WordArrays.pointsToWords64RO_append, List.length_take, Nat.min_eq_left hw]; rfl

/-- The access fact of the words the loops read, from the contract's fact of the whole input. -/
theorem acc_ap [XHost] (x : ShrArgs) (h : X86WP.RdOK x.pa (8 * x.a.length)) (hw : wq x ≤ x.a.length) :
    X86WP.RdOK (x.pa + BitVec.ofNat 64 (8 * wq x)) (8 * (Aq x).length) :=
  h.sub _ _ (by rw [Aq_length]; unfold mq; omega)

/-! ## The results -/

theorem result_nofit (x : ShrArgs) (h : x.o.length < x.a.length) : ShrResult x NOFIT x.o := by
  unfold ShrResult
  exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ⟨rfl, rfl⟩⟩

theorem result_zero (x : ShrArgs) (hfit : x.a.length ≤ x.o.length) (hw : x.a.length ≤ wq x) :
    ShrResult x 0#64 x.o := by
  unfold ShrResult
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  refine ⟨by simp, ?_, rfl, ?_⟩
  · simp only [BitVec.toNat_zero, List.take_zero, natOfWords_nil]
    exact (shiftRight_words_zero _ _ hw).symm
  · simp only [BitVec.toNat_zero, List.take_zero]; exact Or.inl rfl

theorem result_main (x : ShrArgs) (hfit : x.a.length ≤ x.o.length) (r : BitVec 64) (hr : r.toNat ≤ mq x)
    (hv : natOfWords ((outW x).take r.toNat) = Nat.shiftRight (natOfWords x.a) x.s.toNat)
    (hc : Canonical ((outW x).take r.toNat)) : ShrResult x r (outW x) := by
  unfold ShrResult
  refine ⟨outW_length x hfit, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact ⟨by have := mq_le x; omega, hv, outW_drop x, hc⟩

/-! ## Machine words of the code -/

theorem w_toNat (v : BitVec 64) : (v >>> 6).toNat = v.toNat / 64 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem k32_toNat (v : BitVec 64) : (BitVec.setWidth 32 v &&& 63#32).toNat = v.toNat % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have h63 : (63#32).toNat = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 32)]

/-- `movl %edx, %ecx; andl $63, %ecx`: `k`. -/
theorem k_reg (v : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 v &&& 63#32) = BitVec.ofNat 64 (v.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, k32_toNat, BitVec.toNat_ofNat]

/-- `movl $64, %r11d; subl %ecx, %r11d`: `64 - k`. -/
theorem r11_reg (v : BitVec 64) :
    BitVec.setWidth 64 (64#32 - (BitVec.setWidth 32 v &&& 63#32)) = BitVec.ofNat 64 (64 - v.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.mod_lt v.toNat (by decide : 0 < 64)
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, k32_toNat, BitVec.toNat_ofNat]
  rw [BitVec.toNat_ofNat]; omega

theorem k_zero (v : BitVec 64) (h : BitVec.setWidth 32 v &&& 63#32 = 0#32) : v.toNat % 64 = 0 := by
  rw [← k32_toNat, h]; rfl

theorem k_ne_zero (v : BitVec 64) (h : (BitVec.setWidth 32 v &&& 63#32 == 0#32) = false) : 0 < v.toNat % 64 := by
  rcases Nat.eq_zero_or_pos (v.toNat % 64) with h0 | h0
  · exfalso
    have : BitVec.setWidth 32 v &&& 63#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [k32_toNat, h0]; rfl)
    rw [this] at h; exact absurd h (by decide)
  · exact h0

/-- `movl %r8d, %ecx` (or `%r11d`), then the count of `shrq %cl` / `shlq %cl`. -/
theorem cnt_eq (v : BitVec 64) {n : Nat} (hv : v = BitVec.ofNat 64 n) (hn : n < 64) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 v))).toNat &&& 63 = n := by
  subst hv
  have h63 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h63,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_zero]
  omega

theorem ap_eq (v : BitVec 64) : (v >>> 6) * 8#64 = BitVec.ofNat 64 (8 * (v.toNat / 64)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, w_toNat, BitVec.toNat_ofNat, Nat.mul_comm]; rfl

theorem ap_eqx (x : ShrArgs) : (x.s >>> 6) * 8#64 = BitVec.ofNat 64 (8 * wq x) := ap_eq x.s

theorem m1_eq (v : BitVec 64) {la : Nat} (hla : la < 2 ^ 53) (hw : v.toNat / 64 < la) :
    BitVec.ofNat 64 la - v >>> 6 - 1#64 = BitVec.ofNat 64 (la - v.toNat / 64 - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, w_toNat]
  omega

theorem m_eq (v : BitVec 64) {la : Nat} (hla : la < 2 ^ 53) (hw : v.toNat / 64 < la) :
    BitVec.ofNat 64 la - v >>> 6 = BitVec.ofNat 64 (la - v.toNat / 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, w_toNat]
  omega

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem succ_toNat (v : BitVec 64) (h : v.toNat < 2 ^ 53) : (v + 1#64).toNat = v.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem pred_toNat (v : BitVec 64) (h : 0 < v.toNat) : (v - 1#64).toNat = v.toNat - 1 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem add8_8 (p : BitVec 64) : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl

theorem nofit_eq : (18446744073709551615#64 : BitVec 64) = NOFIT := rfl

/-! ## The out buffer, word by word -/

theorem take_succ_getElem (L : List (BitVec 64)) {i : Nat} (h : i < L.length) :
    L.take (i + 1) = L.take i ++ [L.getD i 0#64] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-! ## The cut table -/

inductive Cut | entry | loop | k0 | strip

section Regions

variable [XHost]

/-- The access facts at the loop heads, at the registers that hold the buffers: the words the
loops read at `ap`, the out buffer, the return cell. -/
def Acc (x : ShrArgs) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * (Aq x).length) ∧ X86WP.WrOK s.regs.r10.toBitVec (8 * x.o.length) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8

/-- What holds at every loop head. -/
def Common (x : ShrArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  x.a.length ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧ wq x < x.a.length ∧ s.regs.r10.toBitVec = x.po

def cuts (x : ShrArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_shr" | .loop => "nat_shr__loop" | .k0 => "nat_shr__k0_loop"
      | .strip => "nat_shr__strip_loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natShrC.args x s ∧ natShrC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => Common x t s ∧ Acc x s ∧
        s.regs.rdi.toBitVec = x.pa + BitVec.ofNat 64 (8 * wq x) ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 (mq x - 1) ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 (kq x) ∧ s.regs.r11.toBitVec = BitVec.ofNat 64 (64 - kq x) ∧
        0 < kq x ∧ s.regs.r9.toBitVec.toNat ≤ mq x - 1
    | .k0 => fun s => Common x t s ∧ Acc x s ∧
        s.regs.rdi.toBitVec = x.pa + BitVec.ofNat 64 (8 * wq x) ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 (mq x) ∧ kq x = 0 ∧ s.regs.r9.toBitVec.toNat ≤ mq x
    | .strip => fun s => Common x t s ∧ Acc x s ∧ s.regs.rax.toBitVec.toNat ≤ mq x ∧
        natOfWords ((outW x).take s.regs.rax.toBitVec.toNat) = Nat.shiftRight (natOfWords x.a) x.s.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natShrC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a.take (wq x)) ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* Aq x) ∗
          (s.regs.r10.toBitVec ↦₆₄* (shrWords (Aq x) (kq x) s.regs.r9.toBitVec.toNat ++
            x.o.drop s.regs.r9.toBitVec.toNat))) ∗ R))
    | .k0 => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a.take (wq x)) ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* Aq x) ∗
          (s.regs.r10.toBitVec ↦₆₄* ((Aq x).take s.regs.r9.toBitVec.toNat ++
            x.o.drop s.regs.r9.toBitVec.toNat))) ∗ R))
    | .strip => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (s.regs.r10.toBitVec ↦₆₄* outW x)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => 2 ^ 53 + (x.a.length - s.regs.r9.toBitVec.toNat)
    | .k0 => fun s => 2 ^ 53 + (x.a.length - s.regs.r9.toBitVec.toNat)
    | .strip => fun s => s.regs.rax.toBitVec.toNat

/-- A return of `nat_shr`: what the contract's outcome asks, from the result relation and the memory. -/
theorem sh_ret {x : ShrArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (o' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ShrResult x st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o')) ∗ R)) :
    natShrC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [natShrC_eq, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right o' (SepProp.pure_intro hres)

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, ha53, ho53⟩, ⟨hra, hwo⟩, hrS⟩ := hpre
  simp only [natShrC_eq] at hmem
  have hla : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact ofNat_toNat_lt (by omega)
  have hlo : s.regs.r8.toBitVec.toNat = x.o.length := by rw [hr8]; exact ofNat_toNat_lt (by omega)
  have hw : (s.regs.rdx.toBitVec >>> 6).toNat = wq x := by rw [w_toNat, hdx]; rfl
  xrun hk
  ·
    rename_i hfit _ _ hwl _ hkz _
    simp only [BitVec.ult, hla, hlo, hw, decide_eq_true_eq, decide_eq_false_iff_not] at hfit hwl
    have hk0 : 0 < kq x := by have := k_ne_zero _ hkz; rw [hdx] at this; exact this
    have hwl' : x.s.toNat / 64 < x.a.length := hwl
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, by omega, ho53, hwl, hcx⟩, ⟨?_, by rw [hcx]; exact hwo, hrS⟩,
        ?_, ?_, ?_, ?_, hk0, Nat.zero_le _⟩
      · rw [hdi, hdx, ap_eqx]; exact acc_ap x hra (by omega)
      · rw [hdi, hdx, ap_eq]; rfl
      · rw [hsi, hdx, m1_eq _ ha53 hwl']; rfl
      · rw [hdx, k_reg]; rfl
      · rw [hdx, r11_reg]; rfl
    · simp only [natShrC_eq] at hm
      rw [a_split x (by omega)] at hm
      rw [hdi, hdx, ap_eqx, hcx]
      simp only [shrWords, List.range_zero, List.map_nil, List.nil_append, List.drop_zero]
      xsep hm
    · omega
  ·
    rename_i hfit
    simp only [BitVec.ult, hla, hlo, decide_eq_true_eq] at hfit
    xend
    rw [hsp] at hm
    refine sh_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact nofit_eq ▸ result_nofit x hfit
  ·
    rename_i hfit _ _ hwl _
    simp only [BitVec.ult, hla, hlo, hw, decide_eq_false_iff_not] at hfit hwl
    xend
    rw [hsp] at hm
    refine sh_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact result_zero x (by omega) (by omega)
  ·
    rename_i hfit _ _ hwl _ hkz _
    simp only [BitVec.ult, hla, hlo, hw, decide_eq_true_eq, decide_eq_false_iff_not] at hfit hwl
    have hk0 : kq x = 0 := by have := k_zero _ hkz; rw [hdx] at this; exact this
    have hwl' : x.s.toNat / 64 < x.a.length := hwl
    xcut .k0
    · refine ⟨⟨hsp, hsaved, hdf, hkept, by omega, ho53, hwl, hcx⟩, ⟨?_, by rw [hcx]; exact hwo, hrS⟩,
        ?_, ?_, hk0, Nat.zero_le _⟩
      · rw [hdi, hdx, ap_eqx]; exact acc_ap x hra (by omega)
      · rw [hdi, hdx, ap_eq]; rfl
      · rw [hsi, hdx, m_eq _ ha53 hwl']; rfl
    · simp only [natShrC_eq] at hm
      rw [a_split x (by omega)] at hm
      rw [hdi, hdx, ap_eqx, hcx]
      simp only [List.take_zero, List.nil_append, List.drop_zero]
      xsep hm
    · omega

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, hacc, hdi, hsi, hr8, hr11, hk0, hi⟩ := hpre
  obtain ⟨hrA, hwO, hrS⟩ := hacc
  have hA := Aq_length x
  have hmle := mq_le x
  have hkl := kq_lt x
  have hm0 : 0 < mq x := by unfold mq; omega
  have hsn : s.regs.rsi.toBitVec.toNat = mq x - 1 := by rw [hsi]; exact ofNat_toNat_lt (by omega)
  have hc1 := cnt_eq _ hr8 hkl
  have hc2 := cnt_eq _ hr11 (by omega : 64 - kq x < 64)
  xrun hk
  ·
    rename_i hlt
    simp only [BitVec.ult, hsn, decide_eq_true_eq] at hlt
    have hi0 : s.regs.r9.toBitVec.toNat < (Aq x).length := by omega
    have hi1 : s.regs.r9.toBitVec.toNat + 1 < (Aq x).length := by omega
    have htk : (shrWords (Aq x) (kq x) s.regs.r9.toBitVec.toNat).length = s.regs.r9.toBitVec.toNat :=
      shrWords_length _ _ _
    have hlenO : s.regs.r9.toBitVec.toNat <
        (shrWords (Aq x) (kq x) s.regs.r9.toBitVec.toNat ++ x.o.drop s.regs.r9.toBitVec.toNat).length := by
      simp only [List.length_append, shrWords_length, List.length_drop]; omega
    have hs1 := succ_toNat s.regs.r9.toBitVec (by omega)
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r9.toBitVec (Aq x) hi0, List.drop_eq_getElem_cons hi1,
      pointsToWords64RO_cons, ConLecheX86.WordArrays.words_splitB _ s.regs.r9.toBitVec _ hlenO,
      Cells.out_take _ _ htk, Cells.out_drop _ _ htk]
    xrun hk
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, hdi, hsi, hr8, hr11, hk0, ?_⟩
      show (s.regs.r9.toBitVec + 1#64).toNat ≤ mq x - 1
      omega
    · show m ⊨ _
      rw [hc1, hc2] at hm
      have hv : ((Aq x).getD s.regs.r9.toBitVec.toNat 0#64 >>> kq x |||
          (Aq x)[s.regs.r9.toBitVec.toNat + 1] <<< (64 - kq x)) =
          shrWord (Aq x) (kq x) s.regs.r9.toBitVec.toNat := by
        rw [shrWord, List.getD_eq_getElem?_getD (i := s.regs.r9.toBitVec.toNat + 1),
          List.getElem?_eq_getElem hi1]; rfl
      rw [hv] at hm
      have hlen' : s.regs.r9.toBitVec.toNat <
          ((shrWords (Aq x) (kq x) s.regs.r9.toBitVec.toNat ++ [shrWord (Aq x) (kq x) s.regs.r9.toBitVec.toNat]) ++
            x.o.drop (s.regs.r9.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, shrWords_length, List.length_drop, List.length_singleton]; omega
      rw [hs1, shrWords_succ, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r9.toBitVec (Aq x) hi0,
        List.drop_eq_getElem_cons hi1, pointsToWords64RO_cons,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r9.toBitVec _ hlen', Cells.new_take _ _ _ htk,
        Cells.new_getD _ _ _ htk, Cells.new_drop _ _ _ htk, add8_8]
      xsep hm
    · show 2 ^ 53 + (x.a.length - (s.regs.r9.toBitVec + 1#64).toNat) <
        2 ^ 53 + (x.a.length - s.regs.r9.toBitVec.toNat)
      omega
  ·
    rename_i hge
    simp only [BitVec.ult, hsn, decide_eq_false_iff_not] at hge
    have hi' : s.regs.r9.toBitVec.toNat = mq x - 1 := by omega
    have hsi0 : s.regs.rsi.toBitVec.toNat < (Aq x).length := by omega
    have htk : (shrWords (Aq x) (kq x) s.regs.rsi.toBitVec.toNat).length = s.regs.rsi.toBitVec.toNat :=
      shrWords_length _ _ _
    have hlenO : s.regs.rsi.toBitVec.toNat <
        (shrWords (Aq x) (kq x) s.regs.rsi.toBitVec.toNat ++ x.o.drop s.regs.rsi.toBitVec.toNat).length := by
      simp only [List.length_append, shrWords_length, List.length_drop]; omega
    have hs1 := succ_toNat s.regs.rsi.toBitVec (by omega)
    rw [hi', ← hsn, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.rsi.toBitVec (Aq x) hsi0,
      ConLecheX86.WordArrays.words_splitB _ s.regs.rsi.toBitVec _ hlenO, Cells.out_take _ _ htk, Cells.out_drop _ _ htk]
    xrun hk
    xcut .strip
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, ?_, ?_⟩
      · show (s.regs.rsi.toBitVec + 1#64).toNat ≤ mq x
        omega
      · show natOfWords ((outW x).take (s.regs.rsi.toBitVec + 1#64).toNat) = _
        rw [hs1, hsn, Nat.sub_add_cancel hm0]; exact outW_value x (by omega)
    · show m ⊨ _
      rw [hc1, hdi] at hm
      have hlen' : s.regs.rsi.toBitVec.toNat <
          ((shrWords (Aq x) (kq x) s.regs.rsi.toBitVec.toNat ++
            [shrWord (Aq x) (kq x) s.regs.rsi.toBitVec.toNat]) ++
            x.o.drop (s.regs.rsi.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, shrWords_length, List.length_drop, List.length_singleton]; omega
      rw [a_split x (by omega), outW_top x hm0, ← hsn,
        ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.rsi.toBitVec (Aq x) hsi0,
        ConLecheX86.WordArrays.words_splitB _ s.regs.rsi.toBitVec _ hlen', Cells.new_take _ _ _ htk,
        Cells.new_getD _ _ _ htk, Cells.new_drop _ _ _ htk, shrWord_top _ _ _ (by omega)]
      xsep hm
    · show (s.regs.rsi.toBitVec + 1#64).toNat < 2 ^ 53 + (x.a.length - s.regs.rsi.toBitVec.toNat)
      omega

theorem r_k0 {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .k0 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, hacc, hdi, hsi, hkz, hi⟩ := hpre
  obtain ⟨hrA, hwO, hrS⟩ := hacc
  have hA := Aq_length x
  have hmle := mq_le x
  have hsn : s.regs.rsi.toBitVec.toNat = mq x := by rw [hsi]; exact ofNat_toNat_lt (by omega)
  xrun hk
  ·
    rename_i hlt
    simp only [BitVec.ult, hsn, decide_eq_true_eq] at hlt
    have hi0 : s.regs.r9.toBitVec.toNat < (Aq x).length := by omega
    have htk : ((Aq x).take s.regs.r9.toBitVec.toNat).length = s.regs.r9.toBitVec.toNat := by
      simp only [List.length_take]; omega
    have hlenO : s.regs.r9.toBitVec.toNat <
        ((Aq x).take s.regs.r9.toBitVec.toNat ++ x.o.drop s.regs.r9.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    have hi1 := succ_toNat s.regs.r9.toBitVec (by omega)
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r9.toBitVec (Aq x) hi0,
      ConLecheX86.WordArrays.words_splitB _ s.regs.r9.toBitVec _ hlenO, Cells.out_take _ _ htk, Cells.out_drop _ _ htk]
    xrun hk
    xcut .k0
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, hdi, hsi, hkz, ?_⟩
      show (s.regs.r9.toBitVec + 1#64).toNat ≤ mq x
      omega
    · show m ⊨ _
      have hlen' : s.regs.r9.toBitVec.toNat <
          (((Aq x).take s.regs.r9.toBitVec.toNat ++ [(Aq x).getD s.regs.r9.toBitVec.toNat 0#64]) ++
            x.o.drop (s.regs.r9.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]; omega
      rw [hi1, take_succ_getElem _ hi0, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r9.toBitVec (Aq x) hi0,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r9.toBitVec _ hlen', Cells.new_take _ _ _ htk,
        Cells.new_getD _ _ _ htk, Cells.new_drop _ _ _ htk]
      xsep hm
    · show 2 ^ 53 + (x.a.length - (s.regs.r9.toBitVec + 1#64).toNat) < 2 ^ 53 + (x.a.length - s.regs.r9.toBitVec.toNat)
      omega
  ·
    rename_i hge
    simp only [BitVec.ult, hsn, decide_eq_false_iff_not] at hge
    have hi' : s.regs.r9.toBitVec.toNat = mq x := by omega
    xcut .strip
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, ?_, ?_⟩
      · show s.regs.rsi.toBitVec.toNat ≤ mq x
        omega
      · show natOfWords ((outW x).take s.regs.rsi.toBitVec.toNat) = _
        rw [hsn]; exact outW_value x (by omega)
    · show m ⊨ _
      rw [hi', hdi] at hm
      rw [a_split x (by omega), outW_k0 x hkz]
      xsep hm
    · show s.regs.rsi.toBitVec.toNat < 2 ^ 53 + (x.a.length - s.regs.r9.toBitVec.toNat)
      omega

theorem r_strip {k : Nat} (hk : XInfixAt code k) (x : ShrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natShrC.Outcome 0 x R ra t) .strip := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, hacc, hl, hv⟩ := hpre
  obtain ⟨hrA, hwO, hrS⟩ := hacc
  have hmle := mq_le x
  have hOl := outW_length x hao
  xrun hk
  ·
    rename_i _ hnz
    have hpos : 0 < s.regs.rax.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rax.toBitVec.toNat with h | h
      · exfalso
        have : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
        rw [this] at hnz; exact absurd hnz (by decide)
      · exact h
    have hp1 := pred_toNat _ hpos
    have hlt : (s.regs.rax.toBitVec - 1#64).toNat < (outW x).length := by omega
    rw [ConLecheX86.WordArrays.words_splitB _ (s.regs.rax.toBitVec - 1#64) (outW x) hlt, Cells.addr_top]
    xrun hk
    ·
      rename_i h0
      rw [hp1] at h0
      xcut .strip
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hao, ho53, hwa, hr10⟩, ⟨hrA, hwO, hrS⟩, ?_, ?_⟩
        · show (s.regs.rax.toBitVec - 1#64).toNat ≤ mq x
          omega
        · show natOfWords ((outW x).take (s.regs.rax.toBitVec - 1#64).toNat) = _
          rw [hp1, strip_step _ hpos h0]; exact hv
      · show m ⊨ _
        rw [ConLecheX86.WordArrays.words_splitB _ (s.regs.rax.toBitVec - 1#64) (outW x) hlt, Cells.addr_top,
          BitVec.sub_add_cancel]
        xsep hm
      · show (s.regs.rax.toBitVec - 1#64).toNat < s.regs.rax.toBitVec.toNat
        omega
    ·
      rename_i hne
      rw [hp1] at hne
      xend
      have hres : ShrResult x s.regs.rax.toBitVec (outW x) :=
        result_main x hao _ hl hv (strip_canonical _ (by omega) (Or.inr (by
          intro h; rw [h] at hne; exact absurd hne (by decide))))
      refine sh_ret (outW x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hres ?_
      show m ⊨ _
      rw [hr10, hsp] at hm
      rw [ConLecheX86.WordArrays.words_splitB x.po (s.regs.rax.toBitVec - 1#64) (outW x) hlt, Cells.addr_top,
        BitVec.sub_add_cancel]
      xsep hm
  ·
    rename_i _ hz
    xend
    rw [hr10, hsp] at hm
    have hres : ShrResult x s.regs.rax.toBitVec (outW x) :=
      result_main x hao _ hl hv (strip_canonical _ (by omega) (Or.inl (by rw [hz]; rfl)))
    exact sh_ret (outW x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hres hm

/-! ## The composition and the tie to the pinned text -/

/-- **`nat_shr` (the blocks) meets its contract** on every host that holds its code, at every placement `k`. -/
theorem natShr_meets_code {k : Nat} (hk : XInfixAt code k) :
    natShrC.Meets 0 (Kraken.Labels.label! "nat_shr") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t | .k0 => r_k0 hk x R ra t
         | .strip => r_strip hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end Regions

/-- **`nat_shr` meets `natShrC`.** The code the reader reads from the pinned text of `nat_shr`, placed anywhere
in any host program, meets the contract: for every input `a`, every out buffer with at least `la` words (else
NOFIT, nothing written), every shift count `s`, every caller's frame and return address, the call returns with
the System V registers kept and `out[0, rax)` reading as `Nat.shiftRight (natOfWords a) s`, canonical, only
`out[0, la)` written. -/
theorem nat_shr_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Nat4.fn.nat_shr k) :
    natShrC.Meets 0 (Kraken.Labels.label! "nat_shr") :=
  natShr_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Nat.Shr
