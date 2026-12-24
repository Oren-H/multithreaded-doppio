import ConLecheX86.Prove.F1.Swar
import ConLecheX86.M6.PinsScan
import X86WP.Rules.Int2

open Kraken.X64

open X86WP.Heap
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.PinsC16.Num4

/-- The four bytes, each xored with '0'. -/
def x4 (D : List (BitVec 8)) : BitVec 32 := wordOfBytes .W32 (D.take 4) ^^^ 808464432#32

/-- The marks: bit 7 of a byte that is no digit, right up to the lowest marked byte (a sum may carry into the bytes above it). -/
def m4 (y : BitVec 32) : BitVec 32 := ((y + 1987475062#32) ||| y) &&& 2155905152#32

/-- The two multiplications. -/
def v4 (y : BitVec 32) : BitVec 32 := (((y * 2561#32) >>> 8 &&& 16711935#32) * 6553601#32) >>> 16

/-- The first four bytes, each xored with `0x30`. -/
def ln (D : List (BitVec 8)) : List Nat := (D.take 4).map (fun b => (b ^^^ 0x30#8).toNat)

variable {D : List (BitVec 8)}

theorem ln_length (h : 4 ≤ D.length) : (ln D).length = 4 := by simp [ln]; omega

theorem ln_lt : ∀ a ∈ ln D, a < 256 := by
  intro a ha
  simp only [ln, List.mem_map] at ha
  obtain ⟨b, _, rfl⟩ := ha
  exact BitVec.isLt _

theorem ln_getElem {i : Nat} (hi : i < (ln D).length) : (ln D)[i] = (D[i]'(by simp [ln] at hi; omega) ^^^ 0x30#8).toNat := by simp [ln]

theorem wob32_toNat (l : List (BitVec 8)) (hl : l.length = 4) : (wordOfBytes .W32 l).toNat = hor (l.map BitVec.toNat) := by
  unfold wordOfBytes
  rw [BitVec.toNat_ofInt, ofBytes_hor]
  have h := hor_lt (l.map BitVec.toNat) map_toNat_lt
  rw [List.length_map, hl] at h
  simp only [Width.bits]
  omega

theorem x4_toNat (h : 4 ≤ D.length) : (x4 D).toNat = hor (ln D) := by
  unfold x4 ln
  rw [BitVec.toNat_xor, wob32_toNat _ (by simp; omega), show (808464432#32).toNat = hor (List.replicate 4 48) from rfl, hor_xor _ _ (by simp; omega) map_toNat_lt (by simp)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_replicate, BitVec.toNat_xor]
  rfl

theorem m4_toNat (h : 4 ≤ D.length) : (m4 (x4 D)).toNat = mark (ln D) := by
  unfold m4 mark
  rw [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_add, x4_toNat h, ln_length h, show (1987475062#32).toNat = hor (List.replicate 4 118) from rfl,
    show (2155905152#32).toNat = hor (List.replicate 4 128) from rfl]

/-- **The first byte is '0'** exactly where the word's low byte is 0. -/
theorem first_zero (h : 4 ≤ D.length) : BitVec.setWidth 8 (x4 D) = 0#8 ↔ D[0] = 0x30#8 := by
  have key : BitVec.setWidth 8 (x4 D) = D[0] ^^^ 0x30#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, x4_toNat h]
    match D, h with
    | b0 :: b1 :: b2 :: b3 :: rest, _ =>
      simp only [ln, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, hor, List.getElem_cons_zero, Nat.reducePow]
      have := (b0 ^^^ 0x30#8).isLt
      omega
  rw [key]
  have e : ∀ b : BitVec 8, (b ^^^ 0x30#8 = 0#8 ↔ b = 0x30#8) := by decide
  exact e _

/-! ## The two multiplications -/

/-- The mask of the first step, on a word given by its four bytes. -/
theorem and_n1 {c0 c1 c2 c3 : Nat} (h0 : c0 < 256) (h1 : c1 < 256) (h2 : c2 < 256) (h3 : c3 < 256) :
    (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) &&& 16711935 = c0 + 65536 * c2 := by
  rw [show c0 + 256 * c1 + 65536 * c2 + 16777216 * c3 = c0 + 256 * (c1 + 256 * (c2 + 256 * (c3 + 256 * 0))) by omega,
    show (16711935 : Nat) = 255 + 256 * (0 + 256 * (255 + 256 * (0 + 256 * 0))) by decide]
  rw [and256 _ _ h0 (show 255 < 256 by decide), and256 _ _ h1 (show 0 < 256 by decide), and256 _ _ h2 (show 255 < 256 by decide), and256 _ _ h3 (show 0 < 256 by decide)]
  simp only [Nat.and_zero, and_low8 h0, and_low8 h2]
  omega

theorem v4_core {y : BitVec 32} {a b c d : Nat} (h0 : a ≤ 9) (h1 : b ≤ 9) (h2 : c ≤ 9) (h3 : d ≤ 9) (hy : y.toNat = hor [a, b, c, d]) : (v4 y).toNat = decv [a, b, c, d] := by
  simp only [hor] at hy
  unfold v4
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [show (2561#32).toNat = 2561 from rfl, show (16711935#32).toNat = 16711935 from rfl, show (6553601#32).toNat = 6553601 from rfl]
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl, show (2 : Nat) ^ 8 = 256 from rfl, show (2 : Nat) ^ 16 = 65536 from rfl]
  have e1 : y.toNat * 2561 % 4294967296 / 256 = (b + 10 * a) + 256 * (c + 10 * b) + 65536 * (d + 10 * c) + 16777216 * 0 := by
    rw [mod_of_eq (r := a + 256 * ((b + 10 * a) + 256 * (c + 10 * b) + 65536 * (d + 10 * c))) (q := 10 * d) (by omega) (by omega)]
    exact div_of_eq (r := a) (by omega) (by omega)
  rw [e1]
  clear e1 hy
  rw [and_n1 (by omega) (by omega) (by omega) (by omega)]
  have e2 : ((b + 10 * a) + 65536 * (d + 10 * c)) * 6553601 % 4294967296 / 65536 = (d + 10 * c) + 100 * (b + 10 * a) := by
    rw [mod_of_eq (r := (b + 10 * a) + 65536 * ((d + 10 * c) + 100 * (b + 10 * a))) (q := 100 * (d + 10 * c)) (by omega) (by omega)]
    exact div_of_eq (r := b + 10 * a) (by omega) (by omega)
  rw [e2]
  simp only [decv, List.foldl]
  omega

theorem v4_gen {y : BitVec 32} (v : List Nat) (hl : v.length = 4) (h9 : ∀ a ∈ v, a ≤ 9) (hy : y.toNat = hor v) : (v4 y).toNat = decv v := by
  match v, hl with
  | [a, b, c, d], _ => exact v4_core (h9 a (by simp)) (h9 b (by simp)) (h9 c (by simp)) (h9 d (by simp)) hy

theorem val_ln {n : Nat} (hn : n ≤ 4) (hd : ∀ i, i < n → ∀ (h : i < D.length), IsD D[i]) : val D n = decv ((ln D).take n) := by
  unfold val ConLeche.Json.digitsValue decv ln
  rw [List.foldl_map, ← List.map_take, List.take_take, Nat.min_eq_left hn, List.foldl_map]
  apply foldl_congr'
  intro acc b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  rw [List.getElem_take, UInt8.toNat_ofBitVec, isD_sub _ (hd i (by simp at hi; omega) _)]

theorem shl_toNat (h : 4 ≤ D.length) {n : Nat} (hn : n ≤ 4) : (x4 D <<< (32 - 8 * n)).toNat = hor (List.replicate (4 - n) 0 ++ (ln D).take n) := by
  have hlen := ln_length h
  have htl : ((ln D).take n).length = n := by rw [List.length_take]; omega
  have hlt : hor ((ln D).take n) < 2 ^ (8 * n) := by
    have := hor_lt ((ln D).take n) (fun a ha => ln_lt a (List.mem_of_mem_take ha))
    rwa [htl] at this
  have hp : 2 ^ (8 * n) * 2 ^ (32 - 8 * n) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  have hb : hor ((ln D).take n) * 2 ^ (32 - 8 * n) < 2 ^ 32 :=
    calc hor ((ln D).take n) * 2 ^ (32 - 8 * n) < 2 ^ (8 * n) * 2 ^ (32 - 8 * n) := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      _ = 2 ^ 32 := hp
  rw [BitVec.toNat_shiftLeft, x4_toNat h, Nat.shiftLeft_eq, hor_append, hor_rep0, Nat.zero_add, List.length_replicate, show 8 * (4 - n) = 32 - 8 * n by omega]
  conv => lhs; rw [← List.take_append_drop n (ln D), hor_append, htl]
  rw [Nat.add_mul, Nat.mul_right_comm (2 ^ (8 * n)), hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mul_comm]

/-- **`n` digits shifted to the top** give their value. -/
theorem v4_upto (h : 4 ≤ D.length) {n : Nat} (hn : n ≤ 4) (hd : ∀ i (hi : i < n), IsD (D[i]'(by omega))) : (v4 (x4 D <<< (32 - 8 * n))).toNat = val D n := by
  have hlen := ln_length h
  rw [v4_gen _ (by simp; omega) ?_ (shl_toNat h hn), decv_rep0, val_ln hn (fun i hi _ => hd i hi)]
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · rw [List.eq_of_mem_replicate ha]; omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi
    rw [List.getElem_take, ln_getElem, ← isD_iff]
    exact hd i (by omega)

/-! ## The marks -/

theorem m4_zero (h : 4 ≤ D.length) : m4 (x4 D) = 0#32 ↔ ∀ i (hi : i < 4), IsD (D[i]'(by omega)) := by
  rw [← BitVec.toNat_inj, m4_toNat h, BitVec.toNat_zero, mark_eq_zero_iff _ ln_lt, List.forall_mem_iff_forall_getElem]
  constructor
  · intro h1 i hi
    rw [isD_iff]
    have := h1 i (by rw [ln_length h]; exact hi)
    rwa [ln_getElem] at this
  · intro h1 i hi
    rw [ln_getElem, ← isD_iff]
    exact h1 i (by rw [ln_length h] at hi; exact hi)

/-- **Four digits.** -/
theorem four (h : 4 ≤ D.length) (hm : m4 (x4 D) = 0#32) : (∀ i (hi : i < 4), IsD (D[i]'(by omega))) ∧ (v4 (x4 D)).toNat = val D 4 := by
  have hd := (m4_zero h).mp hm
  have h1 := v4_upto h (n := 4) (by omega) hd
  rw [show 32 - 8 * 4 = 0 from rfl, BitVec.shiftLeft_zero] at h1
  exact ⟨hd, h1⟩

/-- The number of zeros above the highest one of a word that lies between two powers of two. -/
theorem clz_of_range {x : BitVec 32} {j : Nat} (hj : j < 32) (h1 : 2 ^ j ≤ x.toNat) (h2 : x.toNat < 2 ^ (j + 1)) : x.clz = BitVec.ofNat 32 (31 - j) := by
  have hne : x ≠ 0#32 := by intro h0; rw [h0, BitVec.toNat_zero] at h1; have := Nat.two_pow_pos j; omega
  have hc : x.clz.toNat < 32 := by
    have := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr hne)
    simpa using this
  have h3 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hne
  have h4 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have h5 : j < 32 - x.clz.toNat := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt h1 h4)
  have h6 : 32 - 1 - x.clz.toNat < j + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt h3 h2)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The bytes in the other order. -/
theorem bswap_toNat (a : BitVec 32) : (X86WP.bswap32 a).toNat =
    a.toNat / 16777216 + 256 * (a.toNat / 65536 % 256) + 65536 * (a.toNat / 256 % 256) + 16777216 * (a.toNat % 256) := by
  have app : ∀ {n m : Nat} (x : BitVec n) (y : BitVec m), (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := fun x y => by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  have h := a.isLt
  unfold X86WP.bswap32
  rw [BitVec.toNat_setWidth, app, app, app]
  have e0 : (a.take 8).toNat = a.toNat % 256 := by simp [BitVec.take]
  have e1 : (BitVec.extractLsb' 8 8 a).toNat = a.toNat / 256 % 256 := by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have e2 : (BitVec.extractLsb' 16 8 a).toNat = a.toNat / 65536 % 256 := by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have e3 : (a.drop 24).toNat = a.toNat / 16777216 := by
    simp [BitVec.drop, Nat.shiftRight_eq_div_pow]
    omega
  rw [e0, e1, e2, e3]
  simp only [Nat.reducePow, Nat.reduceSub]
  omega

/-- **Where `bswap`, `bsr` and `xor 31` find the lowest mark.** -/
theorem lowest {m : BitVec 32} {k R : Nat} (hk : k < 4) (h : m.toNat = 2 ^ (8 * k) * (128 + 256 * R)) :
    X86WP.bswap32 m ≠ 0#32 ∧ (31#32 - (X86WP.bswap32 m).clz) ^^^ 31#32 = BitVec.ofNat 32 (8 * k) := by
  have hb := bswap_toNat m
  have hm := m.isLt
  have hr : 2 ^ (31 - 8 * k) ≤ (X86WP.bswap32 m).toNat ∧ (X86WP.bswap32 m).toNat < 2 ^ (31 - 8 * k + 1) := by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals (simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at h hm ⊢; omega)
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, BitVec.toNat_zero] at hr
    have := Nat.two_pow_pos (31 - 8 * k)
    omega
  · rw [clz_of_range (by omega) hr.1 hr.2]
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals decide

/-- **Fewer than four digits**: the first byte that is no digit, found from the marks; the digits before it. -/
theorem less (h : 4 ≤ D.length) (hm : m4 (x4 D) ≠ 0#32) :
    ∃ (k : Nat) (hk : k < 4), (∀ i (hi : i < k), IsD (D[i]'(by omega))) ∧ ¬ IsD (D[k]'(by omega)) ∧ X86WP.bswap32 (m4 (x4 D)) ≠ 0#32 ∧
      (31#32 - (X86WP.bswap32 (m4 (x4 D))).clz) ^^^ 31#32 = BitVec.ofNat 32 (8 * k) ∧ (1 ≤ k → (v4 (x4 D <<< (32 - 8 * k))).toNat = val D k) := by
  have hlen := ln_length h
  have hex : ∃ k, ∃ hk : k < 4, (∀ i (hi : i < k), IsD (D[i]'(by omega))) ∧ ¬ IsD (D[k]'(by omega)) := by
    have hn : ¬ ∀ i (hi : i < 4), IsD (D[i]'(by omega)) := fun hd => hm ((m4_zero h).mpr hd)
    by_cases c0 : IsD (D[0]'(by omega))
    · by_cases c1 : IsD (D[1]'(by omega))
      · by_cases c2 : IsD (D[2]'(by omega))
        · refine ⟨3, by omega, fun i hi => ?_, fun c3 => hn fun i hi => ?_⟩
          · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
            all_goals assumption
          · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            all_goals assumption
        · refine ⟨2, by omega, fun i hi => ?_, c2⟩
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          all_goals assumption
      · refine ⟨1, by omega, fun i hi => ?_, c1⟩
        obtain rfl : i = 0 := by omega
        assumption
    · exact ⟨0, by omega, fun i hi => absurd hi (Nat.not_lt_zero i), c0⟩
  obtain ⟨k, hk, hd, hnd⟩ := hex
  have hkl : k < (ln D).length := by omega
  have hsplit : ln D = (ln D).take k ++ (ln D)[k] :: (ln D).drop (k + 1) := by rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  have hpre : ∀ a ∈ (ln D).take k, a ≤ 9 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi
    rw [List.getElem_take, ln_getElem, ← isD_iff]
    exact hd i (by omega)
  have hdn : 10 ≤ (ln D)[k] := by rw [ln_getElem]; rw [isD_iff] at hnd; omega
  obtain ⟨R, hR⟩ := mark_first ((ln D).take k) (ln D)[k] ((ln D).drop (k + 1)) hpre hdn (ln_lt _ (List.getElem_mem _))
  rw [← hsplit, List.length_take, Nat.min_eq_left (by omega), ← m4_toNat h] at hR
  obtain ⟨l1, l2⟩ := lowest hk hR
  exact ⟨k, hk, hd, hnd, l1, l2, fun _ => v4_upto h (by omega) hd⟩

/-! ## The value -/

/-! ## The pins' reader -/

open ConLecheX86.Model.Pins (rdNat digits isDigit)

end ConLecheX86.F2.Prove.PinsC16.Num4
