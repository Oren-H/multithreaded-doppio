import ConLecheX86.Prove.F1.Swar
import X86WP.Rules.Int2

open Kraken.X64

namespace ConLecheX86.Prove.F1.Swar

/-- `mk L` is `2^(8n) (128 + 256 R)` for the position `n` of the first non-digit (the first part of `ctz_mk`). -/
theorem mk_toNat_first {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) {n : Nat} (hn : n < 8)
    (hd : ∀ i (hi : i < n), IsD (bs[i]'(by omega))) (hnd : ¬ IsD (bs[n]'(by omega))) :
    ∃ R, (mk bs).toNat = 2 ^ (8 * n) * (128 + 256 * R) := by
  have hlen := dl_length h8
  have hnl : n < (dl bs).length := by omega
  have hsplit : dl bs = (dl bs).take n ++ (dl bs)[n] :: (dl bs).drop (n + 1) := by
    rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  have hpre : ∀ a ∈ (dl bs).take n, a ≤ 9 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi
    rw [List.getElem_take, dl_getElem, ← isD_iff]
    exact hd i (by omega)
  have hdn : 10 ≤ (dl bs)[n] := by
    rw [dl_getElem]; rw [isD_iff] at hnd; omega
  have hdn' : (dl bs)[n] < 256 := dl_lt _ (List.getElem_mem _)
  obtain ⟨R, hR⟩ := mark_first ((dl bs).take n) (dl bs)[n] ((dl bs).drop (n + 1)) hpre hdn hdn'
  rw [← hsplit, List.length_take, Nat.min_eq_left (by omega)] at hR
  exact ⟨R, by rw [mk_toNat h8, hR]⟩

/-- `bswap64` (Kraken's byte reversal, as the rule library writes it) as a number: byte `k` of `a` at byte `7 - k`.
The eight bytes are named first so that the last `omega` sees a linear goal. -/
theorem bswap64_toNat (a : BitVec 64) : (X86WP.bswap64 a).toNat =
    a.toNat % 256 * 2 ^ 56 + a.toNat / 2 ^ 8 % 256 * 2 ^ 48 + a.toNat / 2 ^ 16 % 256 * 2 ^ 40 +
      a.toNat / 2 ^ 24 % 256 * 2 ^ 32 + a.toNat / 2 ^ 32 % 256 * 2 ^ 24 + a.toNat / 2 ^ 40 % 256 * 2 ^ 16 +
      a.toNat / 2 ^ 48 % 256 * 2 ^ 8 + a.toNat / 2 ^ 56 % 256 := by
  unfold X86WP.bswap64 BitVec.take BitVec.drop
  simp only [BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.reduceSub, Nat.reducePow, Nat.div_one]
  have h0 : a.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  have h1 : a.toNat / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h2 : a.toNat / 65536 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h3 : a.toNat / 16777216 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h4 : a.toNat / 4294967296 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h5 : a.toNat / 1099511627776 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h6 : a.toNat / 281474976710656 % 256 < 256 := Nat.mod_lt _ (by decide)
  have h7 : a.toNat / 72057594037927936 % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize a.toNat % 256 = b0 at *
  generalize a.toNat / 256 % 256 = b1 at *
  generalize a.toNat / 65536 % 256 = b2 at *
  generalize a.toNat / 16777216 % 256 = b3 at *
  generalize a.toNat / 4294967296 % 256 = b4 at *
  generalize a.toNat / 1099511627776 % 256 = b5 at *
  generalize a.toNat / 281474976710656 % 256 = b6 at *
  generalize a.toNat / 72057594037927936 % 256 = b7 at *
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem bsr_toNat' {a : BitVec 64} (ha : a ≠ 0#64) :
    (63#64 - BitVec.clz a).toNat = Nat.log2 a.toNat := by
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide : 0 < 64) ha
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := a)
  have hne : a.toNat ≠ 0 := by
    intro h; apply ha; apply BitVec.eq_of_toNat_eq; simp [h]
  have hc : (BitVec.clz a).toNat < 64 := by
    apply Nat.lt_of_not_le
    intro hc
    have h0 : 64 - (BitVec.clz a).toNat = 0 := by omega
    rw [h0] at h2
    omega
  have hlog : Nat.log2 a.toNat = 63 - (BitVec.clz a).toNat := by
    rw [Nat.log2_eq_iff hne]
    refine ⟨?_, ?_⟩
    · exact h1
    · have h3 : 63 - (BitVec.clz a).toNat + 1 = 64 - (BitVec.clz a).toNat := by omega
      rw [h3]; exact h2
  rw [hlog, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-- `bswap m` for the mask of a word whose first non-digit is at `n`: its value lies in `[2^(63-8n), 2^(64-8n))`. -/
theorem bswap_mk_bounds {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) {n : Nat} (hn : n < 8)
    (hd : ∀ i (hi : i < n), IsD (bs[i]'(by omega))) (hnd : ¬ IsD (bs[n]'(by omega))) :
    2 ^ (63 - 8 * n) ≤ (X86WP.bswap64 (mk bs)).toNat ∧ (X86WP.bswap64 (mk bs)).toNat < 2 ^ (63 - 8 * n + 1) := by
  obtain ⟨R, hR⟩ := mk_toNat_first h8 hn hd hnd
  have hlt := (mk bs).isLt
  rw [bswap64_toNat, hR]
  rw [hR] at hlt
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  all_goals (simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at hlt ⊢; omega)

theorem bswap_mk_ne {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) {n : Nat} (hn : n < 8)
    (hd : ∀ i (hi : i < n), IsD (bs[i]'(by omega))) (hnd : ¬ IsD (bs[n]'(by omega))) :
    X86WP.bswap64 (mk bs) ≠ 0#64 := by
  intro h0
  have hb := (bswap_mk_bounds h8 hn hd hnd).1
  rw [h0, BitVec.toNat_zero] at hb
  have := Nat.two_pow_pos (63 - 8 * n)
  omega

/-- **The position**: the value `ecx` holds after `bswapq %rdx; bsrq %rdx, %rcx; xorl $63, %ecx` is `8n`. -/
theorem pos_bswap_mk {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) {n : Nat} (hn : n < 8)
    (hd : ∀ i (hi : i < n), IsD (bs[i]'(by omega))) (hnd : ¬ IsD (bs[n]'(by omega))) :
    (BitVec.setWidth 32 (63#64 - (X86WP.bswap64 (mk bs)).clz) ^^^ 63#32).toNat = 8 * n := by
  have hne := bswap_mk_ne h8 hn hd hnd
  have hb := bswap_mk_bounds h8 hn hd hnd
  have hnz : (X86WP.bswap64 (mk bs)).toNat ≠ 0 := by
    intro h; apply hne; apply BitVec.eq_of_toNat_eq; simp [h]
  have hlog : Nat.log2 (X86WP.bswap64 (mk bs)).toNat = 63 - 8 * n := (Nat.log2_eq_iff hnz).2 hb
  have hv : 63#64 - (X86WP.bswap64 (mk bs)).clz = BitVec.ofNat 64 (63 - 8 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [bsr_toNat' hne, hlog, BitVec.toNat_ofNat]
    omega
  rw [hv]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  all_goals decide

/-- The main path's position step (`movl %ecx, %edx; shrl $3, %edx`, the stored `advance` for `8n`). -/
theorem advance8 {E : BitVec 32} {n : Nat} (hE : E.toNat = 8 * n) (hn : n < 8) :
    BitVec.setWidth 64 (E >>> 3) = BitVec.ofNat 64 n := by
  have hE' : E = BitVec.ofNat 32 (8 * n) := by
    apply BitVec.eq_of_toNat_eq; rw [hE, BitVec.toNat_ofNat]; omega
  subst hE'
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  all_goals decide

/-- The shift count of the main path (`negl %ecx; shlq %cl, %rax`) for `ecx = 8n`. -/
theorem shift_count8 {E : BitVec 32} {n : Nat} (hE : E.toNat = 8 * n) (h1 : 1 ≤ n) (hn : n < 8) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (-E))).toNat &&& 63 = 64 - 8 * n := by
  have hE' : E = BitVec.ofNat 32 (8 * n) := by
    apply BitVec.eq_of_toNat_eq; rw [hE, BitVec.toNat_ofNat]; omega
  subst hE'
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  all_goals decide

/-- The zero cut's fact from `ecx = 8n` (the register holds `setWidth 64 E`). -/
theorem zero32 {E : BitVec 32} {n : Nat} (hE : E.toNat = 8 * n) (hn : n < 8) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 E)).toNat = 8 * n := by
  simp only [BitVec.toNat_setWidth, hE, Nat.reducePow]
  omega

theorem pos_zero {E : BitVec 32} {n : Nat} (hE : E.toNat = 8 * n) : E = 0#32 ↔ n = 0 := by
  rw [← BitVec.toNat_inj, hE, BitVec.toNat_zero]
  omega

end ConLecheX86.Prove.F1.Swar
