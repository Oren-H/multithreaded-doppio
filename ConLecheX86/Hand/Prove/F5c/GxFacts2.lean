import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Hand.Lx.Contracts

open Kraken.X64

open ConLecheX86.Hand.Lx

namespace ConLecheX86.Hand.Prove.F5c.GxFacts

theorem lxSlot_lt (t : BitVec 64) : lxSlot t < 2 ^ 20 := Nat.mod_lt _ (by decide)

/-- The text's offset `((t * LHK) >> 20) & 16777200`, taken in the low 32 bits, is `16 * lxSlot t`. -/
theorem lx_off (t : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((t * LHK) >>> 20) &&& 16777200#32) = BitVec.ofNat 64 (16 * lxSlot t) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have hm : (16777200#32).toNat = (2 ^ 20 - 1) <<< 4 := by decide
  have hs := lxSlot_lt t
  unfold lxSlot at hs ⊢
  generalize (t * LHK).toNat = x at hs ⊢
  rw [hm, ConLecheX86.Prove.Store.and_mask, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  lia

/-- A byte of slot `j`, from the address as the text names it (`K` = `301989888 + d` from `%r14 + %rcx`). -/
theorem lx_eaK {S lxb : BitVec 64} (h : lxb = S + oLxTab) {j : Nat} (hj : j < 2 ^ 20) {K : BitVec 64} (d : BitVec 64) (hK : K = oLxTab + d) (hd : d.toNat < 16) :
    (S + BitVec.ofNat 64 (16 * j) + K - lxb).toNat = 16 * j + d.toNat := by
  subst hK h
  generalize oLxTab = c
  have e : S + BitVec.ofNat 64 (16 * j) + (c + d) - (S + c) = BitVec.ofNat 64 (16 * j) + d := by
    generalize BitVec.ofNat 64 (16 * j) = a
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem lx_ea0 {S lxb : BitVec 64} (h : lxb = S + oLxTab) {j : Nat} (hj : j < 2 ^ 20) :
    (S + BitVec.ofNat 64 (16 * j) + 301989888#64 - lxb).toNat = 16 * j := lx_eaK h hj 0#64 (by decide) (by decide)

theorem lx_ea8 {S lxb : BitVec 64} (h : lxb = S + oLxTab) {j : Nat} (hj : j < 2 ^ 20) :
    (S + BitVec.ofNat 64 (16 * j) + 301989896#64 - lxb).toNat = 16 * j + 8 := lx_eaK h hj 8#64 (by decide) (by decide)

theorem lx_ea12 {S lxb : BitVec 64} (h : lxb = S + oLxTab) {j : Nat} (hj : j < 2 ^ 20) :
    (S + BitVec.ofNat 64 (16 * j) + 301989900#64 - lxb).toNat = 16 * j + 12 := lx_eaK h hj 12#64 (by decide) (by decide)

/-- The slot's cells from the address as the text names it. -/
theorem lx_ad {S lxb : BitVec 64} (h : lxb = S + oLxTab) (o : BitVec 64) (d : Nat) :
    S + o + BitVec.ofNat 64 (301989888 + d) = lxb + o + BitVec.ofNat 64 d := by
  rw [h, ← BitVec.ofNat_add_ofNat 301989888 d]
  show S + o + (oLxTab + _) = _
  generalize oLxTab = c
  generalize BitVec.ofNat 64 d = b
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem lx_ad0 {S lxb : BitVec 64} (h : lxb = S + oLxTab) (o : BitVec 64) : S + o + 301989888#64 = lxb + o :=
  (lx_ad h o 0).trans (BitVec.add_zero _)

theorem lx_ad8 {S lxb : BitVec 64} (h : lxb = S + oLxTab) (o : BitVec 64) : S + o + 301989896#64 = lxb + o + 8#64 := lx_ad h o 8

theorem lx_ad12 {S lxb : BitVec 64} (h : lxb = S + oLxTab) (o : BitVec 64) : S + o + 301989900#64 = lxb + o + 12#64 := lx_ad h o 12

/-! ## The key word -/

theorem pack_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : 2 ^ 32 * a + b < 2 ^ 64 := by lia

/-- The low half of the key word is the count (`r12d`). -/
theorem keyW_lo {us n : Nat} (hus : us < 2 ^ 32) (hn : n < 2 ^ 32) :
    (keyW us n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, keyW, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pack_lt hus hn),
    Nat.mod_eq_of_lt hn]
  lia

/-! ## The name loop -/

end ConLecheX86.Hand.Prove.F5c.GxFacts
