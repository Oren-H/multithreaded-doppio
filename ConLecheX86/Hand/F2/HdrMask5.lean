import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.F2.HdrMask5

theorem h3840 : (3840#32).toNat = (2 ^ 4 - 1) <<< 8 := by decide

/-- The flags part of a header with the widened mask: bits 8-11 of the OR. -/
theorem flags5_toNat (x : BitVec 32) : (x &&& 3840#32).toNat = 256 * (x.toNat / 2 ^ 8 % 2 ^ 4) := by
  rw [BitVec.toNat_and, h3840, and_mask]
  omega

/-- **The header word of the widened-mask makers as a sum of its disjoint fields**: tag (bits 0-7), flags (bits
8-11), height class (bits 12-15), range (bits 16-31). -/
theorem word_toNat5 (x y r c tg : BitVec 32) {m k : Nat} (hr : r.toNat = 65536 * m) (hm : m < 65536)
    (hc : c.toNat = 4096 * k) (hk : k < 16) (htg : tg.toNat < 256) :
    (BitVec.setWidth 64 ((((x ||| y) &&& 3840#32 ||| r) ||| c) ||| tg)).toNat =
      tg.toNat + 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4) + 4096 * k + 65536 * m := by
  have hlt := BitVec.isLt ((((x ||| y) &&& 3840#32 ||| r) ||| c) ||| tg)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.toNat_or, BitVec.toNat_and, hr, hc]
  rw [h3840, and_mask]
  generalize hg : (x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4 = g
  have hg16 : g < 16 := by rw [← hg]; exact Nat.mod_lt _ (by decide)
  generalize tg.toNat = q at htg ⊢
  have e0 : g * 2 ^ 8 ||| 65536 * m ||| 4096 * k = (65536 * m ||| 4096 * k) ||| g * 2 ^ 8 := by
    rw [Nat.or_assoc, Nat.or_comm]
  have e1 : 65536 * m ||| 4096 * k = 65536 * m + 4096 * k :=
    (Nat.two_pow_add_eq_or_of_lt (i := 16) (by omega) m).symm
  have e2 : 65536 * m + 4096 * k ||| g * 2 ^ 8 = 65536 * m + 4096 * k + g * 2 ^ 8 := by
    have e : 65536 * m + 4096 * k = 2 ^ 12 * (16 * m + k) := by omega
    rw [e]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 12) (by omega) _).symm
  have e3 : 65536 * m + 4096 * k + g * 2 ^ 8 = 2 ^ 8 * (256 * m + 16 * k + g) := by omega
  rw [e0, e1, e2, e3, ← Nat.two_pow_add_eq_or_of_lt (by omega : q < 2 ^ 8)]
  omega

/-- Bit 11 of a word whose value is `tag + 256 * g + 4096 * k + 65536 * m` (tag below 256, `g` below 16) is bit 3
of `g`. -/
theorem fld11_of_toNat {w : BitVec 64} {q g k m : Nat} (hw : w.toNat = q + 256 * g + 4096 * k + 65536 * m)
    (hq : q < 256) (hg : g < 16) : fld w 11 1 = g / 8 % 2 := by
  unfold fld
  rw [hw]
  omega

/-- Bit 3 of the flags field `(z / 2^8) % 2^4` is bit 11 of `z`. -/
theorem flags5_bit3 (z : Nat) : z / 2 ^ 8 % 2 ^ 4 / 8 % 2 = z / 2 ^ 11 % 2 := by
  omega

/-- Bit 11 of an OR of natural numbers. -/
theorem testBit11_or (a b : Nat) :
    decide ((a ||| b) / 2 ^ 11 % 2 = 1) = (decide (a / 2 ^ 11 % 2 = 1) || decide (b / 2 ^ 11 % 2 = 1)) := by
  have e : ∀ z : Nat, decide (z / 2 ^ 11 % 2 = 1) = z.testBit 11 := fun z => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [e, e, e, Nat.testBit_or]

/-- Bit 11 of a unit read as a header word (`hdrAt us j = (us.getD j 0).setWidth 64`): the unit's own bit 11. -/
theorem fld11_setWidth (u : BitVec 32) : fld (u.setWidth 64) 11 1 = u.toNat / 2 ^ 11 % 2 := by
  unfold fld
  have h : u.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le u.isLt (by decide)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.pow_one]

/-- **Bit 11 of the widened-mask header word is the OR of the two children's bit 11** (the step every maker's
`FvrW` takes): for the word of `word_toNat5`. -/
theorem fld11_word5 (x y r c tg : BitVec 32) {m k : Nat} (hr : r.toNat = 65536 * m) (hm : m < 65536)
    (hc : c.toNat = 4096 * k) (hk : k < 16) (htg : tg.toNat < 256) :
    decide (fld (BitVec.setWidth 64 ((((x ||| y) &&& 3840#32 ||| r) ||| c) ||| tg)) 11 1 = 1) =
      (decide (fld (x.setWidth 64) 11 1 = 1) || decide (fld (y.setWidth 64) 11 1 = 1)) := by
  rw [fld11_of_toNat (word_toNat5 x y r c tg hr hm hc hk htg) htg (Nat.mod_lt _ (by decide)), flags5_bit3,
    fld11_setWidth, fld11_setWidth, testBit11_or]

end ConLecheX86.Hand.F2.HdrMask5
