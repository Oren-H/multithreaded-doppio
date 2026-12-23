import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Hand.Lx.Contracts

open Kraken.X64

open ConLecheX86.Hand.Lx

namespace ConLecheX86.Hand.Prove.F5c.GxFacts

theorem lxSlot_lt (t : BitVec 64) : lxSlot t < 2 ^ 20 := Nat.mod_lt _ (by decide)

/-- The text's offset `((t * HC) >> 32) & 16777200` is `16 * lxSlot t`. -/
theorem lx_off (t : BitVec 64) :
    ((LHC * t) >>> 32 &&& 16777200#64) = BitVec.ofNat 64 (16 * lxSlot t) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have hm : (16777200#64).toNat = (2 ^ 20 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul]
  have hs := lxSlot_lt t
  unfold lxSlot at hs ⊢
  have e : (2 : Nat) ^ 32 * 2 ^ 4 = 2 ^ 36 := by decide
  rw [e]
  omega

/-- The entry's address at the probe, as the text adds it (`addq 3632(%r14), %rcx` after the mask). -/
theorem lx_addr (base t : BitVec 64) :
    ((LHC * t) >>> 32 &&& 16777200#64) + base = base + BitVec.ofNat 64 (16 * lxSlot t) := by
  rw [lx_off, BitVec.add_comm]

/-! ## The key word -/

theorem pack_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : 2 ^ 32 * a + b < 2 ^ 64 := by omega

/-- The low half of the key word is the count (`r12d`). -/
theorem keyW_lo {us n : Nat} (hus : us < 2 ^ 32) (hn : n < 2 ^ 32) :
    (keyW us n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, keyW, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pack_lt hus hn),
    Nat.mod_eq_of_lt hn]
  omega

/-! ## The name loop -/

end ConLecheX86.Hand.Prove.F5c.GxFacts
