import ConLecheX86.Prove.Kept.View
import X86WP.Loop.Tactic
import X86WP.Heap.FldSimp
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept.PmGet

variable [XHost]

omit [XHost] in
theorem key_eq {rsi rdi : BitVec 64} {a b : Nat} (hdi : rdi.toNat = a) (ha : a < 2 ^ 32)
    (hsi : rsi.toNat % 2 ^ 32 = b) : rsi <<< 32 ||| rdi = PairImg.key a b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, PairImg.key, BitVec.toNat_ofNat, hdi]
  have hb : b < 2 ^ 32 := hsi ▸ Nat.mod_lt _ (by decide)
  have h1 : rsi.toNat <<< 32 % 2 ^ 64 = 2 ^ 32 * b := by
    rw [Nat.shiftLeft_eq, ← hsi, Nat.mul_comm rsi.toNat]
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_mod_mul_left]
  rw [h1, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
theorem cnt_eq {lg : Nat} (hlg : lg ≤ 26) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 8 (BitVec.ofNat 64 (59 - lg)))))).toNat &&& 63 = 59 - lg := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

omit [XHost] in
theorem and_m32 (y : BitVec 64) : (y &&& 18446744073709551584#64).toNat = 32 * (y.toNat / 32) := by
  rw [show (18446744073709551584#64 : BitVec 64) = BitVec.allOnes 64 <<< 5 by decide,
    ← BitVec.shiftLeft_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := y.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
theorem off_eq {lg : Nat} (hlg : lg ≤ 26) (y : BitVec 64) :
    ((y >>> (59 - lg)) &&& 18446744073709551584#64).toNat = 32 * (y.toNat / 2 ^ (64 - lg)) := by
  rw [and_m32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [show 2 ^ (64 - lg) = 2 ^ (59 - lg) * 32 by
    rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.pow_add]; congr 1; omega]

omit [XHost] in
theorem set_lt (p : PairImg) (a b : Nat) (_hlg : p.lg ≤ 26) : p.set a b < 2 ^ p.lg := by
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

omit [XHost] in
/-- The offset the text computes, `(key * K) >> 27` under the state's word `(sets - 1) * 32`, is `32 *` the key's set. -/
theorem offS_eq (p : PairImg) (a b : Nat) (hlg : p.lg ≤ 26) :
    ((PairImg.key a b * 18446744072069020081#64) >>> 27 &&& BitVec.ofNat 64 ((2 ^ p.lg - 1) * 32)).toNat = 32 * p.set a b := by
  unfold PairImg.set
  rw [BitVec.mul_comm]
  generalize 18446744072069020081#64 * PairImg.key a b = x
  have hp : 2 ^ p.lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hlg
  have h1 : 1 ≤ 2 ^ p.lg := Nat.one_le_two_pow
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
    show (2 ^ p.lg - 1) * 32 = (2 ^ p.lg - 1) <<< 5 from by rw [Nat.shiftLeft_eq]]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, show 32 * (x.toNat / 2 ^ 32 % 2 ^ p.lg) =
    (x.toNat / 2 ^ 32 % 2 ^ p.lg) <<< 5 from by rw [Nat.shiftLeft_eq, Nat.mul_comm], Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases h5 : 5 ≤ i
  · rw [show i - 5 + 32 = i + 27 by omega]
    simp [h5, Bool.and_comm]
  · simp [h5]

omit [XHost] in
/-- **The address of the key's set**, as the text computes it. -/
theorem adr_eq (p : PairImg) (a b : Nat) (hlg : p.lg ≤ 26) (hw : p.base.toNat + 32 * p.set a b < 2 ^ 64) :
    (p.base + ((PairImg.key a b * 18446744072069020081#64) >>> 27 &&& BitVec.ofNat 64 ((2 ^ p.lg - 1) * 32))).toNat =
      p.base.toNat + 32 * p.set a b := by
  rw [BitVec.toNat_add, offS_eq p a b hlg, Nat.mod_eq_of_lt hw]

omit [XHost] in
/-- The text's offset under a name of its own, with the address it gives. Taken apart by `obtain`, the name stays closed in the
finished term; under `generalize` the kernel meets the product with the literal multiplier again and unrolls it. -/
theorem adr_ex (p : PairImg) (a b : Nat) (hlg : p.lg ≤ 26) (hw : p.base.toNat + 32 * p.set a b < 2 ^ 64) :
    ∃ o, ((PairImg.key a b * 18446744072069020081#64) >>> 27 &&& BitVec.ofNat 64 ((2 ^ p.lg - 1) * 32)) = o ∧
      (p.base + o).toNat = p.base.toNat + 32 * p.set a b := ⟨_, rfl, adr_eq p a b hlg hw⟩

omit [XHost] in
theorem towerQ (e : Bool) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat))) =
      BitVec.ofNat 64 e.toNat := by
  cases e <;> decide

omit [XHost] in
theorem idxc {r base : BitVec 64} {j : Nat} (c : Nat) (hc : c < 32)
    (hr : r.toNat = base.toNat + 32 * j) (hw : base.toNat + 32 * j + 32 < 2 ^ 64) :
    (r + BitVec.ofNat 64 c - base).toNat = 32 * j + c := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr]
  have := base.isLt
  omega

omit [XHost] in
theorem idx0 {r base : BitVec 64} {j : Nat}
    (hr : r.toNat = base.toNat + 32 * j) (hw : base.toNat + 32 * j + 32 < 2 ^ 64) :
    (r - base).toNat = 32 * j := by
  rw [BitVec.toNat_sub, hr]
  have := base.isLt
  omega

omit [XHost] in
theorem tb_eq (w : BitVec 64) (e : Bool) :
    BitVec.setWidth 8 (w >>> (8 * 1)) = BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat) ↔
      X86WP.Heap.fld w.toNat 8 8 = e.toNat := by
  rw [BitVec.toNat_eq]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    X86WP.Heap.fld, Nat.mul_one]
  have := Bool.toNat_le e
  constructor <;> intro h <;> omega

omit [XHost] in
theorem ne_of_beq {n : Nat} {w v : BitVec n} (h : (w == v) = false) : w ≠ v := fun h' => by
  rw [h', beq_self_eq_true] at h; exact Bool.noConfusion h

omit [XHost] in
theorem tb_ne {w : BitVec 64} {e : Bool}
    (h : (BitVec.setWidth 8 (w >>> (8 * 1)) == BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat)) = false) :
    X86WP.Heap.fld w.toNat 8 8 ≠ e.toNat := fun h' => ne_of_beq h ((tb_eq w e).mpr h')

omit [XHost] in
theorem byte0 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 w))).toNat = X86WP.Heap.fld w.toNat 0 8 := by
  simp only [BitVec.toNat_setWidth, X86WP.Heap.fld, Nat.pow_zero, Nat.div_one]
  omega

omit [XHost] in
/-- A byte read into a register and 1 added. -/
theorem byte1 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 w) + 1#32)).toNat = X86WP.Heap.fld w.toNat 0 8 + 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, X86WP.Heap.fld, Nat.pow_zero, Nat.div_one]
  omega

omit [XHost] in
theorem way_hit {p : PairImg} {o : Nat} {e : Bool} {a b : Nat} (hk : p.ws.getD o 0#64 = PairImg.key a b)
    (ht : X86WP.Heap.fld (p.ws.getD (o + 1) 0#64).toNat 8 8 = e.toNat) :
    p.wayRead o e a b = some (X86WP.Heap.fld (p.ws.getD (o + 1) 0#64).toNat 0 8 + 1) := by
  unfold PairImg.wayRead PairImg.word; rw [ite_eq_left ⟨hk, ht⟩]

omit [XHost] in
theorem way_missK {p : PairImg} {o : Nat} {e : Bool} {a b : Nat} (hk : p.ws.getD o 0#64 ≠ PairImg.key a b) :
    p.wayRead o e a b = none := by
  unfold PairImg.wayRead PairImg.word; rw [ite_eq_right (fun h => hk h.1)]

omit [XHost] in
theorem way_missT {p : PairImg} {o : Nat} {e : Bool} {a b : Nat}
    (ht : X86WP.Heap.fld (p.ws.getD (o + 1) 0#64).toNat 8 8 ≠ e.toNat) :
    p.wayRead o e a b = none := by
  unfold PairImg.wayRead PairImg.word; rw [ite_eq_right (fun h => ht h.2)]

omit [XHost] in
theorem get_w0 {p : PairImg} {e : Bool} {a b v : Nat} (h : p.wayRead (4 * p.set a b) e a b = some v) :
    p.get e a b = v := by
  unfold PairImg.get; rw [h]

omit [XHost] in
theorem get_w1 {p : PairImg} {e : Bool} {a b v : Nat} (h0 : p.wayRead (4 * p.set a b) e a b = none)
    (h : p.wayRead (4 * p.set a b + 2) e a b = some v) : p.get e a b = v := by
  unfold PairImg.get; rw [h0, h]

omit [XHost] in
theorem get_miss {p : PairImg} {e : Bool} {a b : Nat} (h0 : p.wayRead (4 * p.set a b) e a b = none)
    (h1 : p.wayRead (4 * p.set a b + 2) e a b = none) : p.get e a b = 0 := by
  unfold PairImg.get; rw [h0, h1]

end ConLecheX86.Prove.Kept.PmGet

namespace ConLecheX86.Prove.Kept.PmGet

variable [XHost]

end ConLecheX86.Prove.Kept.PmGet
