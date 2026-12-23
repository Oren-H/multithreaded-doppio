import ConLecheX86.FlushCone.Prove.Cap16.RehashWord
import ConLecheX86.FlushCone.Prove.Cap16.RehashCuts
import ConLecheX86.Prove.Kit.Atoms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

/-- A bit vector is the literal of its number. -/
theorem bv_of_toNat {w : BitVec 64} {n : Nat} (h : w.toNat = n) (hn : n < 2 ^ 64) :
    w = BitVec.ofNat 64 n := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- `shrq $32; andl $2147483647`: bits 32..62 of a word. -/
theorem hi31 (y : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (y >>> 32) &&& 2147483647#32)).toNat
      = y.toNat / 2 ^ 32 % 2 ^ 31 := by
  have hy := y.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    show ((2147483647#32).toNat) = 2 ^ 31 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Every tag is a small number. -/
theorem tagOf_lt (v : Node) : tagOf v < 2 ^ 64 := by
  cases v with
  | e e => cases e <;> simp only [tagOf] <;> omega
  | l l => cases l <;> simp only [tagOf] <;> omega
  | ls us => simp only [tagOf]; omega
  | n n => cases n <;> simp only [tagOf] <;> omega
  | s y => simp only [tagOf]; omega
  | bs y => simp only [tagOf]; omega

/-- **The hash of a fixed node, as the arm computes it**: the key word 3 times the multiplier, exclusive-or
the key word 1 and the tag byte, times the multiplier again. The model writes every product with the
multiplier FIRST (`genH64`), the machine writes it second (`imulq %r10, %rax`). -/
theorem fix_hash {rdx rcx w : BitVec 64} {v : Node} (hrdx : rdx = genW3 v) (hw : w = genW1 v)
    (hrcx : rcx = BitVec.ofNat 64 (tagOf v)) (hfixed : genFixed v = true) :
    (rdx * HC ^^^ w ^^^ rcx) * HC = genH64 v := by
  rw [hrdx, hw, hrcx, genH64, gen_genFixed_genVar hfixed]
  simp only [Bool.false_eq_true, ite_false]
  rw [BitVec.mul_comm HC (genW3 v),
    BitVec.mul_comm HC (genW3 v * HC ^^^ genW1 v ^^^ BitVec.ofNat 64 (tagOf v))]

/-- The slot word's low half of a fixed node: bits 32..62 of the hash, bit 31 clear. -/
theorem fix_slot {rdx rcx w : BitVec 64} {v : Node} (h : (rdx * HC ^^^ w ^^^ rcx) * HC = genH64 v)
    (hfixed : genFixed v = true) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (((rdx * HC ^^^ w ^^^ rcx) * HC) >>> 32) &&&
      2147483647#32)).toNat = hash32 v := by
  rw [hi31, h, hash32, gen_genFixed_genVar hfixed]
  simp

variable [XHost]

end ConLecheX86.Prove.Cap16
