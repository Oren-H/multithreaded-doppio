import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-- The shift count `movzbl 336(%r14), %ecx; shrq %cl, %rax` reads from the cell `61 - lg`. -/
theorem shamt8 {lg : Nat} (h1 : 1 ≤ lg) (h2 : lg ≤ 56) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
      (BitVec.ofNat 64 (61 - lg)))))).toNat &&& 63 = 61 - lg := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `andq $-8`. -/
theorem and_m8_toNat (y : BitVec 64) : (y &&& 18446744073709551608#64).toNat = 8 * (y.toNat / 8) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551608#64).toNat = (2 ^ 61 - 1) <<< 3 := by decide
  rw [hm, and_mask]
  have := y.isLt
  omega

/-- The home slot's byte offset: `8 *` T_GEN's `home`. -/
theorem home8 (t : GenImg) (v : Node) (h1 : 1 ≤ t.lg) (h2 : t.lg ≤ 56) :
    (genH64 v >>> (61 - t.lg) &&& 18446744073709551608#64).toNat = 8 * t.home v := by
  unfold GenImg.home
  rw [and_m8_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have e : 2 ^ (61 - t.lg) * 8 = 2 ^ (64 - t.lg) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    congr 1
    omega
  rw [e]

/-- The probe's step: `addq $8, %rax; andq 328(%r14), %rax` (the mask cell `(n-1)*8`). -/
theorem wrap8 (t : GenImg) {r : BitVec 64} {i : Nat} (hr : r.toNat = 8 * i) (hi : i < t.n)
    (hlg : t.lg ≤ 56) :
    ((r + 8#64) &&& BitVec.ofNat 64 ((t.n - 1) * 8)).toNat = 8 * ((i + 1) % t.n) := by
  have hn : t.n = 2 ^ t.lg := rfl
  have hpow : 2 ^ t.lg ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hlg
  have hpos : 1 ≤ 2 ^ t.lg := Nat.one_le_two_pow
  rw [hn] at hi ⊢
  rw [BitVec.toNat_and, BitVec.toNat_add, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e1 : (8 * i + 8 % 2 ^ 64) % 2 ^ 64 = 8 * (i + 1) := by omega
  have e2 : (2 ^ t.lg - 1) * 8 % 2 ^ 64 = (2 ^ t.lg - 1) <<< 3 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [e1, e2, and_mask]
  have e3 : 8 * (i + 1) / 2 ^ 3 = i + 1 := by omega
  rw [e3, Nat.mul_comm]

/-- The hash of a fixed node as the makers compute it: `((w3 * C) xor w1 xor tag) * C`. -/
theorem genH64_fix {v : Node} (hf : genVar v = false) :
    genH64 v = (genW3 v * 11400714819323198485#64 ^^^ genW1 v ^^^ BitVec.ofNat 64 (tagOf v)) *
      11400714819323198485#64 := by
  unfold genH64
  rw [hf]
  simp only [Bool.false_eq_true, ite_false]
  rw [BitVec.mul_comm, BitVec.mul_comm HC]
  rfl

/-- `hash32` of a fixed node as the makers compute it in `r10`: `shrq $32` of the hash, `andl $0x7fffffff`. -/
theorem hash32_reg {v : Node} (hf : genVar v = false) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (genH64 v >>> 32) &&& 2147483647#32) =
      BitVec.ofNat 64 (hash32 v) := by
  apply BitVec.eq_of_toNat_eq
  unfold hash32
  rw [hf]
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (2147483647 : Nat) % 2 ^ 32 = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := (genH64 v).isLt
  omega

end ConLecheX86.Prove.Store
