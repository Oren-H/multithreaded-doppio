import ConLecheX86.Prove.Store.StoreLemmas

open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.AppKey

theorem mul_nowrap {x : BitVec 64} {a : Nat} (hx : x.toNat = a) (ha : a < 2 ^ 32) : (x * 1073741824#64).toNat = a * 2 ^ 30 := by
  rw [BitVec.toNat_mul, hx, BitVec.toNat_ofNat]; lia

theorem key_mul {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) :
    x + y * 1073741824#64 * 4#64 = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, mul_nowrap hy ha, hx, pack_toNat hf ha, BitVec.toNat_ofNat]; lia

theorem arg_back {x : BitVec 64} {a : Nat} (hx : x.toNat = a) (ha : a < 2 ^ 32) : ((x * 1073741824#64) >>> 30).toNat = a := by
  rw [BitVec.toNat_ushiftRight, mul_nowrap hx ha, Nat.shiftRight_eq_div_pow]; lia

end ConLecheX86.F2.Prove.Store.AppKey
