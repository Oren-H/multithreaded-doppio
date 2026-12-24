import ConLecheX86.Prove.Store.HotLemmas

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-! ## Masks on natural numbers -/

/-- A contiguous mask `(2^k - 1) << lo` keeps the field `[lo, lo+k)`. -/
theorem and_mask (z lo k : Nat) : z &&& ((2 ^ k - 1) <<< lo) = z / 2 ^ lo % 2 ^ k * 2 ^ lo := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : lo ≤ i
  · have e : lo + (i - lo) = i := by omega
    simp only [ge_iff_le, h, decide_true, Bool.true_and, e]
    exact Bool.and_comm _ _
  · simp only [ge_iff_le, h, decide_false, Bool.false_and, Bool.and_false]

/-- `rdx = rsi << 32 | rdi` is the key `pack f a`. -/
theorem key_regs {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32)
    (ha : a < 2 ^ 32) : y <<< 32 ||| x = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hx, hy, pack_toNat hf ha, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a * 2 ^ 32 < 2 ^ 64), Nat.mul_comm a (2 ^ 32),
    ← Nat.two_pow_add_eq_or_of_lt hf]
  omega

/-- The shift count `movzbl 144(%r14), %ecx; shrq %cl, %rax` reads from the cell `62 - lg`. -/
theorem shamt {lg : Nat} (h1 : 1 ≤ lg) (h2 : lg ≤ 56) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
      (BitVec.ofNat 64 (62 - lg)))))).toNat &&& 63 = 62 - lg := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `andq $-4`. -/
theorem and_m4_toNat (y : BitVec 64) : (y &&& 18446744073709551612#64).toNat = 4 * (y.toNat / 4) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551612#64).toNat = (2 ^ 62 - 1) <<< 2 := by decide
  rw [hm, and_mask]
  have := y.isLt
  omega

/-- The home slot's byte offset. -/
theorem home_rax (t : HotImg) (k : BitVec 64) (h1 : 1 ≤ t.lg) (h2 : t.lg ≤ 56) :
    ((11400714819323198485#64 * k) >>> (62 - t.lg) &&& 18446744073709551612#64).toNat = 4 * t.home k := by
  unfold HotImg.home
  rw [and_m4_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have e : 2 ^ (62 - t.lg) * 4 = 2 ^ (64 - t.lg) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
    congr 1
    omega
  rw [e]
  rfl

/-- The probe's step: `addq $4, %rax; andq 136(%r14), %rax` (the mask cell `(n-1)*4`). -/
theorem wrap_toNat (t : HotImg) {r : BitVec 64} {i : Nat} (hr : r.toNat = 4 * i) (hi : i < t.n)
    (hlg : t.lg ≤ 56) :
    ((r + 4#64) &&& BitVec.ofNat 64 ((t.n - 1) * 4)).toNat = 4 * ((i + 1) % t.n) := by
  have hn : t.n = 2 ^ t.lg := rfl
  have hpow : 2 ^ t.lg ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hlg
  have hpos : 1 ≤ 2 ^ t.lg := Nat.one_le_two_pow
  rw [hn] at hi ⊢
  rw [BitVec.toNat_and, BitVec.toNat_add, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e1 : (4 * i + 4 % 2 ^ 64) % 2 ^ 64 = 4 * (i + 1) := by omega
  have e2 : (2 ^ t.lg - 1) * 4 % 2 ^ 64 = (2 ^ t.lg - 1) <<< 2 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [e1, e2, and_mask]
  have e3 : 4 * (i + 1) / 2 ^ 2 = i + 1 := by omega
  rw [e3, Nat.mul_comm]

/-- The word index of `8*r(%r15)`. -/
theorem idx8 {r : BitVec 64} {f : Nat} (hr : r.toNat = f) (hf : f < 2 ^ 32) : (r * 8#64).toNat / 8 = f := by
  rw [BitVec.toNat_mul, hr, BitVec.toNat_ofNat]
  omega

def hdrR (x y : BitVec 32) : BitVec 32 :=
  if BitVec.ult (x &&& 4294901760#32) (y &&& 4294901760#32) = true then y &&& 4294901760#32
    else x &&& 4294901760#32

def hdrC (x y : BitVec 32) : BitVec 32 :=
  let c := (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32) +
    4096#32
  if (61440#32).ult c = true then 61440#32 else c

/-- The range field mask `0xFFFF0000` (bits 16-31). -/
theorem and_M (z : Nat) : z &&& 4294901760 = 65536 * (z / 65536 % 65536) := by
  have h : (4294901760 : Nat) = (2 ^ 16 - 1) <<< 16 := by decide
  rw [h, and_mask]
  omega

/-- The height field mask `0xF000` (bits 12-15). -/
theorem and_H (z : Nat) : z &&& 61440 = 4096 * (z / 4096 % 16) := by
  have h : (61440 : Nat) = (2 ^ 4 - 1) <<< 12 := by decide
  rw [h, and_mask]
  omega

theorem hdrR_toNat (x y : BitVec 32) :
    (hdrR x y).toNat = 65536 * max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) := by
  have hM : (4294901760#32).toNat = 4294901760 := by decide
  have ex : (x &&& 4294901760#32).toNat = 65536 * (x.toNat / 65536 % 65536) := by
    rw [BitVec.toNat_and, hM, and_M]
  have ey : (y &&& 4294901760#32).toNat = 65536 * (y.toNat / 65536 % 65536) := by
    rw [BitVec.toNat_and, hM, and_M]
  unfold hdrR
  split
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, ex, ey] at h
    rw [ey, Nat.max_def]
    split <;> omega
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, ex, ey] at h
    rw [ex, Nat.max_def]
    split <;> omega

/-- The height class: a multiple of `0x1000` up to `0xF000`. -/
theorem hdrC_toNat (x y : BitVec 32) : ∃ k, k < 16 ∧ (hdrC x y).toNat = 4096 * k := by
  have hH : (61440#32).toNat = 61440 := by decide
  have h4 : (4096#32).toNat = 4096 := by decide
  have ex : (x &&& 61440#32).toNat = 4096 * (x.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have ey : (y &&& 61440#32).toNat = 4096 * (y.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have hp : x.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hq : y.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hm : ∃ j, j < 16 ∧
      (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32).toNat =
        4096 * j := by
    split
    · exact ⟨_, hq, ey⟩
    · exact ⟨_, hp, ex⟩
  obtain ⟨j, hj, ej⟩ := hm
  unfold hdrC
  dsimp only
  generalize (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32
    else x &&& 61440#32) = a at ej
  have ec : (a + 4096#32).toNat = 4096 * (j + 1) := by
    rw [BitVec.toNat_add, ej, h4]; omega
  split
  · exact ⟨15, by decide, by rw [hH]⟩
  · rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, hH, ec] at h
    exact ⟨j + 1, by omega, ec⟩

theorem fld1_iff (w : BitVec 64) (i : Nat) : (fld w i 1 = 1) = (w.toNat.testBit i = true) := by
  unfold fld
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.pow_one]

theorem bool_eq_of {b c : Bool} (h : (b = true) = (c = true)) : b = c := by
  cases b <;> cases c <;> simp_all

theorem ult_ofNat_iff {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 m).ult (BitVec.ofNat 64 n) = decide (m < n) := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt hn]

theorem ofNat_add_ofNat (m n : Nat) : BitVec.ofNat 64 m + BitVec.ofNat 64 n = BitVec.ofNat 64 (m + n) := by
  exact BitVec.ofNat_add_ofNat m n

end ConLecheX86.Prove.Store
