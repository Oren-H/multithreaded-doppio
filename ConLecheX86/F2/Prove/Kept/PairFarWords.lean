import ConLecheX86.F2.Prove.Kept.PairFarC
import ConLecheX86.F2.Prove.Kept.KrFarX

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Kept.Keep ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Store (HC HCK foldW)

namespace ConLecheX86.F2.Prove.Kept.PairFar

open ConLecheX86.F2.Prove.Kept.PairHome

/-! ## The words -/

theorem mask16 (m v : Nat) : v &&& (2 ^ m - 1) * 16 = v / 16 % 2 ^ m * 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases h : 4 ≤ i
  · rw [show i - 4 + 4 = i by omega]; simp [h, Bool.and_comm]
  · simp [h]

/-- The mask of the area. -/
theorem area_word (x : BitVec 64) : (x &&& 268435440#64).toNat = 16 * (x.toNat / 16 % 2 ^ 24) := by
  rw [BitVec.toNat_and, show (268435440#64).toNat = (2 ^ 24 - 1) * 16 from rfl, mask16, Nat.mul_comm]

/-- The mask that cuts to a place. -/
theorem cut_word (x : BitVec 64) : (x &&& 18446744073709551600#64).toNat = 16 * (x.toNat / 16) := by
  have := x.isLt
  rw [BitVec.toNat_and, show (18446744073709551600#64).toNat = (2 ^ 60 - 1) * 16 from rfl, mask16, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

/-- **The first place**: `leaq (%rax,%r11,4)`, `shlq $2`, the mask. -/
theorem near_word {a b tag : Nat} {x : BitVec 64} (hx : x.toNat = (a + 4 * b) * 4) : (x &&& 268435440#64).toNat = 16 * near 24 ((a, b), tag) := by
  rw [area_word, hx]
  unfold near
  rw [show (a + 4 * b) * 4 / 16 = (a + 4 * b) / 4 by omega]

/-- **A further home**: the fold times `HC`, `shrq $36`, `andq $-16`. -/
theorem hash_word {k : Key} {i : Nat} {w : BitVec 64} (hw : w = HC * foldW (BitVec.ofNat 64 i) (keyW k.1.1 k.1.2)) :
    (w >>> 36 &&& 18446744073709551600#64).toNat = 16 * hash 24 k i := by
  rw [cut_word, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, hw, show (2 : Nat) ^ 36 * 16 = 2 ^ (64 - 24) from by decide]
  unfold PairHome.hash
  exact rfl

/-- **One place on**, round the area. -/
theorem next_word {x : BitVec 64} {p : Nat} (hx : x.toNat = 16 * p) (hp : p < 2 ^ 24) : (x + 16#64 &&& 268435440#64).toNat = 16 * ((p + 1) % 2 ^ 24) := by
  rw [area_word, BitVec.toNat_add, hx, BitVec.toNat_ofNat, show (16 * p + 16 % 2 ^ 64) % 2 ^ 64 / 16 = p + 1 by omega]

/-- The two nodes and four times the second, by places of 16 bytes. -/
theorem first_word {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ((BitVec.setWidth 64 (BitVec.setWidth 32 (keyW a b)) + keyW a b >>> 32 * 4#64) <<< 2).toNat = (a + 4 * b) * 4 := by
  have hk : (keyW a b).toNat = a + 2 ^ 32 * b := by unfold keyW; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hk, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  omega

/-- What the text multiplies. -/
theorem fold_word (w r : BitVec 64) (i : Nat) (hr : r = BitVec.ofNat 64 i) :
    ((w + r) * 18446744072069020081#64 ^^^ ((w + r) * 18446744072069020081#64) >>> 32) * 11400714819323198485#64 = HC * foldW (BitVec.ofNat 64 i) w := by
  have hc : (18446744072069020081#64 : BitVec 64) = HCK := by decide
  have hc2 : (11400714819323198485#64 : BitVec 64) = HC := by decide
  rw [hc, hc2, BitVec.mul_comm, hr, BitVec.add_comm w]
  unfold foldW
  exact rfl

/-! ## What stands at a place -/

section
variable {h : HImg} {k : Key} {d : Nat} {r : BitVec 64}

theorem load_key (hr : r.toNat = 16 * way hLg k d) : h.ws.getD (r.toNat / 8) 0#64 = h.word0 k d := by
  rw [hr, show 16 * way hLg k d / 8 = 2 * way hLg k d by omega]; rfl

theorem load_num (hr : r.toNat = 16 * way hLg k d) : (BitVec.setWidth 32 (h.ws.getD ((r.toNat + 12) / 8) 0#64 >>> (8 * ((r.toNat + 12) % 8)))).toNat = stamp (h.word1 k d) := by
  rw [hr, show (16 * way hLg k d + 12) / 8 = 2 * way hLg k d + 1 by omega, show 8 * ((16 * way hLg k d + 12) % 8) = 32 by omega]
  show (BitVec.setWidth 32 (h.word1 k d >>> 32)).toNat = stamp (h.word1 k d)
  have := (h.word1 k d).isLt
  unfold stamp
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem load_tag (hr : r.toNat = 16 * way hLg k d) :
    (BitVec.setWidth 8 (h.ws.getD ((r.toNat + 9) / 8) 0#64 >>> (8 * ((r.toNat + 9) % 8)))).toNat = (h.word1 k d).toNat / 2 ^ 8 % 2 ^ 8 := by
  rw [hr, show (16 * way hLg k d + 9) / 8 = 2 * way hLg k d + 1 by omega, show 8 * ((16 * way hLg k d + 9) % 8) = 8 by omega]
  show (BitVec.setWidth 8 (h.word1 k d >>> 8)).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem ne_of_beq {n : Nat} {a b : BitVec n} (h : (a == b) = false) : a.toNat ≠ b.toNat := fun e => by
  rw [BitVec.eq_of_toNat_eq e, beq_self_eq_true] at h; exact nomatch h

theorem num32 {g : Nat} (hg : g < 2 ^ 32) : (BitVec.setWidth 32 (BitVec.ofNat 64 g)).toNat = g := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
end

/-! ## The counts -/

/-- `edi` at the place `d`. -/
def homeNo (d : Nat) : Nat := if d < 528 then d / 8 else 66

/-- `r11d` at the place `d`. -/
def leftNo (d : Nat) : Nat := if d < 528 then 8 - d % 8 else 2 ^ 32 - 1 - (d - 528)

/-- The steps of a walk, at most: each place counts eight. -/
def wLen : Nat := 520 + 2 ^ 24

theorem leftNo_pos {d : Nat} (hd : d < wLen) : 0 < leftNo d := by unfold leftNo wLen at *; split <;> omega

/-- Inside a home, and behind the last one: one less, the same home. -/
theorem step_on {d : Nat} (hd : d + 1 < wLen) (h1 : leftNo d ≠ 1) : leftNo (d + 1) = leftNo d - 1 ∧ homeNo (d + 1) = homeNo d ∧ ((d + 1) % 8 ≠ 0 ∨ 528 ≤ d + 1) := by
  unfold leftNo homeNo wLen at *
  split at h1 <;> rename_i hc
  · rw [ite_eq_left (by omega : d + 1 < 528), ite_eq_left hc, ite_eq_left (by omega : d + 1 < 528), ite_eq_left hc]
    omega
  · rw [ite_eq_right (by omega : ¬ d + 1 < 528), ite_eq_right hc, ite_eq_right (by omega : ¬ d + 1 < 528), ite_eq_right hc]
    omega

/-- The end of a home. -/
theorem step_home {d : Nat} (hd : d + 1 < wLen) (h1 : leftNo d = 1) : (d + 1) % 8 = 0 ∧ d < 528 ∧ homeNo d + 1 = (d + 1) / 8 := by
  unfold leftNo homeNo wLen at *
  split at h1 <;> rename_i hc
  · rw [ite_eq_left hc]; omega
  · omega

end ConLecheX86.F2.Prove.Kept.PairFar
