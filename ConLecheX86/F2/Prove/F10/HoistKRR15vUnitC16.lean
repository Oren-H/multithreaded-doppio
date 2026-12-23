import ConLecheX86.F2.Prove.F10.HoistKRR15vAC16
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.HoistC16

/-- The low half of `u64At us j` is unit `j`. -/
theorem x15v_u64_loK (us : List (BitVec 32)) (j : Nat) : (u64At us j).extractLsb' 0 32 = us.getD j 0#32 := by
  unfold u64At; exact BitVec.extractLsb'_append_eq_right

/-- The high half of `u64At us j` is unit `j + 1`. -/
theorem x15v_u64_hiK (us : List (BitVec 32)) (j : Nat) :
    (u64At us j).extractLsb' 32 32 = us.getD (j + 1) 0#32 := by
  unfold u64At; exact BitVec.extractLsb'_append_eq_left

/-- The low half of `pack x y` (`x` modulo `2 ^ 32`). -/
theorem x15v_pack_loK (x y : Nat) : (pack x y).extractLsb' 0 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  rw [pack, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  omega

/-- The high half of `pack x y` (`x < 2 ^ 32`). -/
theorem x15v_pack_hiK {x y : Nat} (hx : x < 2 ^ 32) : (pack x y).extractLsb' 32 32 = BitVec.ofNat 32 y := by
  apply BitVec.eq_of_toNat_eq
  rw [pack, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

/-- The low unit of a field `u64At us j = pack a b` is `a` (as 32 bits). -/
theorem x15v_uloK {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) :
    us.getD j 0#32 = BitVec.ofNat 32 a := by
  rw [← x15v_u64_loK, h, x15v_pack_loK]

/-- The high unit of a field `u64At us j = pack a b` is `b` (as 32 bits; `a < 2 ^ 32`). -/
theorem x15v_uhiK {us : List (BitVec 32)} {j a b : Nat} (ha : a < 2 ^ 32) (h : u64At us j = pack a b) :
    us.getD (j + 1) 0#32 = BitVec.ofNat 32 b := by
  rw [← x15v_u64_hiK, h, x15v_pack_hiK ha]

/-- `movl` of a unit holding a value below `2 ^ 32`: the register holds the value. -/
theorem x15v_zextK {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A unit's value as the 32-bit value a store writes back (`movl %eax, -4(%r13)` after `movl c(%r15,%rdx,4)`):
the unit itself, with its value. -/
theorem x15v_st32_unitK {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 n)) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The tag byte of a unit, read by `movzbl (%r15,%rdx,4)` and compared (`cmpl $c, %eax`): the unit modulo 256. -/
theorem x15v_tagUK (wd : BitVec 32) (c : Nat) (hc : c < 256)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 wd) = BitVec.ofNat 32 c) : wd.toNat % 256 = c := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  omega

set_option hygiene false in
macro "x15v_killUK" : tactic => `(tactic| first
  | (xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm))
  | (exfalso; have h' : im.vs.getD (BitVec.toNat (s.regs.rax.toBitVec * 8#64) / 8) 0#64 >>> 32 = s.regs.r9.toBitVec := by assumption
     rw [hA8, hr9] at h'; exact hSne h')
  | (exfalso; have h' : (im.vs.getD (BitVec.toNat (s.regs.rax.toBitVec * 8#64) / 8) 0#64 >>> 32 == s.regs.r9.toBitVec) = false := by assumption
     rw [hA8, hr9, hSeq] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 5#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL5 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 5#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 4#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL4 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 4#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 6#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL6 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 6#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 7#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL7 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 7#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 8#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL8 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 8#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 11#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL11 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 11#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 2#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL2 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 2#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done))

end ConLecheX86.F2.Prove.F10.HoistC16
