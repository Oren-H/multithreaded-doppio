import ConLecheX86.Prove.F7.ReduceNatBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open Kraken.X64.Parser

namespace ConLecheX86.Prove.F7.ReduceNat

open ConLecheX86.Prove.F7.RecEtaTele (to_any to_any2 any_drop ld_lo ld_hi tag_byte_eq zext32)

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- `jbe` not taken: the flag is at least 9. -/
theorem fl_ge9 {F : Nat} (hF : F < 32) (h : (8#32).ult (BitVec.ofNat 32 F) = true) : 9 ≤ F := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
  omega

/-- `jbe` taken: the flag is at most 8, so the name is no operation. -/
theorem fl_le8 {F : Nat} (hF : F < 32) (h : (8#32).ult (BitVec.ofNat 32 F) = false) : F ≤ 8 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h
  omega

/-- `ja` not taken: the flag is at most 22. -/
theorem fl_le22 {F : Nat} (hF : F < 32) (h9 : 9 ≤ F)
    (h : (14#32).ult (BitVec.ofNat 32 F - 8#32) = false) : F ≤ 22 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub,
    BitVec.toNat_ofNat] at h
  omega

/-- `ja` taken: the flag is over 22, so the name is no operation. -/
theorem fl_gt22 {F : Nat} (hF : F < 32) (h9 : 9 ≤ F)
    (h : (14#32).ult (BitVec.ofNat 32 F - 8#32) = true) : 22 < F := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  omega

/-- The same code after the two subtractions were folded into one and the word was widened:
`movl %eax, %ebx` keeps it in the low half. -/
theorem flag_code9 {F : Nat} (hF : F < 32) (h9 : 9 ≤ F) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 F - 9#32)).toNat = F - 9 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end ConLecheX86.Prove.F7.ReduceNat
