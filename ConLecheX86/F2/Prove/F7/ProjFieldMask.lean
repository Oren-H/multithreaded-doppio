import ConLecheX86.F2.Prove.F7.ProjFieldRun

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.Mask (maskC MaskMeets YBelow)

theorem count_bits {r : BitVec 64} {y : Nat} (h : r.toNat = y) (hy : y < 2 ^ 32) :
    ((BitVec.setWidth 32 r) >>> 24 &&& 7#32).toNat = y / 2 ^ 24 % 8 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt hy, Nat.shiftRight_eq_div_pow, show (7#32 : BitVec 32).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The first number of a row, as the text cuts it out. -/
theorem first_bits {r : BitVec 64} {y : Nat} (h : r.toNat = y) (hy : y < 2 ^ 32) : ((BitVec.setWidth 32 r) &&& 15#32).toNat = y % 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt hy, show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)
variable {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (KView.withEnv W) PA) (ha hb : Nat) (as bs : List Handle) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

end Regions

end ConLecheX86.F2.Prove.F7.ProjField
