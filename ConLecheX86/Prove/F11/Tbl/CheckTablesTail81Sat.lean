import ConLecheX86.Prove.F11.Tbl.CheckTablesTail81Bound

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2

namespace ConLecheX86.Prove.F11.Tbl.CheckTablesTail81

open ConLecheX86.Prove.F11.Tbl
open ConLecheX86.Prove.F11.Tbl.CheckTablesCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr
open ConLecheX86.Prove.F11.Tbl.CheckTables151

/-- `addq $1` on a zero-extended 32-bit value. -/
theorem sat81w_inc (v : BitVec 32) : (BitVec.setWidth 64 v + 1#64).toNat = v.toNat + 1 := by
  have := v.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `shrq $32` nonzero: the value is at least `2^32`. -/
theorem sat81w_ge {r : BitVec 64} (h : (r >>> 32 == 0#64) = false) : 2 ^ 32 ≤ r.toNat := by
  rw [beq_eq_false_iff_ne] at h
  refine Nat.le_of_not_lt fun hc => h ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hc]
  rfl

/-- `shrq $32` zero: the value is below `2^32`. -/
theorem sat81w_lt {r : BitVec 64} (h : r >>> 32 = 0#64) : r.toNat < 2 ^ 32 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
  have h0 : (0#64).toNat = 0 := rfl
  rw [h0] at h1
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 32)).mp h1

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Tbl.CheckTablesTail81
