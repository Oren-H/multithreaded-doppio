import ConLecheX86.Prove.F7.ReduceNatSucc

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open Kraken.X64.Parser

namespace ConLecheX86.Prove.F7.ReduceNat

open ConLecheX86.Prove.F7.RecEtaTele (to_any to_any2 any_drop ld_lo ld_hi tag_byte_eq zext32)

variable (V : KView) [XHost] (K : EnvV -> Nat -> Bool -> KnotH)

/-- `movq %rbx, %rsi; shrq $32, %rsi`: the first literal's handle, from the packed word. -/
theorem shr32_hi {r : BitVec 64} {j h1 : Nat} (hr : r.toNat = j + h1 * 2 ^ 32) (hj : j < 2 ^ 32) :
    (r >>> 32).toNat = h1 := by
  rw [BitVec.toNat_ushiftRight, hr, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt hj, Nat.zero_add]

/-- `movl %ebx, %edi`: the operation's code, from the packed word. -/
theorem lo32 {r : BitVec 64} {j h1 : Nat} (hr : r.toNat = j + h1 * 2 ^ 32) (hj : j < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = j := by
  simp only [BitVec.toNat_setWidth, hr]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega)]

end ConLecheX86.Prove.F7.ReduceNat
