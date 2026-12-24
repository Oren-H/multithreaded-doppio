import ConLecheX86.Prove.Nat.DivmodCuts
import ConLecheX86.Prove.Nat.Cells

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Divmod

open ConLecheX86.Prove.Nat

variable [XHost]

omit [XHost] in
theorem strip_getD_append (P S : List (BitVec 64)) {i : Nat} (h : i < P.length) :
    (P ++ S).getD i 0#64 = P.getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [XHost] in
theorem strip_dec (j : BitVec 64) (hj : 1 ≤ j.toNat) : (j - 1#64).toNat = j.toNat - 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem strip_pos {j : BitVec 64} (h : j ≠ 0#64) : 1 ≤ j.toNat := by
  have h0 : j.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  omega

/-! ## The arithmetic of the two exits -/

omit [XHost] in
theorem strip_B_pos (x : DivArgs) (hb1 : 1 ≤ x.b.length) (hcb : Canonical x.b) : 0 < x.B := by
  have h1 := natOfWords_ge_of_canonical x.b hcb (by intro h; rw [h] at hb1; simp at hb1)
  have h2 : 0 < 2 ^ (64 * (x.b.length - 1)) := Nat.two_pow_pos _
  show 0 < natOfWords x.b
  omega

/-! ## The regions -/

end ConLecheX86.Prove.Nat.Divmod
