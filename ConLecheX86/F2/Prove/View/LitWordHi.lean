import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap

namespace ConLecheX86.F2.Prove.Env.LitRes
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env ConLecheX86.Prove.Env.LitRes

/-- The byte the code stores is below 8. -/
theorem litByte_lt (us : List (BitVec 32)) (hs : List (BitVec 32)) : litByte us hs < 8 := by
  unfold litByte
  have h1 : (natB us hs).toNat ≤ 1 := by cases natB us hs <;> simp
  have h2 : (strB us hs).toNat ≤ 1 := by cases strB us hs <;> simp
  have h3 : (byteB us hs).toNat ≤ 1 := by cases byteB us hs <;> simp
  omega

/-- **The low byte after the write IS the byte stored**: `env_lit_res`'s store is a `W8` store at offset 0, so
`fld_putW_in` reads it back. -/
theorem putW_litByte_hi (lr : BitVec 64) (us : List (BitVec 32)) (hs : List (BitVec 32)) :
    (putW lr 0 .W8 (BitVec.ofNat 8 (litByte us hs))).toNat % 2 ^ 8 = litByte us hs := by
  have e := fld_putW_in lr (o := 0) (w := .W8) (BitVec.ofNat 8 (litByte us hs)) (by decide)
    (l := 0) (k := 8) (by decide)
  unfold fld at e
  simp only [Nat.pow_zero, Nat.div_one, Nat.mul_zero, Nat.add_zero] at e
  rw [e, BitVec.toNat_ofNat, show Width.W8.bits = 8 from rfl]
  have := litByte_lt us hs
  omega

/-- **The high five bits of `S_LIT_RES` are zero after the call**: in the arm
that writes, the byte stored is `litByte < 8`; in the arm that does not, the word is the old one. -/
theorem litWord_hi (lr : BitVec 64) (us : List (BitVec 32)) (hs : List (BitVec 32)) (n : Nat)
    (h : lr.toNat % 2 ^ 8 < 8) : (litWord lr us hs n).toNat % 2 ^ 8 < 8 := by
  unfold litWord
  split
  · rw [putW_litByte_hi]; exact litByte_lt us hs
  · exact h

end ConLecheX86.F2.Prove.Env.LitRes
