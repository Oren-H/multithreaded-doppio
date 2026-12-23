-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Some lemmas follow Batteries (https://github.com/leanprover-community/batteries, commit b4b25a3).
import ConLecheX86.Prove.Pins.ReadSpec
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.Store.AccGrow

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins.Idname

/-! ## Characters of ASCII bytes -/

/-! ## `String.splitOn` at one character -/

section Split
open String

/-- The UTF-8 byte length of a list of characters (Batteries' `String.utf8Len`). -/
def utf8Len : List Char → Nat
  | []    => 0
  | c::cs => utf8Len cs + c.utf8Size

@[simp] theorem utf8Len_nil : utf8Len [] = 0 := rfl
@[simp] theorem utf8Len_cons (c cs) : utf8Len (c :: cs) = utf8Len cs + c.utf8Size := rfl
@[simp] theorem utf8Len_append (cs₁ cs₂) : utf8Len (cs₁ ++ cs₂) = utf8Len cs₁ + utf8Len cs₂ := by
  induction cs₁ <;> simp [*, Nat.add_right_comm]

end Split

/-! ## The components -/

/-! ## The whole store after a T_GEN maker -/

end ConLecheX86.Prove.Pins.Idname
