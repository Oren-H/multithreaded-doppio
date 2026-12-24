import ConLecheX86.F2.Prove.F7.ByteLit.LitStored
import ConLecheX86.F2.Prove.F7.ByteLit.LitType
import ConLecheX86.F2.Prove.F7.ByteLit.LitProj.Core
import ConLecheX86.F2.Prove.F7.ByteLit.ByteData.Core
import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.Core
import ConLecheX86Text.Version29

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F7.ByteLit

/-- The four routines' blocks, in order, are the file's. -/
theorem byte_lit_text : LitC.Stored.code ++ (LitType.code ++ (LitProj.code ++ ByteData.code)) =
    ConLecheX86.Text.Version29.fn.byte_lit := by rfl

/-- Where the file is placed, each of the four routines is placed. -/
theorem byte_lit_placed [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.byte_lit k) :
    (∃ k, XInfixAt LitC.Stored.code k) ∧ (∃ k, XInfixAt LitType.code k) ∧ (∃ k, XInfixAt LitProj.code k) ∧
      ∃ k, XInfixAt ByteData.code k := by
  rw [← byte_lit_text] at hk
  have h1 := X86WP.infix_append_right hk
  have h2 := X86WP.infix_append_right h1
  exact ⟨⟨_, X86WP.infix_append_left hk⟩, ⟨_, X86WP.infix_append_left h1⟩, ⟨_, X86WP.infix_append_left h2⟩,
    ⟨_, X86WP.infix_append_right h2⟩⟩

/-- `reduce_byte`'s blocks are the file's. -/
theorem reduce_byte_text : ReduceByte.code = ConLecheX86.Text.Version29.fn.reduce_byte := by rfl

end ConLecheX86.F2.Prove.F7.ByteLit
