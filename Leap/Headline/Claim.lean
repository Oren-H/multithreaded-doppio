module

public import Leap.Headline.Statement
public import Leap.Bytes.Binary.Data

/-!
# What the theorem about the checker's binary says, as one definition

DEFINITION ONLY. `Claim` is the whole statement: its assumption, the binary, the number that is the binary's SHA-256, and what
follows. `Leap/Headline.lean` proves the same words written out, and `Leap/Headline/AsClaim.lean` has `Claim` as its type.

This file imports the definitions that the statement is made of and the bytes of the binary, and nothing of the theorem's
proof. So a notation or an instance that the proof declares cannot change what the words below mean. Every name is written
in full, from the root (`_root_`), so that no longer name can take the place of one.
-/

@[expose] public section

namespace Leap

/-- **The claim about the binary**: on a 64-bit Lean, the binary, which is the file with this SHA-256, answers 0 only for a
file that has a model and that con-leche's plain checking function accepts (`Soundness`). -/
def Claim.{w} : Prop :=
  _root_.System.Platform.numBits = 64 → _root_.Leap.Soundness.{w} _root_.Leap.binary 0x18f8a0cae7351e74e5b6744ef0838cc3a66738dc7f16bde618618b8f7e639059

end Leap
