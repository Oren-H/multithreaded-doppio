module

public import Doppio.Headline.Statement
public import Doppio.Bytes.Binary.Data

/-!
# What the theorem about the checker's binary says, as one definition

DEFINITION ONLY. `Claim` is the whole statement: its assumption, the binary, the number that is the binary's SHA-256, and what
follows. `Doppio/Headline.lean` proves the same words written out, and `Doppio/Headline/AsClaim.lean` has `Claim` as its type.

This file imports the definitions that the statement is made of and the bytes of the binary, and nothing of the theorem's
proof. So a notation or an instance that the proof declares cannot change what the words below mean. Every name is written
in full, from the root (`_root_`), so that no longer name can take the place of one.
-/

@[expose] public section

namespace Doppio

/-- **The claim about the binary**: on a 64-bit Lean, the binary, which is the file with this SHA-256, answers 0 only for a
file that has a model and that con-leche's plain checking function accepts (`Soundness`). -/
def Claim.{w} : Prop :=
  _root_.System.Platform.numBits = 64 → _root_.Doppio.Soundness.{w} _root_.Doppio.binary 0xf877a403dd1bca48a53d27ff31451cce9faed04693d6d81751a3b515693e5dcc

end Doppio
