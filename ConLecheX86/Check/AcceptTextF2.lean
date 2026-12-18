module

public import ConLecheX86.Check.Statement2
public import ConLecheX86Text.F2

/-!
# The statement at the checker's text

`ConLecheX86.Check.V2.AcceptStatementOf code ro` (`Statement2.lean`) is a proposition about any text `code ro`.
The theorem `ConLecheX86.Check.Final.f2_accept` is about ONE text (the reader's `ConLecheX86.Text.F2`,
the 380 files of `text/e358ed43/`; its MANIFEST sha256 is `ConLecheX86.Text.F2.manifestSha`). `AcceptF2` is that
proposition, as one definition of type `Prop`: the theorem's type is exactly this constant. It adds nothing to the
statement: its value is `AcceptStatementOf` at the two lists of the text.

-/

@[expose] public section

namespace ConLecheX86.Check.V2

/-- **The statement at the checker's text**: `AcceptStatementOf` of the text `ConLecheX86.Text.F2`,
its `.text` `code` and its `.rodata` `rodata`. -/
def AcceptF2 : Prop :=
  AcceptStatementOf ConLecheX86.Text.F2.code ConLecheX86.Text.F2.rodata

end ConLecheX86.Check.V2
