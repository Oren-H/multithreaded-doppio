module

public import Leap.Statement.OneCall
public import Leap.Asm

/-!
# The statement at the checker's assembly

`ConLecheX86.Check.V2.AcceptStatementOf code ro` (`OneCall.lean`) is a proposition about any assembly program `code ro`.
The theorem `ConLecheX86.Check.Final.f2_accept` is about ONE program (the reader's `ConLecheX86.Text.F2`,
the 380 files of `checker/asm/`; its MANIFEST sha256 is `ConLecheX86.Text.F2.manifestSha`). `AcceptF2` is that
proposition, as one definition of type `Prop`: the theorem's type is exactly this constant. It adds nothing to the
statement: its value is `AcceptStatementOf` at the two lists of that program.

-/

@[expose] public section

namespace ConLecheX86.Check.V2

/-- **The statement at the checker's assembly**: `AcceptStatementOf` of `ConLecheX86.Text.F2`,
its `.text` `code` and its `.rodata` `rodata`. -/
def AcceptF2 : Prop :=
  AcceptStatementOf ConLecheX86.Text.F2.code ConLecheX86.Text.F2.rodata

end ConLecheX86.Check.V2
