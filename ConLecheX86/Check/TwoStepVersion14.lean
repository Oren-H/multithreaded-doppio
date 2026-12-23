module

public import ConLecheX86.Check.TwoStepStatement
public import ConLecheX86Text.Version14

open Kraken.X64

/-!
# The two statements at the text of version 14

`Strong.TwoStepSomeVersion14` and `Strong.TwoStepOwnVersion14` are the forms `Strong.TwoStepSomeStatementOf` and
`Strong.TwoStepStatementOf` at the text `ConLecheX86.Text.Version14`: its `.text` `code` and its `.rodata` `rodata`.
They add nothing to the forms.

This module states them and proves neither.
-/

@[expose] public section

namespace ConLecheX86.Check.Strong

/-- **The two calls of version 14, some prelude and some pin list**: an ACCEPT of `cl_fold` means that con-leche's
plain checking function accepts the input of `cl_parse` at some prelude and some pin list. -/
def TwoStepSomeVersion14 : Prop :=
  TwoStepSomeStatementOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata

/-- **The two calls of version 14, con-leche's own prelude and pin list**: an ACCEPT of `cl_fold` means that
con-leche's plain checking function accepts the input of `cl_parse` at con-leche's own prelude and pin list. -/
def TwoStepOwnVersion14 : Prop :=
  TwoStepStatementOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata

end ConLecheX86.Check.Strong
