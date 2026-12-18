module

public import Leap.Statement.Strong
public import Leap.Asm

/-!
# The strong statements at the text of version 5

`Strong.TwoStepVersion5` and `Strong.AcceptVersion5` are `ConLecheX86.Check.Strong.TwoStepStatementOf` and `ConLecheX86.Check.Strong.AcceptStatementOf` at the text `ConLecheX86.Text.Version5`: its
`.text` `code` and its `.rodata` `rodata`. They add nothing to the forms; the two theorems below say so.
-/

@[expose] public section

namespace ConLecheX86.Check.Strong

/-- **The strong two-step statement at the text of version 5.** -/
def TwoStepVersion5 : Prop :=
  ConLecheX86.Check.Strong.TwoStepStatementOf ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata

/-- **The strong one-call statement at the text of version 5.** -/
def AcceptVersion5 : Prop :=
  ConLecheX86.Check.Strong.AcceptStatementOf ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata

theorem twoStepVersion5_eq :
    TwoStepVersion5 = ConLecheX86.Check.Strong.TwoStepStatementOf ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata :=
  rfl

theorem acceptVersion5_eq :
    AcceptVersion5 = ConLecheX86.Check.Strong.AcceptStatementOf ConLecheX86.Text.Version5.code ConLecheX86.Text.Version5.rodata :=
  rfl

end ConLecheX86.Check.Strong
