module

public import ConLecheStatement.TwoCalls
public import ConLecheX86.Check.Pure

open Kraken.X64

/-!
# The two statements about a text's two calls: what an ACCEPT of `cl_fold` means

`Strong.TwoStepStatementWith Claim` (`ConLecheStatement.TwoCalls`) says how the two calls `cl_parse` and `cl_fold` run
and return. Here its parameter `Claim` gets its two values:

* `TwoStepSomeStatementOf`: an ACCEPT means that con-leche's plain checking function accepts the input of `cl_parse` at
  SOME prelude and SOME pin list (`PureAccepts`).
* `TwoStepStatementOf`: an ACCEPT means that con-leche's plain checking function accepts the input of `cl_parse` at
  con-leche's OWN built-in prelude and pin list (`PureAcceptsOwn`).

Any other answer claims nothing. The second statement implies the first.
-/

@[expose] public section

namespace ConLecheX86.Check.Strong

/-- **What an answer claims, some prelude and some pin list**: an ACCEPT, that con-leche's plain checking function
accepts the input at some prelude and some pin list; any other answer, nothing. -/
def ClaimSome (a : CallArgs) (c : BitVec 64) : Prop :=
  c = ACCEPT → PureAccepts a.b

/-- **What an answer claims, con-leche's own prelude and pin list**: an ACCEPT, that con-leche's plain checking
function accepts the input at con-leche's own prelude and pin list; any other answer, nothing. -/
def ClaimAcc (a : CallArgs) (c : BitVec 64) : Prop :=
  c = ACCEPT → PureAcceptsOwn a.b

/-- **The two-call statement of a text, some prelude and some pin list.** -/
def TwoStepSomeStatementOf (code ro : Program) : Prop :=
  TwoStepStatementWith ClaimSome code ro

/-- **The two-call statement of a text, con-leche's own prelude and pin list.** -/
def TwoStepStatementOf (code ro : Program) : Prop :=
  TwoStepStatementWith ClaimAcc code ro

end ConLecheX86.Check.Strong
