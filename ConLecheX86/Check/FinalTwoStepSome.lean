import ConLecheX86.Check.FinalTwoStepOwn
import ConLecheX86.Check.TwoStepLemmas

open Kraken.X64

namespace ConLecheX86.Check.Final

theorem version29_two_step_some : ConLecheX86.Check.Strong.TwoStepSomeVersion29 :=
  ConLecheX86.Check.Strong.twoStepSomeStatementOf_of_statement version29_two_step_own

end ConLecheX86.Check.Final
