import ConLecheX86.Check.FinalTwoStepOwn
import ConLecheX86.Check.TwoStepLemmas

namespace ConLecheX86.Check.Final

theorem version9_two_step_some : ConLecheX86.Check.Strong.TwoStepSomeVersion9 :=
  ConLecheX86.Check.Strong.twoStepSomeStatementOf_of_statement version9_two_step_own

end ConLecheX86.Check.Final
