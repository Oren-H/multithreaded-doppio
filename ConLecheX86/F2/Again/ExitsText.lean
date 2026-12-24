import ConLecheX86Text.Version26
import ConLecheX86.F2.Again.Exits
import ConLecheX86.F2.Compose.SketchB2Text

open Kraken.X64

namespace ConLecheX86.F2.Again

theorem exhausted_file : ConLecheX86.Text.Version26.fn.cl_exhausted = exhaustedCode ++ ConLecheX86.Text.Version26.fn.cl_exhausted.drop exhaustedCode.length := by rfl

theorem leave_file : ConLecheX86.Text.Version26.fn.cap_again = leaveCode ++ ConLecheX86.Text.Version26.fn.cap_again.drop leaveCode.length := by rfl

theorem exhausted_infix : exhaustedCode <:+: ConLecheX86.Text.Version26.code :=
  List.IsInfix.trans ⟨[], _, exhausted_file.symm⟩ ConLecheX86.F2.Compose.B.f2_cl_exhausted_infix

set_option maxRecDepth 100000 in
theorem again_infix : ConLecheX86.Text.Version26.fn.cap_again <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  infix_tree

theorem leave_infix : leaveCode <:+: ConLecheX86.Text.Version26.code := List.IsInfix.trans ⟨[], _, leave_file.symm⟩ again_infix

end ConLecheX86.F2.Again
