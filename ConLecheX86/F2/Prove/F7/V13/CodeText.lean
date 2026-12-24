import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.V13.Code

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7.V13

set_option maxRecDepth 100000 in
theorem defeq_text : ConLecheX86.Text.Version37.fn.defeq = Defeq.code ++ DefeqE.code ++ DefeqBody.code ++ DefeqLazy.code ++
    CtorTarget.code ++ CtorAgainst.code ++ CtorTargetFv.code := by rfl
set_option maxRecDepth 100000 in
theorem two_types_text : ConLecheX86.Text.Version37.fn.defeq_two_types = TwoTypes.code := by rfl
set_option maxRecDepth 100000 in
theorem quick_defeq_text : ConLecheX86.Text.Version37.fn.quick_defeq = QuickDefeq.code ++ QuickDefeqNe.code := by rfl

end ConLecheX86.F2.Prove.F7.V13
