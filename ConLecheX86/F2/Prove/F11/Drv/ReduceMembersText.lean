import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version9.fn.ib_reduce_members := by rfl

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
