import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.Moved.Code

namespace ConLecheX86.F2.Prove.F7.Moved

set_option maxRecDepth 100000 in
theorem moved_text : ConLecheX86.Text.Version30.fn.moved = walkCode ++ moveCode := by rfl

end ConLecheX86.F2.Prove.F7.Moved
