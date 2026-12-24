import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.LeafGuardC

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf

set_option maxRecDepth 4096 in
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.leaf_guard := by rfl

end ConLecheX86.F2.Prove.F7.IotaB.Leaf
