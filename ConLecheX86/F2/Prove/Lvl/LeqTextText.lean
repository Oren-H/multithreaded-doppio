import ConLecheX86.F2.Prove.Lvl.LeqText
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.F2.Prove.Lvl.Leq

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.lvl_leq := by rfl

end ConLecheX86.F2.Prove.Lvl.Leq
