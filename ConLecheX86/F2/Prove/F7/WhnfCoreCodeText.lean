import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open_if_ns ConLecheX86.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

set_option maxRecDepth 20000 in
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.whnf_core := by rfl

end ConLecheX86.F2.Prove.F7.WhnfCore
