import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.ReduceProj

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.ReduceProj

set_option maxRecDepth 20000 in
/-- The blocks of the file's two functions, `reduce_proj`'s then `proj_lazy`'s, are the reader's reading of the
file. -/
theorem code_eq_text : code ++ ConLecheX86.Hand.Prove.F7.ProjLazy.codePL = ConLecheX86.Text.Version30.fn.reduce_proj :=
    by rfl

end ConLecheX86.F2.Prove.F7.ReduceProj
