import ConLecheX86.F2.Prove.Store.GenFixCode2
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Store.GenFix

/-- The text's `st_gen_fix.s` is `st_gen_fix`'s seven blocks above followed by `st_gen_fix0`'s. -/
theorem code_eq_text : code ++ ConLecheX86.F2.Prove.Store.GenFix0.code = ConLecheX86.Text.Version26.fn.st_gen_fix := by
  rfl

end ConLecheX86.F2.Prove.Store.GenFix
