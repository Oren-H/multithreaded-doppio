import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_cons_recs_bare := by rfl

end ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
