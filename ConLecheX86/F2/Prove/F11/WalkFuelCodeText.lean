import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.WalkFuelCode
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.WalkFuelCode

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

theorem code_eq_text : codeAll = ConLecheX86.Text.Version37.fn.ib_walk_fuel := by rfl

end ConLecheX86.F2.Prove.F11.WalkFuelCode
