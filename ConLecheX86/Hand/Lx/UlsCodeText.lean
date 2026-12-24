import ConLecheX86.Hand.Lx.UlsCode
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7

theorem UnitLikeLoop.codeX_eq_text :
    UnitLikeLoop.code ++ UnitLikeStruct.codeX = ConLecheX86.Text.Version37.fn.unit_like_loop := by rfl

end ConLecheX86.F2.Prove.F7
