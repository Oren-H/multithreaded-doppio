import ConLecheX86.F2.Flush.Rehash.Code2
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Flush.Rehash

set_option maxRecDepth 20000 in
theorem code2_eq_text : code2 = ConLecheX86.Text.Version30.fn.cap_rehash := by rfl

end ConLecheX86.F2.Flush.Rehash
