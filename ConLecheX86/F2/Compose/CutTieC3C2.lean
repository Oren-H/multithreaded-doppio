import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.CutTieC3C2
open_if_ns ConLecheX86.Compose

set_option maxRecDepth 1000000 in
theorem abs_range_c3c2 : ConLecheX86.Text.Version26.fn.abs_range = ConLecheX86.Text.Version26.fn.abs_range := rfl

end ConLecheX86.F2.Compose.CutTieC3C2
