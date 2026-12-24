import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86Text.Version29

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.Lazy

set_option maxRecDepth 100000 in
/-- The blocks are the text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.lazy_delta := by rfl

end ConLecheX86.F2.Prove.F7.Lazy
