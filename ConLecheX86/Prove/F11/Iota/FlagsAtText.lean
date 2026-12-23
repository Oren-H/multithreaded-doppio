import ConLecheX86.Prove.F11.Iota.FlagsAtCode
import ConLecheX86Text.IbFlags1
import AsmRead
import ConLecheX86Text.Checker2

open Kraken.X64

namespace ConLecheX86.Prove.F11.Iota.FlagsAt

set_option maxRecDepth 1000000 in
theorem code_eq_text : code = ConLecheX86.Text.IbFlags1.fn.ib_flags_at := by rfl

set_option maxRecDepth 1000000 in
theorem checker2_eq_text :
    ConLecheX86.Text.Checker2.fn.ib_flags_at = ConLecheX86.Text.IbFlags1.fn.ib_flags_at := by rfl

end ConLecheX86.Prove.F11.Iota.FlagsAt
