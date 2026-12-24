import ConLecheX86.F2.Prove.F11.Leaf.FamKeyCode2
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Leaf.FamKeyCode

open_if_ns ConLecheX86.Prove.F11.Leaf.FamKeyCode ConLecheX86.Prove.F11.Leaf ConLecheX86.Prove.F11 ConLecheX86.Prove

theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.ib_family_key_checks := by rfl

end ConLecheX86.F2.Prove.F11.Leaf.FamKeyCode
