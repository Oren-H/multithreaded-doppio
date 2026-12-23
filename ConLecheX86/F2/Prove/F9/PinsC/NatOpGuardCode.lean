import ConLecheX86Text.F2
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.NatOpGuardCode

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.NatOpGuard

theorem code_eq_text : ConLecheX86.Prove.F9.PinsC.NatOpGuard.code = ConLecheX86.Text.F2.fn.nat_op_guard := by rfl

end ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard
