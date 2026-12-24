import ConLecheX86.F2.Prove.PinsC16.Entry.Base
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Entry

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding DeclLive EntArgs Env EnvCells StoreEnvOK TabDec
open_if_ns ConLecheX86.F2.Prove.Pins
open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16
variable [XHost]

omit [XHost] in
set_option maxRecDepth 100000 in
set_option maxRecDepth 8192 in
theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.pn_entry := by rfl

end ConLecheX86.F2.Prove.PinsC16.Entry
