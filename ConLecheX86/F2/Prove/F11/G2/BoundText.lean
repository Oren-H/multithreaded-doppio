import ConLecheX86.F2.Prove.F11.G2.Bound
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Bound

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

theorem code_eq_text : ConLecheX86.Prove.F11.G2.Bound.code = ConLecheX86.Text.F2.fn.ib_check_bound := by rfl

end ConLecheX86.F2.Prove.F11.G2.Bound
