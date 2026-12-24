import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCuts
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Walk (MemoOK)
open ConLecheX86.Prove.F1.Decl (DeclCells)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin

noncomputable section

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

set_option maxRecDepth 8192 in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.div_mod_pin := by rfl

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
