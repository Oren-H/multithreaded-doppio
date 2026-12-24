import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmTpCheck
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of frame32 wpS_open1)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DmTpCheck

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16
open_if_ns ConLecheX86.F2.Prove.F9.PinsC

set_option maxRecDepth 8192 in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.dm_tp_check := by rfl

end ConLecheX86.F2.Prove.F9.PinsC.C16.DmTpCheck
