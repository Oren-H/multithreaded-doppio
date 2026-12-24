import ConLecheX86.Prove.F1.PsNatB1
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.PsNatB1

open ConLecheX86.Prove.F1
variable [XHost]

omit [XHost] in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.ps_nat := by rfl

end ConLecheX86.Prove.F1.PsNatB1
