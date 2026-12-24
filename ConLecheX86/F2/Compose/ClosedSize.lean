import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Check.ClosedTail
import ConLecheX86Text.PinData_7dff9c53

open Kraken.X64

namespace ConLecheX86.F2.Compose

open ConLecheX86.Check ConLecheX86.Check.Closed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The text's own tables hold no instruction. -/
theorem closed_ro : ∀ d ∈ ConLecheX86.Text.Version37.rodataOwn ++ ConLecheX86.Text.Version37.rodataPad, isInstrDir d = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The least size of the text with its tables. -/
theorem closed_size : (((ConLecheX86.Text.Version37.code ++ (ConLecheX86.Text.Version37.rodataOwn ++ ConLecheX86.Text.Version37.rodataPad))).map minSize).sum + ConLecheX86.Text.PinData_7dff9c53.bytes ≤ 2 ^ 40 := by
  decide +kernel

end ConLecheX86.F2.Compose
