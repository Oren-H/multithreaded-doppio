import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.Check.ClosedTail
import ConLecheX86Text.PinData_7dff9c53

open Kraken.X64

namespace ConLecheX86.F2.Compose

open ConLecheX86.Check ConLecheX86.Check.Closed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every label that the text names is defined, in it or in the tables' block. -/
theorem closed_uses :
    subB (keyed (Program.usedLabels (ConLecheX86.Text.Version29.code ++ (ConLecheX86.Text.Version29.rodataOwn ++ ConLecheX86.Text.Version29.rodataPad))))
      (keyed (Kraken.Program.labels (ConLecheX86.Text.Version29.code ++ (ConLecheX86.Text.Version29.rodataOwn ++ ConLecheX86.Text.Version29.rodataPad)) ++ ConLecheX86.Text.PinData_7dff9c53.labels.map Prod.fst)) = true := by
  decide +kernel

end ConLecheX86.F2.Compose
