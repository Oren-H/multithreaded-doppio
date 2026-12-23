import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Check.ClosedTail
import ConLecheX86Text.PinData_7dff9c53

open Kraken.X64

namespace ConLecheX86.F2.Compose

open ConLecheX86.Check ConLecheX86.Check.Closed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f2_closed : V2.ClosedText ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata := by
  closed_text_with ConLecheX86.Text.Version14.code ConLecheX86.Text.PinData_7dff9c53

end ConLecheX86.F2.Compose
