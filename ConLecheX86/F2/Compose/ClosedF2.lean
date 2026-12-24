import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.Check.ClosedTail
import ConLecheX86Text.PinData_7dff9c53
import ConLecheX86.F2.Compose.ClosedUses
import ConLecheX86.F2.Compose.ClosedNames
import ConLecheX86.F2.Compose.ClosedSize

open Kraken.X64

namespace ConLecheX86.F2.Compose

open ConLecheX86.Check ConLecheX86.Check.Closed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f2_closed : V2.ClosedText ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata := by
  show V2.ClosedText ConLecheX86.Text.Version29.code (ConLecheX86.Text.Version29.rodataOwn ++ (ConLecheX86.Text.Version29.rodataPad ++ ConLecheX86.Text.PinData_7dff9c53.body))
  refine closedText_of_tail ConLecheX86.Text.PinData_7dff9c53.closed ?_ ?_ ?_ ?_ ?_
  · exact closed_uses
  · exact closed_names
  · exact closed_ro
  · with_reducible exact closed_size
  delta ConLecheX86.Text.Version29.code
  try simp only [List.append_eq, formsNamedB_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

end ConLecheX86.F2.Compose
