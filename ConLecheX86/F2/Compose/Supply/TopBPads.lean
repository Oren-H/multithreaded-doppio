import ConLecheX86.F2.Compose.TopBA
import ConLecheX86.F2.Compose.Supply.HpadsClosed
import ConLecheX86.Hand.Own.Top

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.TopBPads

theorem twoStepF2_A_closed_own : ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  ConLecheX86.F2.Compose.TopB.twoStepF2_A (ConLecheX86.F2.Compose.Supply.HpadsClosed.hpads_closed _)

end ConLecheX86.F2.Compose.Supply.TopBPads
