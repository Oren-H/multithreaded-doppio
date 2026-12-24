import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.C3Closed
import ConLecheX86.F2.Compose.Supply.LvlSubstKSupply
import ConLecheX86.F2.Compose.Bridge.B11ChunkH2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.C3ClosedDis

theorem callees_holds : ConLecheX86.F2.Compose.Closed.C3Closed.Callees where
  lvlSubstC_dw_wTg := by
    intro _ _ hk hs hm hi i0
    exact ConLecheX86.F2.Compose.Supply.LvlSubstK.lvlSubstC_dw_wTg hk hs hm hi i0
  mkLListVC_of_native := by
    intro _ _ G _ h _ hs
    exact ConLecheX86.F2.Compose.Bridge.B11.mkLListVC_of_native G h hs

theorem part108Callees_closed : ConLecheX86.F2.Compose.Closed.PartC3.Callees :=
  ConLecheX86.F2.Compose.Closed.C3Closed.part108Callees callees_holds

end ConLecheX86.F2.Compose.Closed.C3ClosedDis
