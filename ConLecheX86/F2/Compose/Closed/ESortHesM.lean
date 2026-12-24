import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.B13
import ConLecheX86.F2.Compose.Closed.PartESort
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

open X86WP (XHost)
open Kraken.X64.Parser
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Closed.ESortHesM

theorem hes_nest_cycle_c3M {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ro]
    (M : LMap) (V : ConLecheX86.F2.Compose.Views)
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf")) :
    (ConLecheX86.F2.Prove.F11.ensureSortKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
      (Kraken.Labels.label! "ensure_sort") :=
  ConLecheX86.F2.Compose.Bridge.B13.ensureSortKC_of_ensureSortC (by decide : (16 : Nat) ≤ 1024)
    (ConLecheX86.F2.Compose.Closed.PartESort.ensure_sort_closed_c3 (ro := ro)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K
      ConLecheX86.Model.knotFuel hwh)

end ConLecheX86.F2.Compose.Closed.ESortHesM
