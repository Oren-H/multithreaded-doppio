import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64
set_option autoImplicit false
open X86WP (XHost)

namespace ConLecheX86.F2.Compose.Values.DefeqTierM

/-- **`defeq` at the map's tier, at every rank**: `KnotM.defeqMeetsM` at `L := V.WL`, read at
`(TierM.tierOfM M V).V` and `(TierM.tierOfM M V).K`. -/
theorem defeq_tierM [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) (n : Nat) :
    (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K n).Meets 0 (Kraken.Labels.label! "defeq") :=
  ConLecheX86.F2.Compose.KnotM.defeqMeetsM M V.WL F n

end ConLecheX86.F2.Compose.Values.DefeqTierM
