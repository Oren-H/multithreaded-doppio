import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.NestShareM
import ConLecheX86.F2.Compose.Closed.Part261
import ConLecheX86.F2.Compose.Closed.Dis
import ConLecheX86.F2.Compose.Closed.NckC3M
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.NckC3MPaid

theorem nestContainerC_tierOfM : ∀ (M : LMap) {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (V : Views)
      (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V),
      (ConLecheX86.F2.Prove.F11.Nest.nestContainerC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL 80).Meets 0
        (Kraken.Labels.label! "ib_nest_container") := by
  intro M ro _ _ V EL
  exact ConLecheX86.F2.Compose.Closed.NestShareM.nestContainerC_tierOfM M V EL
    (ConLecheX86.F2.Compose.Closed.Part261.ib_nest_container_closed_c3 (ro := ro)
      ConLecheX86.F2.Compose.Closed.Dis.nestContainerMeets)

end ConLecheX86.F2.Compose.Closed.NckC3MPaid
