import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.MjECMHps
import ConLecheX86.F2.Compose.Closed.G3GrtM
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.MjECMHpsClosed

/-- **`hps_at`'s binder `cbcX_c3M`, word for word**, with
no hypothesis. -/
theorem cbcX_c3M_closed :
    ∀ {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb)
      (V : ConLecheX86.F2.Compose.Views) [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes") :=
  ConLecheX86.F2.Compose.Closed.MjECMHps.cbcX_c3M_hps
    @ConLecheX86.F2.Compose.Closed.G3M.ib_inst_pis_with_env_c3M

end ConLecheX86.F2.Compose.Closed.MjECMHpsClosed
