import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.TeleTierM
import ConLecheX86.F2.Prove.F11.G2.Tele
import ConLecheX86.F2.Compose.Supply.Part117
import ConLecheX86.F2.Compose.Closed.CcvICC3M
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.G2.TeleText

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.TeleTierMDis

/-- **`ib_check_tele` at `TierM.tierOfM M V`, for every rodata `ro`**, no named hypothesis left. -/
theorem ib_check_tele_tierOfM_dis {ro : Program} (M : LMap) (V : Views)
    (F : ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro],
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_tele k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.teleC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_tele") :=
  ConLecheX86.F2.Compose.Closed.TeleTierM.ib_check_tele_tierOfM (ro := ro) M V
    @ConLecheX86.F2.Prove.F11.G2.Tele.ib_check_tele_meets
    @ConLecheX86.F2.Compose.Supply.Part117.stripPisBodyIC_text
    (@ConLecheX86.F2.Compose.Closed.CcvICC3M.ccvIC_tier_c3M_closed_ro ro)
    @F

end ConLecheX86.F2.Compose.Closed.TeleTierMDis
