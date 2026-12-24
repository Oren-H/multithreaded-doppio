import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Closed.PartESort
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.TeleTierM

theorem ib_check_tele_tierOfM {ro : Program} (M : LMap) (V : Views)
    (check_tele_field : ∀ [XHost] (T : TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_tele k → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.ccvIC T nd).Meets 0 (Kraken.Labels.label! "check_constant_val") →
      (ConLecheX86.F2.Prove.F11.stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") →
      (ConLecheX86.F2.Prove.F11.G2.teleC T nd).Meets 0 (Kraken.Labels.label! "ib_check_tele"))
    (stripPisBodyIC_text : ∀ [XHost] (T : TierI) (nd : Nat) {k_sp : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k_sp →
      (ConLecheX86.F2.Prove.F11.stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (ccvIC_tier_c3M_closed_ro : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
      (M : LMap) (V : Views) {nc : Nat}, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
      (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F9.ESort.ensureSortC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
        (Kraken.Labels.label! "ensure_sort") →
      (ConLecheX86.F2.Prove.F11.ccvIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nc).Meets 0
        (Kraken.Labels.label! "check_constant_val"))
    (F : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro],
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_tele k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.teleC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_tele") := by
  intro _ _ k hk nd hnd
  obtain ⟨_k_sp, h_sp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis
  exact check_tele_field (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk nd
    (ccvIC_tier_c3M_closed_ro M V hnd
      (ConLecheX86.F2.Compose.KnotM.inferMeetsM M V.WL F ConLecheX86.Prove.F7.fuelTop)
      (ConLecheX86.F2.Compose.Closed.PartESort.ensure_sort_closed_c3 (ro := ro) _ _
        ConLecheX86.Prove.F7.fuelTop
        (ConLecheX86.F2.Compose.KnotM.whnfMeetsM M V.WL F ConLecheX86.Prove.F7.fuelTop)))
    (stripPisBodyIC_text (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd h_sp)

end ConLecheX86.F2.Compose.Closed.TeleTierM
