import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.FkcC3MDis2
import ConLecheX86.F2.Compose.Closed.FamTeleMDis
import ConLecheX86.F2.Compose.Supply.Part228
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.NckC3MPaid

theorem fkc_c3M_tier (PartC3_callees : ConLecheX86.F2.Compose.Closed.PartC3.Callees) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) {ro : Program} [XHost]
      [HostOf ConLecheX86.Text.Version29.code ro] (V : ConLecheX86.F2.Compose.Views)
      (_EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
      (_hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf"))
      (_hin : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer"))
      (_hdq : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "defeq")),
      ∀ nd : Nat, 208 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Leaf.fkcC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_family_key_checks") := by
  intro M _ hM ro _ _ V EL hwh hin hdq
  exact ConLecheX86.F2.Compose.Closed.FkcC3MDis2.fkc_c3M_tier_dis2 M hM (ro := ro)
    (fun _ T L {_} hk c hTy hef hft hil hin' hdq' hi1 =>
      ConLecheX86.F2.Compose.Supply.Part228.ib_family_key_checks_field T L hk c hTy hef hft hil hin' hdq' hi1)
    (fun _ W {_} {_} {_} {_} h => ConLecheX86.F2.Compose.Supply.Part228.found_types_of_withEnv W h)
    (fun M' V' => ConLecheX86.F2.Compose.Closed.FamTeleMDis.famTele_c3M (ro := ro) M' V')
    PartC3_callees V EL hwh hin hdq

end ConLecheX86.F2.Compose.Closed.NckC3MPaid
