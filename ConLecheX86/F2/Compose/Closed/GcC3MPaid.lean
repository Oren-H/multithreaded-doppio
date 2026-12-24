import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.GcC3M
import ConLecheX86.F2.Compose.Closed.GcC3
import ConLecheX86.F2.Prove.F11.Nest.GroupCtors
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.Nest.GroupCtorsText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.GcC3MPaid

theorem group_ctors_c3M :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views)
      (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) {nd : Nat}
      (_hnd : 160 ≤ nd)
      (_hnc : (ConLecheX86.F2.Prove.F11.Nest.nestContainerC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL 80).Meets 0
        (Kraken.Labels.label! "ib_nest_container"))
      (_hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")),
      (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL nd).Meets 0
        (Kraken.Labels.label! "ib_nest_group_ctors") := by
  intro ro _ _ M V EL nd hnd hnc hal
  exact ConLecheX86.F2.Compose.Closed.GcC3M.group_ctors_c3M (ro := ro)
    (fun hk T L hnc' hal' => ConLecheX86.F2.Prove.F11.Nest.Proof.ib_nest_group_ctors_meets hk T L hnc' hal')
    (fun T L _ _ hle _ h => ConLecheX86.F2.Compose.Closed.GcC3.groupCtorsC_mono_need T L hle h)
    M V EL hnd hnc hal

end ConLecheX86.F2.Compose.Closed.GcC3MPaid
