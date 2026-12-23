import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Nest.FrameSortsKeep
import ConLecheX86.F2.Compose.Placed3.Labels5
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.NestFsC3M

theorem frame_sorts_c3M {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ro] (T : ConLecheX86.F2.Prove.F11.TierI)
    (nd dO dS : Nat) (hnd : 64 + max dO dS ≤ nd)
    (hop : (ConLecheX86.F2.Prove.F11.openPisEC T dO).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfsG : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T dS).Meets 0
      (Kraken.Labels.label! "ib_field_sorts")) :
    ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.frameSortsKC T mode nd).Meets 0
      (Kraken.Labels.label! "ib_nest_frame_sorts") := by
  intro mode
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3l_F11_Nest_Code_IbNestFrameSorts_code
  exact ConLecheX86.F2.Prove.F11.Nest.FrameSorts.ib_nest_frame_sorts_meets_keep hk T mode nd dO dS hnd hop hfsG

theorem frame_sorts_c3M_tierOf {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) (nd : Nat) (hnd : 1168 ≤ nd)
    (hop : (ConLecheX86.F2.Prove.F11.openPisEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
      (Kraken.Labels.label! "ib_open_pis"))
    (hfsG : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1104).Meets 0
      (Kraken.Labels.label! "ib_field_sorts")) :
    ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.frameSortsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode nd).Meets 0
      (Kraken.Labels.label! "ib_nest_frame_sorts") :=
  frame_sorts_c3M (ro := ro) (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd 80 1104 (by omega) hop hfsG

end ConLecheX86.F2.Compose.Closed.NestFsC3M
