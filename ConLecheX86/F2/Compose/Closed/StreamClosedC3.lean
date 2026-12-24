import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.StreamClosedK
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.F11.StreamClosedKText
import ConLecheX86.F2.Prove.F5.HasLooseBVar2Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser

namespace ConLecheX86.F2.Compose.Closed.StreamClosedC3

open ConLecheX86.Compose (HostOf)

theorem ib_stream_closed_closed_c3 {ro : Program} : ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro]
    (T : ConLecheX86.F2.Prove.F11.TierI) {L2 : ConLecheX86.Model.Lim2}
    {K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 T.V}
    (L : ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv L2 T.V K) (nd : Nat), 32 ≤ nd →
    (ConLecheX86.F2.Prove.F11.closedK T nd).Meets 0 (Kraken.Labels.label! "ib_stream_closed") := by
  intro _ _ T L2 K L nd hnd
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Stream1_ib_stream_closed
  obtain ⟨kh, hkh⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_has_loose_bvar
  exact ConLecheX86.F2.Prove.F11.StreamClosedK.ib_stream_closed_meetsK (T := T) L hnd hk
    (ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets hkh
      (ConLecheX86.F2.Prove.F5.HLB.goMC_meets hkh))

end ConLecheX86.F2.Compose.Closed.StreamClosedC3
