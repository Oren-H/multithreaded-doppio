import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Flush.Placed
import ConLecheX86.F2.Flush.TiersZ
import ConLecheX86.F2.Flush.TiersZText
import ConLecheX86.F2.Compose.Placed3.New

open Kraken.X64

namespace ConLecheX86.F2.Flush.Tiers2Pin

theorem cap_tiers_meets_f2 {ro : Program} : ∀ [XHost] [ConLecheX86.Compose.HostOf
    ConLecheX86.Text.Version29.code ro] [ConLecheX86.F2.Flush.Tiers.SecondRun], ConLecheX86.F2.Flush.Tiers.CapTiersZMeets := by
  intro _ _ _
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Flush.Placed.inf_cap_tiers
  obtain ⟨k2, hk2⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_cap_again
  exact ConLecheX86.F2.Flush.Tiers.Z.cap_tiers_meets hk hk2

end ConLecheX86.F2.Flush.Tiers2Pin
