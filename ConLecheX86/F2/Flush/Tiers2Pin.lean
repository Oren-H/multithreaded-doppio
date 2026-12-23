import ConLecheX86Text.Version14
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Flush.Placed
import ConLecheX86.F2.Flush.TiersZ

open Kraken.X64

namespace ConLecheX86.F2.Flush.Tiers2Pin

/-- **`cap_tiers` meets `capTiersZC` at the text**, no hypothesis left. -/
theorem cap_tiers_meets_f2 {ro : Program} : ∀ [XHost] [ConLecheX86.Compose.HostOf
    ConLecheX86.Text.Version14.code ro], ConLecheX86.F2.Flush.Tiers.CapTiersZMeets := by
  intro _ _
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Flush.Placed.inf_cap_tiers
  exact ConLecheX86.F2.Flush.Tiers.Z.cap_tiers_meets hk

end ConLecheX86.F2.Flush.Tiers2Pin
