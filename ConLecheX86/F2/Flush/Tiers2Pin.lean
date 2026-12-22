import ConLecheX86Text.Version9
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Flush.Placed
import ConLecheX86.F2.Flush.Tiers2

namespace ConLecheX86.F2.Flush.Tiers2Pin

theorem cap_tiers_meets_f2 {ro : Program} : ∀ [XHost] [ConLecheX86.Compose.HostOf
    ConLecheX86.Text.Version9.code ro], ConLecheX86.F2.Flush.Tiers.CapTiersMeets := by
  intro _ _
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Flush.Placed.inf_cap_tiers
  exact ConLecheX86.F2.Flush.Tiers.cap_tiers_meets hk

end ConLecheX86.F2.Flush.Tiers2Pin
