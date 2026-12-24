import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.Hand.Compose.PlacedLpu2
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.Hand.Compose.NamesFirstClosed

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version29.code ro]

include ro

/-- **`names_first` meets `firstC`** in the composed code. -/
theorem names_first_at : ConLecheX86.Hand.Prove.Lpu2.Top.firstC.Meets 0 (Kraken.Labels.label! "names_first") := by
  obtain ⟨_, hF⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_names_first
  obtain ⟨_, hM⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lp_mark
  obtain ⟨_, hL⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu
  obtain ⟨_, h2⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2
  obtain ⟨_, hW⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ConLecheX86.Hand.F2.Prove.Kept.NamesLater.names_first_meets hF hM hL h2 (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hW)

end ConLecheX86.Hand.Compose.NamesFirstClosed
