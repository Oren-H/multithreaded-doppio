import ConLecheX86.Hand.F2.Prove.Kept.NamesPass.Arms
import ConLecheX86.Hand.F2.Prove.Kept.NamesPass.Whole
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.PassText
import ConLecheX86.Hand.Prove.Lpu2.Meets
import ConLecheX86.Hand.Prove.Lpu2.SubsetText
import ConLecheX86.Hand.Compose.PlacedLpu2
import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.CodeText
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.All
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkXMeets
import ConLecheX86.Hand.Prove.Lpu.Meets
import ConLecheX86.Hand.Prove.Lpu.Subset
import ConLecheX86.Hand.Prove.Lpu.SubsetText
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Supply.ArmsAtMapText
import ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

namespace ConLecheX86.F2.Compose.Supply.NamesPassAt

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version30.code ro]

include ro

/-- **`names_pass`' contract over the whole image** in the composed code, at every map. -/
theorem names_pass_c16 (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L2 : Lim2) : (ConLecheX86.Hand.F2.Prove.Kept.NamesPass.passWholeC M L2).Meets 0 (Kraken.Labels.label! "names_pass") := by
  obtain ⟨_, hp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_names_pass
  obtain ⟨_, hf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_names_first
  obtain ⟨_, hl⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu
  obtain ⟨_, h2⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2
  exact ConLecheX86.Hand.F2.Prove.Kept.NamesPass.pass_whole_meets M (ConLecheX86.Hand.F2.Prove.Kept.NamesLater.names_pass_meets hp hf hl h2)

/-- **`names_pass` in the arms' form**, at every map and input length. -/
theorem pass_at (P : MapAt) (n : Nat) : (ConLecheX86.F2.Prove.F9.Arms.namesPassCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "names_pass") :=
  ConLecheX86.Hand.F2.Prove.Kept.NamesPass.pass_arms P.M (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR
    (ConLecheX86.F2.Compose.Values.F9PinsGeoMClosed.keep_viewsAt P.M P.is n)
    (names_pass_c16 (ro := ro) P.M _)

end ConLecheX86.F2.Compose.Supply.NamesPassAt
