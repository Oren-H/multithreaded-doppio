import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Labels6
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

open X86WP (XHost XInfixAt)
open Kraken.X64.Parser X86WP

namespace ConLecheX86.F2.Compose.Supply.NestSpineC3M

theorem spine_len_nest_c3M {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.spineLenK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "spine_len") := by
  obtain ⟨_, hks⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3l_F5_Spine_code_len
  exact ConLecheX86.F2.Compose.Bridge.B22.spineLenK_of_spineLenC
    (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets hks)

end ConLecheX86.F2.Compose.Supply.NestSpineC3M
