import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.OvlPopM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.PopM

theorem h_pop_atM [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ∀ nO : Nat, (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nO).Meets 0
      (Kraken.Labels.label! "ovl_pop_to") := by
  intro nO
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_ovl_pop_to
  obtain ⟨_, he⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
  exact ConLecheX86.F2.Compose.Supply.OvlPopM.ovlPopToN_meets_tierOfM M V nO hk he

end ConLecheX86.F2.Compose.Supply.PopM
