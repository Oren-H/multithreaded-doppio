import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F11.StreamRecs32Meets77
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.Prove.F11.G4.FireFR32Ext14
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.F2.Compose.Closed.PartRecsM

open ConLecheX86.Compose (HostOf)

/-- **`ib_stream_recs_check` meets `recsCheckIC32 (tierOfM M V) fireFR32 nd` at the map**, from its three
tier-reading callee contracts at the map's tier. -/
theorem ib_stream_recs_check32_atM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hN : (ConLecheX86.F2.Prove.F11.nestedOkIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) fireFR32 128).Meets 0
      (Kraken.Labels.label! "ib_stream_nested_ok"))
    (hT : (ConLecheX86.F2.Prove.F11.recTyIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 160).Meets 0
      (Kraken.Labels.label! "ib_rec_ty_check"))
    (hR : (ConLecheX86.F2.Prove.F11.rulesCheckIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 192).Meets 0
      (Kraken.Labels.label! "ib_stream_rules_check"))
    (nd : Nat) (hnd : 256 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.recsCheckIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) fireFR32 nd).Meets 0
      (Kraken.Labels.label! "ib_stream_recs_check") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Stream1_ib_stream_recs_check
  obtain ⟨_, h_rs⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Stream1_ib_stream_rules_shape
  exact ConLecheX86.F2.Prove.F11.StreamRecs32Meets.ib_stream_recs_check_meets32
    (T := ConLecheX86.F2.Compose.TierM.tierOfMR M V) (FR32 := fireFR32) (hk := hk) (nd := nd) (nn := 128)
    (nt := 160) (nr := 192) (hnd := ⟨by omega, by omega, by omega⟩)
    (hS := ConLecheX86.F2.Prove.F11.StreamRulesShape.ib_stream_rules_shape_meets h_rs)
    (hN := hN) (hT := hT) (hR := hR)
    (hFR := fun st st' R R32 m M' n hx =>
      ConLecheX86.Prove.F11.G4.FireFR32Ext14.fireFR32_ext st st' R R32 m M' n hx)

end ConLecheX86.F2.Compose.Closed.PartRecsM
