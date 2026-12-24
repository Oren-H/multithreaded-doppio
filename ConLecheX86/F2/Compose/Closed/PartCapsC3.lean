import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F11.G2.Caps
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.F2.Compose.Closed.PartCapsC3

open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F11.Leaf

theorem ib_caps_at_closed_c3 {ro : Program} : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
    (T : ConLecheX86.F2.Prove.F11.TierI) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat),
    (ConLecheX86.F2.Prove.F11.G2.formerShapeG T nd).Meets 0 (Kraken.Labels.label! "ib_former_shape") →
    (ConLecheX86.F2.Prove.F11.G2.allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.G2.flagsAtG T FA nd).Meets 0 (Kraken.Labels.label! "ib_flags_at") →
    (ConLecheX86.F2.Prove.F11.G2.capsC T FA nd).Meets 0 (Kraken.Labels.label! "ib_caps_at") := by
  intro _ _ T FA nd hfz hal hfl
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F11G2_1_ib_caps_at_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_ib_caps_at)
  exact ConLecheX86.F2.Prove.F11.G2.Caps.ib_caps_at_meets T hk FA nd hfz hal hfl

end ConLecheX86.F2.Compose.Closed.PartCapsC3
