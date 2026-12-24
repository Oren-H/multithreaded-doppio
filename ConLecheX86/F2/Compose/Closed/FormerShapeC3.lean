import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.lvl_zeroness
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Prove.F11.G0.FormerShape
import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.G0.FormerShapeText
import ConLecheX86.F2.Prove.F11.G0.PiResultText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model (RState)
open ConLecheX86.F2.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Closed.FormerShapeC3

theorem formerShapeC_closed_c3 {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (T : TierI) :
    (@ConLecheX86.F2.Prove.F11.G0.formerShapeC _ RState T.I).Meets 0
      (Kraken.Labels.label! "ib_former_shape") := by
  obtain ⟨k_fz, h_fz⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_former_shape
  obtain ⟨k_lz, h_lz⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lvl_zeroness
  obtain ⟨k_sp, h_sp⟩ := ConLecheX86.Compose.HostOf.placed
    (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis
  letI : ConLecheX86.Model.Ind.IndCtx RState := T.I
  exact ConLecheX86.F2.Prove.F11.G0.FormerShape.ib_former_shape_meets RState h_fz
    (ConLecheX86.F2.Prove.F11.G0.PiResult.ib_pi_result_meets h_sp)
    (ConLecheX86.F2.Compose.Closed.lvl_zeroness_closed h_lz)

end ConLecheX86.F2.Compose.Closed.FormerShapeC3
