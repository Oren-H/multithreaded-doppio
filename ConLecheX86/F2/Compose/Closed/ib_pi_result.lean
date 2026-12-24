import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.F2.Prove.F11.G0.PiResultText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem ib_pi_result_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_ib_strip_pis : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: code) {σ : Type}
    [ConLecheX86.Model.Ind.IndCtx σ] :
    (ConLecheX86.F2.Prove.F11.G0.piResultC σ).Meets 0 (Kraken.Labels.label! "ib_pi_result") := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_strip_pis
  exact ConLecheX86.F2.Prove.F11.G0.PiResult.ib_pi_result_meets hk

end ConLecheX86.F2.Compose.Closed
