import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.StripText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem ib_strip_pis_body_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_ib_strip_pis : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: code) (σ : Type)
    [ConLecheX86.Model.Ind.IndCtx σ] :
    (ConLecheX86.F2.Prove.F11.G0.stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_strip_pis
  exact ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_body_meets σ hk

end ConLecheX86.F2.Compose.Closed
