import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.StripText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Ind (IndCtx)

namespace ConLecheX86.F2.Compose.Closed.StripC3

open ConLecheX86.Compose (HostOf)

theorem ib_strip_pis_body_closed_c3 {ro : Program} : ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro]
    (σ : Type) [IndCtx σ],
    (ConLecheX86.F2.Prove.F11.G0.stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") := by
  intro _ _ σ _
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_strip_pis_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis)
  exact ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_body_meets σ hk

end ConLecheX86.F2.Compose.Closed.StripC3
