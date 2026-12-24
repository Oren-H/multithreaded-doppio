import ConLecheX86.F2.Again.AgainText
import ConLecheX86.F2.Again.Restart.ZeroAgain

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Again

set_option maxRecDepth 8192 in
theorem ends_in_text : ConLecheX86.Text.Version37.fn.x2_ends =
    ConLecheX86.Text.Version37.fn.x2_ends.take 23 ++ (Restart.zaCode ++ ConLecheX86.Text.Version37.fn.x2_ends.drop (23 + Restart.zaCode.length)) := by rfl

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]

include ro

theorem zero_again_at : Restart.zaC.Meets 16 (Kraken.Labels.label! "cap_zero_again") := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
  rw [ends_in_text] at h
  exact Restart.za_meets_code h.append_right.append_left (zero_seen_at (ro := ro))

end ConLecheX86.F2.Again
