import ConLecheX86.F2.Prove.F1.Gap.MskOffMeets
import ConLecheX86.F2.Flush.ZeroSeenPin

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.F2.Prove.F1.Gap

/-- The leaf's listing is the text's. -/
theorem msk_off_eq_text : ConLecheX86.Text.Version29.fn.msk_off = ConLecheX86.F2.Prove.F1.MskOff.code := by rfl

/-- **`cap_zero_seen` clears an area, wherever it lies**, in every host of the text's code. -/
theorem zsAt_meets_f2 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro] :
    ConLecheX86.Prove.Cap16.ZeroSide.Seen.zwAtC.Meets 0 (Kraken.Labels.label! "cap_zero_seen") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_cap_again
  rw [ConLecheX86.F2.Flush.ZeroSeenPin.seen_split] at h
  exact ConLecheX86.Prove.Cap16.ZeroSide.Seen.zsAt_meets_code (XInfixAt.append_left (ConLecheX86.Check.Final.xinfix_append_right h))

/-- **`msk_off` over the text.** -/
theorem msk_off_meets {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro] : mskOffC.Meets 32 (Kraken.Labels.label! "msk_off") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_msk_off
  exact mskOff_of (ConLecheX86.F2.Prove.F1.MskOff.msk_off_words (msk_off_eq_text ▸ h) (zsAt_meets_f2 (ro := ro)))

end ConLecheX86.F2.Prove.F1.Gap
