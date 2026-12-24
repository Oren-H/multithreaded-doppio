import ConLecheX86.F2.Prove.Kept.ZeroRules
import ConLecheX86.F2.Prove.Kept.SecondXCodeText
import ConLecheX86.F2.Flush.ZeroSeenPin
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Prove.Cap16.ZeroSide.SeenAny

open Kraken.X64

open Kraken.X64.Parser
open X86WP
open ConLecheX86.F2.Prove.Kept.SecondX (codeRules codeClear zrC x2ClearC)

namespace ConLecheX86.F2.Flush.ZeroRulesPin

theorem seenAny_meets_f2 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro] :
    ConLecheX86.Prove.Cap16.ZeroSide.zwAnyC.Meets 0 (Kraken.Labels.label! "cap_zero_seen") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_cap_again
  rw [ConLecheX86.F2.Flush.ZeroSeenPin.seen_split] at h
  exact ConLecheX86.Prove.Cap16.ZeroSide.Seen.zsAny_meets_code (XInfixAt.append_left (ConLecheX86.Check.Final.xinfix_append_right h))

theorem clear_meets_f2 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro] :
    x2ClearC.Meets 32 (Kraken.Labels.label! "kr_x2_clear") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_kr_x2
  rw [← ConLecheX86.F2.Prove.Kept.SecondX.code_eq_text] at h
  exact ConLecheX86.F2.Prove.Kept.SecondX.clear_meets_code h.append_right.append_right.append_left (seenAny_meets_f2 (ro := ro))

set_option maxRecDepth 4096 in
theorem rules_split : ConLecheX86.Text.Version29.fn.x2_ends
    = ConLecheX86.Text.Version29.fn.x2_ends.take 13 ++ (codeRules ++ ConLecheX86.Text.Version29.fn.x2_ends.drop (13 + codeRules.length)) := by rfl

theorem rules_meets_f2 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro] :
    zrC.Meets 32 (Kraken.Labels.label! "cap_zero_rules") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
  rw [rules_split] at h
  exact ConLecheX86.F2.Prove.Kept.SecondX.rules_meets_code h.append_right.append_left (seenAny_meets_f2 (ro := ro)) (clear_meets_f2 (ro := ro))

end ConLecheX86.F2.Flush.ZeroRulesPin
