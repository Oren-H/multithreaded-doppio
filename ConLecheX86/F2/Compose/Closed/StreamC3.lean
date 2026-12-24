import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F11.StreamKCheck
import ConLecheX86.F2.Prove.F11.StreamRulesCheck
import ConLecheX86.F2.Compose.Closed.PartRecK
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Prove.F11.StreamRulesCheckText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.StreamC3

open ConLecheX86.Compose (HostOf)

theorem ib_stream_rules_check_closed_c3 {ro : Program} : ∀ [XHost]
    [HostOf ConLecheX86.Text.Version26.code ro]
    (T : ConLecheX86.F2.Prove.F11.TierI) (nb na nd : Nat),
    (ConLecheX86.F2.Prove.F11.ruleBindsIC T nb).Meets 0 (Kraken.Labels.label! "ib_rule_binds") →
    (ConLecheX86.F2.Prove.F11.ruleAgreeIC T na).Meets 0 (Kraken.Labels.label! "ib_rule_agree") →
    (nb + 64 ≤ nd ∧ na + 64 ≤ nd) →
    (ConLecheX86.F2.Prove.F11.rulesCheckIC T nd).Meets 0 (Kraken.Labels.label! "ib_stream_rules_check") := by
  intro _ _ T nb na nd hB hA hnd
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F11Stream1_ib_stream_rules_check_c3 ▸
      ConLecheX86.F2.Compose.Placed3.inf3_ib_stream_rules_check)
  exact ConLecheX86.F2.Prove.F11.StreamRulesCheck.ib_stream_rules_check_meets T hk nb na nd hB hA hnd

theorem ib_stream_k_check_closed_c3_shapeV {ro : Program} : ∀ [XHost]
    [HostOf ConLecheX86.Text.Version26.code ro],
    (ConLecheX86.Prove.F11.StreamKCheck.kcC ConLecheX86.Prove.F11.shapeV).Meets 0
      (Kraken.Labels.label! "ib_stream_k_check") := by
  intro _ _
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F11Stream1_ib_stream_k_check_c3 ▸
      ConLecheX86.F2.Compose.Placed3.inf3_ib_stream_k_check)
  exact ConLecheX86.F2.Prove.F11.StreamKCheck.ib_stream_k_check_meets ConLecheX86.Prove.F11.shapeV hk
    (ConLecheX86.F2.Compose.Closed.PartRecK.ib_rec_k_expected_closed_c3 (ro := ro))

end ConLecheX86.F2.Compose.Closed.StreamC3
