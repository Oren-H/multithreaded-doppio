import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Closed.StreamC3
import ConLecheX86.F2.Compose.F11Edges.StepRules
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.CutTieC3

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.RulesC3

open ConLecheX86.Compose (HostOf)

theorem ruleBindsIC_closed_c3 {ro : Program} : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
    (T : ConLecheX86.F2.Prove.F11.TierI),
    (ConLecheX86.F2.Prove.F11.ruleBindsIC T 16).Meets 0 (Kraken.Labels.label! "ib_rule_binds") := by
  intro _ _ T
  obtain ⟨_, h_sp⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_strip_pis_c3 ▸
      ConLecheX86.F2.Compose.Placed3.inf3_ib_strip_pis)
  obtain ⟨_, h_rb⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F11G4_1_ib_rule_binds_c3 ▸
      ConLecheX86.F2.Compose.Placed3.inf3_ib_rule_binds)
  exact ConLecheX86.F2.Compose.F11Edges.StepRules.ruleBindsIC_text T 16 0 (by decide) h_sp h_rb

theorem ib_stream_rules_check_closed_c3_binds {ro : Program} : ∀ [XHost]
    [HostOf ConLecheX86.Text.Version26.code ro] (T : ConLecheX86.F2.Prove.F11.TierI) (na nd : Nat),
    (ConLecheX86.F2.Prove.F11.ruleAgreeIC T na).Meets 0 (Kraken.Labels.label! "ib_rule_agree") →
    (80 ≤ nd ∧ na + 64 ≤ nd) →
    (ConLecheX86.F2.Prove.F11.rulesCheckIC T nd).Meets 0 (Kraken.Labels.label! "ib_stream_rules_check") := by
  intro _ _ T na nd hA hnd
  exact ConLecheX86.F2.Compose.Closed.StreamC3.ib_stream_rules_check_closed_c3 (ro := ro) T 16 na nd
    (ruleBindsIC_closed_c3 (ro := ro) T) hA ⟨by omega, hnd.2⟩

end ConLecheX86.F2.Compose.Closed.RulesC3
