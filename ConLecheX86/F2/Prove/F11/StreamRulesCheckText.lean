import ConLecheX86.F2.Prove.F11.StreamRulesCheck
import ConLecheX86.Prove.F11.StreamRulesCheckCodeText
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRulesCheck

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.StreamRulesCheckCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
variable (T : TierI)
variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_f2 :
    ConLecheX86.Text.F2.fn.ib_stream_rules_check = ConLecheX86.Text.F11Stream1.fn.ib_stream_rules_check := rfl

theorem ib_stream_rules_check_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_rules_check k) (nb na nd : Nat)
    (hB : (ruleBindsIC T nb).Meets 0 (Kraken.Labels.label! "ib_rule_binds"))
    (hA : (ruleAgreeIC T na).Meets 0 (Kraken.Labels.label! "ib_rule_agree"))
    (hnd : nb + 64 ≤ nd ∧ na + 64 ≤ nd) :
    (rulesCheckIC T nd).Meets 0 (Kraken.Labels.label! "ib_stream_rules_check") :=
  rules_check_meets_code T (code_eq_text ▸ code_f2 ▸ hk) nb na nd hB hA hnd

end ConLecheX86.F2.Prove.F11.StreamRulesCheck
