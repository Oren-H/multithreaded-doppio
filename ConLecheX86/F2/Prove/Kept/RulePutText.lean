import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.Kept.RulePut
import ConLecheX86.Prove.Kept.RuleGetText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept

theorem rulePutCode_eq_text : SparePut.putCode = ConLecheX86.Text.Version30.fn.rule_put := by rfl

variable [XHost]

theorem rule_put_meets_f2 {k k2 : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.rule_put k) (hk2 : XInfixAt ConLecheX86.Text.Version30.fn.rule_spare k2) :
    rulePutC.Meets 0 (Kraken.Labels.label! "rule_put") := by
  rw [← ConLecheX86.Prove.Kept.spareCode_eq_text] at hk2
  exact SparePut.rule_put_meets_code (rulePutCode_eq_text ▸ hk) (ConLecheX86.Check.Final.xinfix_append_right hk2)

end ConLecheX86.F2.Prove.Kept
