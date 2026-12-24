import ConLecheX86.Prove.Kept.RuleGetText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept.RuleGet

variable [XHost]

theorem rule_get_meets_f2 {k k2 : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.rule_get k) (hk2 : XInfixAt ConLecheX86.Text.Version29.fn.rule_spare k2) :
    ruleGetC.Meets 0 (Kraken.Labels.label! "rule_get") :=
  ConLecheX86.Prove.Kept.rule_get_meets hk hk2

end ConLecheX86.F2.Prove.Kept.RuleGet
