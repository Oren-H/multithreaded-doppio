import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.Kept.RuleGetText

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept.RuleGet

variable [XHost]

omit [XHost] in
theorem text_eq_f2 : ConLecheX86.Text.F2.fn.rule_get = ConLecheX86.Text.F8BMemo1.fn.rule_get :=
  (ConLecheX86.F2.Tie.Checker5_rule_get_f2.trans ConLecheX86.Compose.CutTieC3.F8BMemo1_rule_get_c3)

theorem rule_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.rule_get k) :
    ruleGetC.Meets 0 (Kraken.Labels.label! "rule_get") :=
  ConLecheX86.Prove.Kept.rule_get_meets (text_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Kept.RuleGet
