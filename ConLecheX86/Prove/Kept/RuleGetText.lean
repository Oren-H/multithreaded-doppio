import ConLecheX86.F2.Prove.Kept.RuleGetRun
import ConLecheX86.F2.Prove.Kept.RulePut
import ConLecheX86.Check.Final
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Kept

def getGap : Program := ⸨prog|
  xorl %eax, %eax⸩

theorem ruleGetCode_eq_text : ConLecheX86.F2.Prove.Kept.Spare.getCode ++ getGap = ConLecheX86.Text.Version37.fn.rule_get := by rfl

theorem spareCode_eq_text : ConLecheX86.F2.Prove.Kept.Spare.getSpareCode ++ ConLecheX86.F2.Prove.Kept.SparePut.moreCode = ConLecheX86.Text.Version37.fn.rule_spare := by rfl

variable [XHost]

theorem rule_get_meets {k k2 : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.rule_get k) (hk2 : XInfixAt ConLecheX86.Text.Version37.fn.rule_spare k2) :
    ruleGetC.Meets 0 (Kraken.Labels.label! "rule_get") := by
  rw [← ruleGetCode_eq_text] at hk
  rw [← spareCode_eq_text] at hk2
  exact ConLecheX86.F2.Prove.Kept.Spare.rule_get_meets_code hk.append_left hk2.append_left

end ConLecheX86.Prove.Kept
