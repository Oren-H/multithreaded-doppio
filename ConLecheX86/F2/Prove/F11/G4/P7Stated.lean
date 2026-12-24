import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4.P7RulesOkMeets
import ConLecheX86.F2.Prove.F11.G4.P7RulesOfMeets
import ConLecheX86.F2.Prove.F11.G4.P7RulesOfLoop
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.G4.P7RulesOfMeetsText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G4.P7.Stated
open ConLecheX86.Prove.F11 (ibAllocC)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F11.G4.P7 (rulesOfC rulesOkC)

variable [XHost] (T : TierI)

theorem ib_class_rules_of_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k)
    (mode : ConLeche.CheckMode) (nd : Nat)
    (hAl : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hP : (ConLecheX86.F2.Prove.F11.G4.paramLevelsIC T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hG : (ConLecheX86.F2.Prove.F11.G4.P0b.genRuleC T nd).Meets 0 (Kraken.Labels.label! "ib_class_gen_rule"))
    (hR : (ConLecheX86.F2.Prove.F11.G4.P7.rcC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rule_check")) :
    (rulesOfC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_of") :=
  ConLecheX86.F2.Prove.F11.G4.P7.RulesOf.ib_class_rules_of_meets_of_loop T hk mode nd hAl
    (fun a R ra t g => ConLecheX86.F2.Prove.F11.G4.P7.RulesOf.r_loop T
      (ConLecheX86.F2.Prove.F11.G4.P7.Code.code_eq_text ▸ hk) mode nd hP hG hR a R ra t g)

theorem ib_class_rules_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k)
    (mode : ConLeche.CheckMode) (nd : Nat)
    (hAl : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hO : (rulesOfC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_of")) :
    (rulesOkC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_ok") :=
  RulesOk.ib_class_rules_ok_meets_both T hk mode nd hAl hO

end ConLecheX86.F2.Prove.F11.G4.P7.Stated
