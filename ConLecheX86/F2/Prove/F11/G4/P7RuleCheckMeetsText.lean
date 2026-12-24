import ConLecheX86.F2.Prove.F11.G4.P7RuleCheckMeets
import ConLecheX86.F2.Prove.F11.G4.P7CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7
open ConLecheX86.F2.Prove.F11.G4.P7.Code (code code_eq_text)

namespace ConLecheX86.F2.Prove.F11.G4.P7.RuleCheck

open_if_ns ConLecheX86.Prove
variable [XHost] (T : TierI)

/-- **`ib_class_rule_check` meets `rcC` (THE RESULT).** The code the reader reads from the pinned text
`ib_class_rules_ok.s`, placed anywhere in any host program, meets `rcC T mode nd` whenever its
seven callees meet their contracts: the call returns with `classRuleCheck mode fe pushed cvR n gen` run from the
model state the bytes stand for, or ends at a give-up. -/
theorem ib_class_rule_check_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k)
    (mode : ConLeche.CheckMode) (nd : Nat)
    (hH : (hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hA : (allLPK T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hC : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hI : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hS : (ConLecheX86.F2.Prove.F11.G4.stripLamsIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_lams"))
    (hM : (ConLecheX86.F2.Prove.F11.G4.mentionsAnyIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (hMH : (mentionsAnyHIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any")) :
    (rcC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rule_check") :=
  rc_meets_code T (code_eq_text ▸ hk) mode nd hH hA hC hI hS hM hMH

end ConLecheX86.F2.Prove.F11.G4.P7.RuleCheck
