import ConLecheX86.F2.Prove.F11.StreamPre
import ConLecheX86.F2.Prove.F11.StreamRecTyCodeText
import ConLecheX86.Prove.F11.StreamRulesCheckCodeText
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamPre

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section Pre

variable [XHost] (T : TierI)

theorem ib_stream_pre_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.ib_rec_ty_check k)
    (nd nc na nr nu : Nat)
    (hX : (closedK T nc).Meets 0 (Kraken.Labels.label! "ib_stream_closed"))
    (hA : (allLPK T na).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hC : (constsResolveK T nr).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hU : (ConLecheX86.F2.Prove.F9.Resolve.unresDC T nu).Meets 0 (Kraken.Labels.label! "unres_class"))
    (hnd : 32 + nc ≤ nd ∧ 32 + na ≤ nd ∧ 32 + nr ≤ nd ∧ nu ≤ nd)
    (hSorry : ∀ fe x σ, KRep T.V fe x σ → ConLecheX86.Prove.F9.Uc.SorryLive σ.store fe.wk) :
    (streamPreIC T nd).Meets 0 (Kraken.Labels.label! "ib_stream_pre") :=
  stream_pre_meets_code T (ConLecheX86.F2.Prove.F11.StreamRecTyCode.code_eq_text ▸ hk) nd nc na nr nu hX hA hC hU hnd hSorry

end Pre

section Agree

variable [XHost] (T : TierI)

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem rules_check_code_f2 :
    ConLecheX86.Text.F2.fn.ib_stream_rules_check = ConLecheX86.Text.F11Stream1.fn.ib_stream_rules_check := rfl

theorem ib_rule_agree_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_rules_check k)
    (nd np : Nat)
    (hP : (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (hI : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hnd : 32 + np ≤ nd) :
    (ruleAgreeIC T nd).Meets 0 (Kraken.Labels.label! "ib_rule_agree") :=
  rule_agree_meets_code T (StreamRulesCheckCode.code_eq_text ▸ rules_check_code_f2 ▸ hk) nd np hP hI hD hnd

end Agree

end ConLecheX86.F2.Prove.F11.StreamPre
