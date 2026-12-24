import ConLecheX86.F2.Prove.Kept.RuleBodyAt
import ConLecheX86.F2.Prove.Kept.RuleBodyAtCode
import ConLecheX86.F2.Prove.F5c.ILPResT
import ConLecheX86.F2.Prove.Kept.RuleBodyAtCodeText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Store (Tables2)

namespace ConLecheX86.F2.Prove.Kept.RBA

variable [XHost]

theorem rule_body_at_meets_f2_of {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.rule_body_at k)
    (cal : RbaCallees V) (hbnd : ConLecheX86.F2.Prove.Kept.RBA.Proof.ILPBnd) :
    (rbaC V).Meets 0 (Kraken.Labels.label! "rule_body_at") :=
  rule_body_at_meets_code_of (by rw [ConLecheX86.F2.Prove.Kept.RBACode.code_eq_text]; exact hk) cal hbnd

omit [XHost] in
theorem Proof.ilpBnd : ConLecheX86.F2.Prove.Kept.RBA.Proof.ILPBnd :=
  fun hw hl hd h => (ConLecheX86.F2.Prove.F5c.ilpResT hw hl hd h).2.2.2.2

theorem rule_body_at_meets_f2 {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.rule_body_at k)
    (cal : RbaCallees V) : (rbaC V).Meets 0 (Kraken.Labels.label! "rule_body_at") :=
  rule_body_at_meets_f2_of hk cal Proof.ilpBnd

end ConLecheX86.F2.Prove.Kept.RBA
