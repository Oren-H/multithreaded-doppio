import ConLecheX86.F2.Prove.F1.Gap.PsIdMeets
import ConLecheX86Text.Version37

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F1.Gap.PsId

/-- The blocks are the text's. -/
theorem code_eq_text : ConLecheX86.Text.Version37.fn.ps_id = ConLecheX86.Hand.Prove.F1.PsId.code := by rfl

variable [XHost]

/-- **`ps_id` meets `psIdC`** on the text's `fn.ps_id` at any placement: 80 bytes of stack. -/
theorem ps_id_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ps_id k) (hsw : mskOffC.Meets 32 (Kraken.Labels.label! "msk_off")) :
    psIdC.Meets 80 (Kraken.Labels.label! "ps_id") := ps_id_meets_code (code_eq_text ▸ hk) hsw

/-- **`ps_id` at an operand**: 40 bytes of stack. -/
theorem ps_id_opr_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ps_id k) (hsw : mskOffC.Meets 32 (Kraken.Labels.label! "msk_off")) :
    psIdOprC.Meets 40 (Kraken.Labels.label! "ps_id") := ps_id_opr_code (code_eq_text ▸ hk) hsw

end ConLecheX86.F2.Prove.F1.Gap.PsId
