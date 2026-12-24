import ConLecheX86.Prove.Kept.XGetMore
import ConLecheX86.F2.Prove.Kept.SecondXCodeText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.XGet

variable [XHost]

theorem kr_x_get_more_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.kr_x2 k) (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get"))
    (hlook : ConLecheX86.F2.Prove.Kept.SecondX.x2LookC.Meets 0 (Kraken.Labels.label! "kr_x2_look")) :
    ConLecheX86.Prove.Kept.XGet.xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more") := by
  rw [← ConLecheX86.F2.Prove.Kept.SecondX.code_eq_text] at hk
  exact ConLecheX86.Prove.Kept.XGet.more_meets_code hk.append_right.append_right.append_right hl hlook

end ConLecheX86.F2.Prove.Kept.XGet
