import ConLecheX86Text.Version26
import ConLecheX86.Prove.Kept.XGet
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.XGet

variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_eq_f2 : ConLecheX86.Prove.Kept.XGet.code = ConLecheX86.Text.Version26.fn.kr_x_get := by rfl

theorem kr_x_get_meets_N {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.kr_x_get k) (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get"))
    (hfar : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) :
    ConLecheX86.Prove.Kept.XGet.xGetNC.Meets 72 (Kraken.Labels.label! "kr_x_get") :=
  ConLecheX86.Prove.Kept.XGet.xGet_meets_code (code_eq_f2 ▸ hk) hl hfar

theorem kr_x_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.kr_x_get k) (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get"))
    (hfar : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) :
    ConLecheX86.Prove.Kept.XGet.xGetC.Meets 72 (Kraken.Labels.label! "kr_x_get") :=
  ConLecheX86.Prove.Kept.XGet.xGet_of_N (kr_x_get_meets_N hk hl hfar)

end ConLecheX86.F2.Prove.Kept.XGet
