import ConLecheX86Text.Version30
import ConLecheX86.Prove.Kept.XGet
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.XGet

variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_eq_f2 : ConLecheX86.Prove.Kept.XGet.code = ConLecheX86.Text.Version30.fn.kr_x_get := by rfl

theorem kr_x_get_meets_N {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.kr_x_get k) (hfar : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hmore : ConLecheX86.Prove.Kept.XGet.xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more")) :
    ConLecheX86.Prove.Kept.XGet.xGetNC.Meets 72 (Kraken.Labels.label! "kr_x_get") :=
  ConLecheX86.Prove.Kept.XGet.xGet_meets_code (code_eq_f2 ▸ hk) hfar hmore

theorem kr_x_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.kr_x_get k) (hfar : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hmore : ConLecheX86.Prove.Kept.XGet.xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more")) :
    ConLecheX86.Prove.Kept.XGet.xGetC.Meets 72 (Kraken.Labels.label! "kr_x_get") :=
  ConLecheX86.Prove.Kept.XGet.xGet_of_N (kr_x_get_meets_N hk hfar hmore)

end ConLecheX86.F2.Prove.Kept.XGet
