import ConLecheX86.F2.Prove.Kept.XPutW
import ConLecheX86Text.Version37

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.F2.Prove.Kept.KrFarX

namespace ConLecheX86.F2.Prove.Kept.XPutW

theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.kr_x_put_w := by rfl

theorem kr_x_put_w_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_x_put_w k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hput2 : ConLecheX86.F2.Prove.Kept.SecondX.x2PutC.Meets 0 (Kraken.Labels.label! "kr_x2_put")) (hput : ConLecheX86.F2.Prove.Kept.XPut.xPutNC.Meets 72 (Kraken.Labels.label! "kr_x_put")) :
    xPutWC.Meets 72 (Kraken.Labels.label! "kr_x_put_w") :=
  xPutW_meets_code (code_eq_text ▸ hk) hfar hput2 hput

end ConLecheX86.F2.Prove.Kept.XPutW
