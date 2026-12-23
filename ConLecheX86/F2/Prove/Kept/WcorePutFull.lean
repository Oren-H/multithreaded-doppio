import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XPut

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.Fresh (freshC)

namespace ConLecheX86.F2.Prove.Kept.WcorePut

variable [XHost]

end ConLecheX86.F2.Prove.Kept.WcorePut

namespace ConLecheX86.F2.Prove.Kept.WcorePut

variable [XHost]

theorem kr_wcore_put_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.kr_wcore_put k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hx : XPut.xPutC.Meets 48 (Kraken.Labels.label! "kr_x_put"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    wcorePutC.Meets 48 (Kraken.Labels.label! "kr_wcore_put") :=
  kr_wcore_put_meets_f2 hk hf hx hl

end ConLecheX86.F2.Prove.Kept.WcorePut

namespace ConLecheX86.F2.Prove.Kept.XPut

variable [XHost]

end ConLecheX86.F2.Prove.Kept.XPut
