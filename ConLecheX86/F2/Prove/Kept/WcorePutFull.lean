import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutText
import ConLecheX86.F2.Prove.Kept.WcorePutText

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.Fresh (freshC)

namespace ConLecheX86.F2.Prove.Kept.WcorePut

variable [XHost]

end ConLecheX86.F2.Prove.Kept.WcorePut

namespace ConLecheX86.F2.Prove.Kept.WcorePut

variable [XHost]

theorem kr_wcore_put_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_wcore_put k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hx : XPut.xPutC.Meets 72 (Kraken.Labels.label! "kr_x_put"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (hf2 : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1496#64 1504#64).Meets 56 (Kraken.Labels.label! "kr_far_t2m")) :
    wcorePutC.Meets 72 (Kraken.Labels.label! "kr_wcore_put") :=
  kr_wcore_put_meets_f2 hk hf hx hl hf2

end ConLecheX86.F2.Prove.Kept.WcorePut

namespace ConLecheX86.F2.Prove.Kept.XPut

variable [XHost]

end ConLecheX86.F2.Prove.Kept.XPut
