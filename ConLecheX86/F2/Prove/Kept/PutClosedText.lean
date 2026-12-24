import ConLecheX86.F2.Prove.Kept.PutClosed
import ConLecheX86.F2.Prove.Kept.ResWalkMeets
import ConLecheX86.F2.Prove.Kept.PmPutMeets
import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.Kept.TypePutJText
import ConLecheX86.F2.Prove.Kept.FreshMeetsText
import ConLecheX86.F2.Prove.Kept.XPutText
import ConLecheX86.F2.Prove.Kept.WcorePutText

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept

variable [XHost]

open ConLecheX86.F2.Prove.Kept.Fresh in
theorem TypePut.kr_type_put_closed_f2 {k kx kf kr : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_type_put k)
    (hx : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_put kx)
    (hf : XInfixAt ConLecheX86.Text.Version29.fn.kr_fresh kf)
    (hr : XInfixAt ConLecheX86.Text.Version29.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (hfx : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hf1 : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m")) :
    TypePut.typePutCJ.Meets 72 (Kraken.Labels.label! "kr_type_put") :=
  TypePutJ.kr_type_put_meets_f2 hk hf1 (kr_fresh_meets_f2 hf (res_walk_meets hr (2 ^ 64)))
    (XPut.kr_x_put_meets_f2 hx hfx (kr_fresh_meets_f2 hf (res_walk_meets hr (2 ^ 64))) hl) hl

open ConLecheX86.F2.Prove.Kept.Fresh in
theorem XPut.kr_x_put_closed_f2 {k kf kr : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_put k)
    (hf : XInfixAt ConLecheX86.Text.Version29.fn.kr_fresh kf)
    (hr : XInfixAt ConLecheX86.Text.Version29.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (hfx : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) :
    XPut.xPutC.Meets 72 (Kraken.Labels.label! "kr_x_put") :=
  XPut.kr_x_put_meets_f2 hk hfx (kr_fresh_meets_f2 hf (res_walk_meets hr (2 ^ 64))) hl

open ConLecheX86.F2.Prove.Kept.Fresh in
/-- The same at every memo number. -/
theorem XPut.kr_x_put_closed_N {k kf kr : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_put k)
    (hf : XInfixAt ConLecheX86.Text.Version29.fn.kr_fresh kf)
    (hr : XInfixAt ConLecheX86.Text.Version29.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (hfx : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) :
    XPut.xPutNC.Meets 72 (Kraken.Labels.label! "kr_x_put") :=
  XPut.kr_x_put_meets_N hk hfx (kr_fresh_meets_f2 hf (res_walk_meets hr (2 ^ 64))) hl

end ConLecheX86.F2.Prove.Kept
