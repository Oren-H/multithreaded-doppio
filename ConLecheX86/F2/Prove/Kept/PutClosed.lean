import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.TypePutJ
import ConLecheX86.F2.Prove.Kept.PmPutMeets
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.F2.Prove.Kept.ResWalkMeets

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept

theorem FreshUse.freshNext : FreshUse.FreshNext := fun x _ _ _ hx hb hs => Fresh.fresh_next (x := x) hx hb hs

variable [XHost]

open ConLecheX86.F2.Prove.Kept.Fresh in
theorem TypePut.kr_type_put_closed_f2 {k kx kf kr : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_type_put k)
    (hx : XInfixAt ConLecheX86.Text.Version14.fn.kr_x_put kx)
    (hf : XInfixAt ConLecheX86.Text.Version14.fn.kr_fresh kf)
    (hr : XInfixAt ConLecheX86.Text.Version14.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    TypePut.typePutCJ.Meets 48 (Kraken.Labels.label! "kr_type_put") :=
  TypePutJ.kr_type_put_meets_f2 hk (kr_fresh_meets_f2 hf (res_walk_meets hr (2 ^ 64)))
    (XPut.kr_x_put_meets_f2 hx (kr_fresh_meets_f2 hf (res_walk_meets hr (2 ^ 64))) hl) hl

open ConLecheX86.F2.Prove.Kept.Fresh in
theorem XPut.kr_x_put_closed_f2 {k kf kr : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.kr_x_put k)
    (hf : XInfixAt ConLecheX86.Text.Version14.fn.kr_fresh kf)
    (hr : XInfixAt ConLecheX86.Text.Version14.fn.res_walk kr)
    (hl : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    XPut.xPutC.Meets 48 (Kraken.Labels.label! "kr_x_put") :=
  XPut.kr_x_put_meets_f2 hk (kr_fresh_meets_f2 hf (res_walk_meets hr (2 ^ 64))) hl

end ConLecheX86.F2.Prove.Kept
