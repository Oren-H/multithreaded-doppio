import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.ResWalkMeets
import ConLecheX86.F2.Prove.Kept.CtTyPut
import ConLecheX86.F2.Prove.Kept.CtValPut
import ConLecheX86.F2.Prove.Kept.CtTyPutText
import ConLecheX86.F2.Prove.Kept.FreshMeetsText
import ConLecheX86.F2.Prove.Kept.CtValPutText

open Kraken.X64

open X86WP
open X86WP (XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.Fresh

variable [XHost]

theorem kr_fresh_meets_f2_closed {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.kr_fresh k)
    (hr : XInfixAt ConLecheX86.Text.Version26.fn.res_walk k') :
    freshC.Meets 16 (Kraken.Labels.label! "kr_fresh") :=
  kr_fresh_meets_f2 hk (res_walk_meets hr (2 ^ 64))

end ConLecheX86.F2.Prove.Kept.Fresh

namespace ConLecheX86.F2.Prove.Kept.CtPut

variable [XHost]

theorem kr_ctty_put_meets_f2 {k k' k'' : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_put k)
    (hf : XInfixAt ConLecheX86.Text.Version26.fn.kr_fresh k') (hr : XInfixAt ConLecheX86.Text.Version26.fn.res_walk k'') :
    (ctPutC 0).Meets 48 (Kraken.Labels.label! "kr_ctty_put") :=
  kr_ctty_put_meets_f2_of hk (Fresh.kr_fresh_meets_f2_closed hf hr)

theorem kr_ctval_put_meets_f2 {k k' k'' : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_put k)
    (hf : XInfixAt ConLecheX86.Text.Version26.fn.kr_fresh k') (hr : XInfixAt ConLecheX86.Text.Version26.fn.res_walk k'') :
    (ctPutC 4).Meets 48 (Kraken.Labels.label! "kr_ctval_put") :=
  kr_ctval_put_meets_f2_of hk (Fresh.kr_fresh_meets_f2_closed hf hr)

end ConLecheX86.F2.Prove.Kept.CtPut
