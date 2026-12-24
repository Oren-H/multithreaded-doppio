import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.TypePutJ
import ConLecheX86.F2.Prove.Kept.PmPutMeets
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.All

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept

theorem FreshUse.freshNext : FreshUse.FreshNext := fun x _ _ _ hx hb hs => Fresh.fresh_next (x := x) hx hb hs

variable [XHost]

end ConLecheX86.F2.Prove.Kept
