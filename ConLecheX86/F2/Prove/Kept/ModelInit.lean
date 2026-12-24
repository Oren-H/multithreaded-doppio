import ConLecheX86.Prove.Kept.ModelGrow
import ConLecheX86.M3k.Caches
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Kept.ModelInit

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept
open_if_ns ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept

/-! ## A zero word is "no entry" -/

/-! ## The three tables at the entry -/

/-! ## The base case -/

theorem KRel.of_empty {L2 : Lim2} {σ : RState} {us : List (BitVec 32)} {t1m t2m : SideImg} {t : XImg}
    {p : PairImg} {h : PairHome.HImg} (ht12 : T12Rel L2 σ us t1m t2m) (hx : σ.xrec = {}) (hx2 : σ.xrec2 = {}) (hm2 : t.m2 = ∅) (hoff : t.off2 = σ.x2Off)
    (hxok : XOK t) (hxinv : XInv t) (hxz : ∀ i, i < t.n → t.slot i = 0#64)
    (hxlg : t.lg = σ.xLog) (hxlim : t.limit = 2 ^ σ.xLog / 2) (hxcount : t.count = 0)
    (hxtop : t.top = 1) (hxrlim : t.rlim = σ.xRecLim)
    (hp : σ.pair = {}) (hpok : PairOK p) (hrel : PairHome.HRel h σ.second) (hnum : h.num = σ.pnum) (hat : σ.pair2At ≤ σ.pnum)
    (hplg : p.lg = σ.pairLog) (hpz : ∀ j, j < 4 * p.n → p.word j = 0#64) :
    KRel L2 σ us t1m t2m t p h where
  t12 := ht12
  x := ConLecheX86.Prove.Kept.XRel.of_empty hx hx2 hm2 hoff hxok hxinv hxz hxlg hxlim hxcount hxtop hxrlim
  pair := ConLecheX86.Prove.Kept.PairRel.of_empty hp hpok hrel hnum hat hplg hpz

end ConLecheX86.F2.Prove.Kept
