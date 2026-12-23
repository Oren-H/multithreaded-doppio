import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterAt
import ConLecheX86.F2.FlushCone.Cap16.ZeroKeptMore
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.ZeroAfter

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf zsOf zeroKeptOf)

section

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

/-- **The view after the zero step, in `hpureW`'s shape, every piece proved.** -/
theorem zavAfter
    (hpt : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      RV.pt S B s g = g.o.2.promoTop.toNat)
    (hB : ConLecheX86.F2.Prove.Cap16.PartZavEnv.EnvAtPromoted M F11 Front Lw L W DF (RV := RV) (promote := promote)
      scan)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64))
    (hpre : ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw)
    (hdcl : ∀ n : Handle, n < w.g.o.2.promoTop.toNat → w.st2.declOf n = w.s.core.store.declOf n)
    (hlw : w.g.w.kept.bt.toNat < w.g.o.2.promoTop.toNat ∧ w.g.w.kept.bf.toNat < w.g.o.2.promoTop.toNat ∧
      ∀ nil : Handle, w.s.core.store.node? nil = some (.ls []) → nil < w.g.o.2.promoTop.toNat) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B
      (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw) :=
  zavAfter_at M F11 Front Lw L W DF scan hB
    (ConLecheX86.F2.Prove.Cap16.ZeroKept.zavKeptMore_at M F11 Front Lw L W DF scan hpt)
    S B d s' g' w gw aw hpre hdcl hlw

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfter
