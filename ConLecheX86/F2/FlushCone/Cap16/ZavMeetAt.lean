import ConLecheX86.F2.FlushCone.Cap16.ZavMeet
import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterAt
import ConLecheX86.F2.FlushCone.Cap16.ZeroInl
import ConLecheX86.F2.FlushCone.Cap16.ZeroCapPure
import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterFinal
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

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
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf AfterPre AfterFacts)

section

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

theorem afterFacts_zav_final
    (hsb : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      (W.scr S B s g).toNat = g.o.2.scrBase.toNat)
    (hF : ∀ (S B : BitVec 64) (s s' : St L2) (o : F11.O), F11.cells S B s o ⊢ F11.cells S B s' o)
    (hFront : ∀ (S B : BitVec 64) (s s' : St L2) (o : Front.O),
      Front.cells S B s o ⊢ Front.cells S B s' o)
    (hpt : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      RV.pt S B s g = g.o.2.promoTop.toNat)
    (hB : ConLecheX86.F2.Prove.Cap16.PartZavEnv.EnvAtPromoted M F11 Front Lw L W DF (RV := RV)
      (promote := promote) scan) :
    AfterFacts M F11 Front Lw L W DF (RV := RV) (promote := promote) scan :=
  afterFacts_zav M F11 Front Lw L W DF scan hsb hF hFront
    (fun S B d s' g' w gw aw h hinl =>
      ConLecheX86.F2.Prove.Cap16.ZeroInl.zavInl_of M F11 Front Lw L W DF scan S B d s' g' w gw aw hpt h hinl)
    (fun S B d s' g' w gw aw h =>
      ConLecheX86.F2.Prove.Cap16.ZeroCap.capPureM_after M F11 Front Lw L W DF hpt S B d s' g' w gw aw
        h.2.2.1)
    (fun S B d s' g' w gw aw h hdcl hlw =>
      zavAfter M F11 Front Lw L W DF scan hpt hB S B d s' g' w gw aw h hdcl hlw)

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfter
