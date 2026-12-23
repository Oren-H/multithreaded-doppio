import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterK2Pre
import ConLecheX86.F2.FlushCone.Cap16.ZeroRecordJ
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
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf zsOf zeroKeptOf AfterPre AfterFacts)

section

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

theorem afterFacts_zav
    (hsb : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      (W.scr S B s g).toNat = g.o.2.scrBase.toNat)
    (hF : ∀ (S B : BitVec 64) (s s' : St L2) (o : F11.O), F11.cells S B s o ⊢ F11.cells S B s' o)
    (hFront : ∀ (S B : BitVec 64) (s s' : St L2) (o : Front.O),
      Front.cells S B s o ⊢ Front.cells S B s' o)
    (hInl : ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      AfterPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
      ConLecheX86.Link.InlineOK w.s.core.store w.s.inl.1 w.s.inl.2 →
      ConLecheX86.Link.InlineOK (szOf M F11 Front Lw L S B d s' g' w).rs.store
        (szOf M F11 Front Lw L S B d s' g' w).inl.1 (szOf M F11 Front Lw L S B d s' g' w).inl.2)
    (hcapM : ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      AfterPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
      ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw (szOf M F11 Front Lw L S B d s' g' w)
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).o.2)
    (hzav : ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      AfterPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
      (∀ n : Handle, n < w.g.o.2.promoTop.toNat → w.st2.declOf n = w.s.core.store.declOf n) →
      (w.g.w.kept.bt.toNat < w.g.o.2.promoTop.toNat ∧ w.g.w.kept.bf.toNat < w.g.o.2.promoTop.toNat ∧
        ∀ nil : Handle, w.s.core.store.node? nil = some (.ls []) → nil < w.g.o.2.promoTop.toNat) →
      ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B
        (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw)) :
    AfterFacts M F11 Front Lw L W DF (RV := RV) (promote := promote) scan :=
  ConLecheX86.F2.Prove.Cap16.PartZeroCM.afterFacts_of M F11 Front Lw L W DF scan RV hsb hF hFront hInl
    (fun S B d s' g' w _ _ h => pst_after M F11 Front Lw L W DF scan S B d s' g' w h.2.2.1)
    (fun S B d s' g' w _ _ h => pins_after M F11 Front Lw L W DF scan S B d s' g' w h.2.2.1)
    hcapM hzav

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfter
