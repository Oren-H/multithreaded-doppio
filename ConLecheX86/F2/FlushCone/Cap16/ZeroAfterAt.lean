import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterHot
import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterArena
import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterTabs
import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterT
import ConLecheX86.F2.FlushCone.Cap16.PartZavEnv
import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterK2Pre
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

def ZavKeptMoreAt : Prop :=
  ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
    ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
    (∀ n : Handle, n < w.g.o.2.promoTop.toNat → w.st2.declOf n = w.s.core.store.declOf n) →
    (w.g.w.kept.bt.toNat < w.g.o.2.promoTop.toNat ∧ w.g.w.kept.bf.toNat < w.g.o.2.promoTop.toNat ∧
      ∀ nil : Handle, w.s.core.store.node? nil = some (.ls []) → nil < w.g.o.2.promoTop.toNat) →
    ConLecheX86.F2.Prove.View.WholeM.KeptMore M (fvW (szOf M F11 Front Lw L S B d s' g' w))
      (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept (szOf M F11 Front Lw L S B d s' g' w).rs

theorem pureW_after_at
    (ha : ZavArena M F11 Front Lw L W DF (RV := RV) (promote := promote) scan)
    (hh : ZavHot M F11 Front Lw L W DF (RV := RV) (promote := promote) scan)
    (hb : ZavT M F11 Front Lw L W DF (RV := RV) (promote := promote) scan)
    (hc : ZavEnv M F11 Front Lw L W DF (RV := RV) (promote := promote) scan)
    (hd : ZavTabs M F11 Front Lw L W DF (RV := RV) (promote := promote) scan)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64))
    (hpre : ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw)
    (he : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 (fvW (szOf M F11 Front Lw L S B d s' g' w))
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept
        (szOf M F11 Front Lw L S B d s' g' w).rs ∧
      (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
        ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept)) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B
      (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha S B d s' g' w gw aw hpre
  obtain ⟨h1, h2, h3, h4⟩ := hh S B d s' g' w gw aw hpre
  obtain ⟨b1, b2⟩ := hb S B d s' g' w gw aw hpre
  obtain ⟨c1, c2, c3⟩ := hc S B d s' g' w gw aw hpre
  obtain ⟨e1, e2⟩ := he
  have hVQ : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B w.s w.g ∧
      ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw w.s w.g.o.2 := hpre.2.2.1.2.2.2.2.2.2.1
  have hg : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2) w.st2.top :=
    congrArg Prod.snd hpre.2.2.1.2.1
  have hso : StoreImgOK2 w.st2 w.img2 := hpre.2.2.2.2.2.1
  have hst : s'.core.store = w.st2 := congrArg (fun p => p.1.core.store) hpre.2.2.1.2.1
  have hn : ∀ h, (szOf M F11 Front Lw L S B d s' g' w).rs.store.node? h = w.st2.node? h := fun h => by
    rw [szOf_node? M F11 Front Lw L S B d s' g' w (by rw [hst]; exact hso.wf) h, hst]
  have hfl : (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.fl ≤ (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.top := by
    obtain ⟨-, -, hT, -, -, hPP, -⟩ := hpre.2.2.1
    have hT' : ConLecheX86.F2.Prove.F9.FlushInst.TiledW (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Lw) w.s w.g := hT
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcap2, -⟩ := hPP
    have h1 : w.img2.fl ≤ w.st2.top := by rw [← hso.top]; exact hso.floor
    have h2 : w.st2.top ≤ w.g.o.2.promoLimit.toNat := Nat.le_trans hso.wf2.top_le (Nat.le_of_eq hcap2)
    have h3 : w.g.o.2.promoLimit.toNat = w.g.o.2.scrBase.toNat := hT'.pl_sb
    subst hg
    show w.img2.fl ≤ w.g.o.2.scrBase.toNat
    lia
  refine ⟨⟨⟨a1, a2, a3, a4, h1, h2, h3, h4, hfl, fun h v hv hl => hso.tie h v ((hn h).symm.trans hv) hl⟩, b1, c1, c2, e1⟩, fun hA => ⟨a5 hA, b2 hA, c3 hA, e2 hA⟩, ?_, ?_,
    hd S B d s' g' w gw aw hpre,
    opened_after M F11 Front Lw L W DF scan hpre⟩
  · subst hg; exact hVQ.1.2.2.1
  · subst hg; exact hVQ.1.2.2.2.1

theorem zavAfter_at
    (hB : ConLecheX86.F2.Prove.Cap16.PartZavEnv.EnvAtPromoted M F11 Front Lw L W DF (RV := RV) (promote := promote)
      scan)
    (hk2 : ZavKeptMoreAt M F11 Front Lw L W DF (RV := RV) (promote := promote) scan)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64))
    (hpre : ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw)
    (hdcl : ∀ n : Handle, n < w.g.o.2.promoTop.toNat → w.st2.declOf n = w.s.core.store.declOf n)
    (hlw : w.g.w.kept.bt.toNat < w.g.o.2.promoTop.toNat ∧ w.g.w.kept.bf.toNat < w.g.o.2.promoTop.toNat ∧
      ∀ nil : Handle, w.s.core.store.node? nil = some (.ls []) → nil < w.g.o.2.promoTop.toNat) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B
      (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw) :=
  pureW_after_at M F11 Front Lw L W DF scan
    (ConLecheX86.F2.Prove.Cap16.ZeroAfterArena.zavArena M F11 Front Lw L W DF scan)
    (zavHot M F11 Front Lw L W DF scan (fun _ _ h => h.sb_room))
    (ConLecheX86.F2.Prove.Cap16.ZeroAfterT.zavT M F11 Front Lw L W DF scan)
    (ConLecheX86.F2.Prove.Cap16.PartZavEnv.zavEnv M F11 Front Lw L W DF scan hB)
    (ConLecheX86.F2.Prove.Cap16.ZeroAfterTabs.zavTabs M F11 Front Lw L W DF scan)
    S B d s' g' w gw aw hpre
    ⟨⟨zavKeptOK M F11 Front Lw L W DF scan S B d s' g' w gw aw hpre, hk2 S B d s' g' w gw aw hpre hdcl hlw⟩,
      zavKeptAcc M F11 Front Lw L W DF scan S B d s' g' w gw aw hpre⟩

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfter
