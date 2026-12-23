import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterView
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)

namespace ConLecheX86.F2.Prove.Cap16.ZeroAfterTabs

open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (gzOf)

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}

/-- **The rehash view's image is the layout's on the three hot tables** (the one link `M3Pure` does not give). -/
def RVTabs (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W) : Prop :=
  ∀ S B s (g : DG (theOuterCM F11 Front M Lw)),
    (RV.img S B s g).tapp = g.w.img.tapp ∧ (RV.img S B s g).tlam = g.w.img.tlam ∧
      (RV.img S B s g).tpi = g.w.img.tpi

/-- **Piece (d)**: `TabsZeroOK2` at the image after the zero step, with the promotion's T_GEN. -/
theorem tabsZero_after (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (hRV : RVTabs M F11 Front Lw L W DF RV)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64))
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    TabsZeroOK2 (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img
      (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.tv.gen := by
  obtain ⟨-, hafter, -, -, hM2, hPP, hVQ⟩ := hp
  have hg' : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2) w.st2.top :=
    congrArg Prod.snd hafter
  subst hg'
  obtain ⟨⟨-, -, -, -, hTZ⟩, -⟩ := hVQ
  obtain ⟨hTC, -⟩ := hM2
  obtain ⟨-, -, -, -, -, hok, -, -, -, -, -, -, hab, hlb, hpb, hal, hll, hpl, -⟩ := hPP
  have hgen : GenOKx w.st2 w.vi2.gen := by
    obtain ⟨⟨⟨-, hg, -⟩, -⟩, -⟩ := hok
    exact hg
  obtain ⟨hRa, hRl, hRp⟩ := hRV S B w.s w.g
  refine TabsZeroOK2.of_geom_gen hTZ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hgen.lg_ge3 hgen.al8 hgen.nowrap
  · exact hab.trans (hTC.base_app.1.trans (congrArg HotImg.base hRa))
  · exact hal.trans (hTC.base_app.2.trans (congrArg HotImg.lg hRa))
  · exact hlb.trans (hTC.base_lam.1.trans (congrArg HotImg.base hRl))
  · exact hll.trans (hTC.base_lam.2.trans (congrArg HotImg.lg hRl))
  · exact hpb.trans (hTC.base_pi.1.trans (congrArg HotImg.base hRp))
  · exact hpl.trans (hTC.base_pi.2.trans (congrArg HotImg.lg hRp))

theorem zavTabs (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    ConLecheX86.F2.Prove.Cap16.ZeroAfter.ZavTabs M F11 Front Lw L W DF (RV := RV) (promote := promote) scan :=
  fun S B d s' g' w gw aw hpre =>
    tabsZero_after M F11 Front Lw L W DF scan hpre.1 S B d s' g' w gw aw hpre.2.2.1

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfterTabs
