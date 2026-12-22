import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterView
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

namespace ConLecheX86.F2.Prove.Cap16.ZeroAfter

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf)

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

/-- **The store after the zero step has the promoted store's node at every handle.** -/
theorem szOf_node? (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (hwf : s'.core.store.WF) (h : Handle) :
    (szOf M F11 Front Lw L S B d s' g' w).rs.store.node? h = s'.core.store.node? h :=
  ConLecheX86.Link.retop_node? hwf _ _ h

/-- **Piece (a2), proved.** -/
theorem zavHot : ZavHot M F11 Front Lw L W DF (RV := RV) (promote := promote) scan := by
  intro S B d s' g' w gw aw hpre
  have hp := hpre.2.2.1
  have hso : StoreImgOK2 w.st2 w.img2 := hpre.2.2.2.2.2.1
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hp.2.1
  have hst : s'.core.store = w.st2 := by subst hs; rfl
  have hn : ∀ h, (szOf M F11 Front Lw L S B d s' g' w).rs.store.node? h = w.st2.node? h := fun h => by
    rw [szOf_node? M F11 Front Lw L S B d s' g' w (by rw [hst]; exact hso.wf) h, hst]
  exact ⟨ConLecheX86.Prove.Env.Block.hotOK_congr hn hso.tapp, ConLecheX86.Prove.Env.Block.hotOK_congr hn hso.tlam,
    ConLecheX86.Prove.Env.Block.hotOK_congr hn hso.tpi⟩

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfter
