import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterView
import ConLecheX86.F2.Store.BehindKeep
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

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

/-- **The scratch tier has two units at least**: a field of the tiling fact to be (`sb_room`), here a named premise. The two
words never change after `cap_tiers`, and the parse leaves more than 300 million units above the scratch base. -/
def SbRoom : Prop := ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
  ConLecheX86.F2.Prove.F9.FlushInst.TiledW (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Lw) s g →
    g.o.2.scrBase.toNat + 2 ≤ g.o.2.arenaEnd.toNat

/-- **Piece (a2), proved.** The zero step puts the top on the scratch base; what stands behind the last promoted node is the
unit at the promoted store's top, 0 by the promotion's post (clause (5)), or, with a full zone, the scratch base itself. -/
theorem zavHot (hroom : SbRoom M F11 Front Lw) :
    ZavHot M F11 Front Lw L W DF (RV := RV) (promote := promote) scan := by
  intro S B d s' g' w gw aw hpre
  have hWS := hpre.2.1
  have hp := hpre.2.2.1
  have hcap : w.s.core.store.cap = w.g.o.2.arenaEnd.toNat := hpre.2.2.2.2.1
  have hso : StoreImgOK2 w.st2 w.img2 := hpre.2.2.2.2.2.1
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hp.2.1
  have hst : s'.core.store = w.st2 := by subst hs; rfl
  have hn : ∀ h, (szOf M F11 Front Lw L S B d s' g' w).rs.store.node? h = w.st2.node? h := fun h => by
    rw [szOf_node? M F11 Front Lw L S B d s' g' w (by rw [hst]; exact hso.wf) h, hst]
  refine ⟨hso.tapp.congr hn, hso.tlam.congr hn, hso.tpi.congr hn, ?_⟩
  obtain ⟨-, hafter, hT, -, hM2, hPP, -⟩ := hp
  have hg : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2) w.st2.top :=
    congrArg Prod.snd hafter
  subst hs
  subst hg
  have hT' : ConLecheX86.F2.Prove.F9.FlushInst.TiledW (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Lw) w.s w.g :=
    hT
  have hsbroom := hroom w.s w.g hT'
  obtain ⟨-, -, -, -, -, -, -, -, harena, -, -, -, -, -, -, -, -, -, -, -, htoppl, -, -, hcap2, -, -, -, -, h5, -⟩ := hPP
  obtain ⟨-, -, harena', -, -, -⟩ := hM2
  have hl2 : w.img2.us.length = w.g.o.2.promoLimit.toNat := harena.len.trans hcap2
  have hl' : w.img'.us.length = w.g.o.2.arenaEnd.toNat := by
    rw [harena'.len]
    show (W.store w.s).cap = _
    rw [hWS w.s]
    exact hcap
  have hplsb : w.g.o.2.promoLimit.toNat = w.g.o.2.scrBase.toNat := hT'.pl_sb
  have hlen : (w.img2.us ++ w.img'.us.drop w.g.o.2.promoLimit.toNat).length = w.g.o.2.arenaEnd.toNat := by
    rw [List.length_append, List.length_drop, hl2, hl']
    omega
  have hag : ∀ j, j < w.img2.us.length →
      (w.img2.us ++ w.img'.us.drop w.g.o.2.promoLimit.toNat).getD j 0 = w.img2.us.getD j 0 := fun j hj => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  have htop2 : w.st2.top ≤ w.img2.us.length := by rw [harena.len]; exact hso.wf2.top_le
  show BehindOK _ (w.img2.us ++ w.img'.us.drop w.g.o.2.promoLimit.toNat)
  refine BehindOK.raise hso.wf2 hso.behind hn (by rw [hlen, hl2]; omega)
    (fun j hj => hag j (Nat.lt_of_lt_of_le hj htop2)) (fun hlt => ?_)
  have hlt' : w.st2.top < w.g.o.2.scrBase.toNat := hlt
  have hz : w.img2.us.getD w.st2.top 0 = 0 := h5.1 (by show w.st2.top < w.g.o.2.promoLimit.toNat; omega)
  refine ⟨by rw [hag _ (by omega)]; exact hz, by rw [hlen]; omega, fun _ hl1 => ?_⟩
  have hl1' : w.st2.top + 1 < w.g.o.2.scrBase.toNat := hl1
  rw [hag _ (by omega), h5.2 (by show w.st2.top + 1 < w.g.o.2.promoLimit.toNat; omega)]
  rfl

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfter
