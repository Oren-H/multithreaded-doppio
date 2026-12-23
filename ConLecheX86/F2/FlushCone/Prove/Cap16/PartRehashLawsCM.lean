import ConLecheX86.F2.FlushCone.Cap16.PromoteBvarCM
import ConLecheX86.F2.Prove.F9.FlushInstTheM
import ConLecheX86.F2.Flush.RehashStmt
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.TiledEnd2
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Flush.Rehash (RehashView2 ZeroOK2)
open ConLecheX86.Prove.Cap16 (PromoTopCell)

namespace ConLecheX86.F2.Prove.Cap16.RehashLawsCM

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

/-- `RehashView2.ok` at this instance. -/
theorem ok_CM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw))
    (_hT : (theFlushCM M F11 Front Lw L DF).Tiled s g) (hinv : (ICM M F11 Front Lw L).Inv s g) :
    GenImgsOK2 ((bvarViewCM M F11 Front Lw L).store s) g.w.img g.w.tv.gen :=
  ⟨hinv.1.1, hinv.1.2.1.2.1, hinv.1.2.1.2.2⟩

/-- `RehashView2.pt_le` at this instance, from the promotion top's bound by the store's top (`hpt`, see the
header). -/
theorem pt_le_CM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw))
    (hinv : (ICM M F11 Front Lw L).Inv s g) (hpt : g.o.2.promoTop.toNat ≤ s.core.store.top) :
    g.o.2.promoTop.toNat ≤ g.w.img.top := by
  have hok : StoreImgOK2 s.core.store g.w.img := hinv.1.1
  rw [hok.top]
  exact hpt

theorem tiled_CM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw))
    (hT : (theFlushCM M F11 Front Lw L DF).Tiled s g) (hinv : (ICM M F11 Front Lw L).Inv s g)
    (hpt : g.o.2.promoTop.toNat ≤ s.core.store.top) (hpads : PadsZero2 s.core.store g.w.img.us) :
    TiledTo2 ((bvarViewCM M F11 Front Lw L).store s) g.w.img.us g.o.2.promoTop.toNat := by
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  have hok : StoreImgOK2 s.core.store g.w.img := hinv.1.1
  exact TiledTo2.of_split hok.wf2 hT'.tiled hpads hpt

/-- `RehashView2.pt_scr` at this instance. -/
theorem pt_scr_CM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw))
    (hT : (theFlushCM M F11 Front Lw L DF).Tiled s g) (_hinv : (ICM M F11 Front Lw L).Inv s g) :
    g.o.2.promoTop.toNat ≤ ((bvarViewCM M F11 Front Lw L).scr S B s g).toNat := by
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  exact hT'.pt_sb

/-- **A left factor is dropped from an entry's memory**. -/
theorem sat_drop_left {P Q R : SepProp} {m : Mem 64} (h : m ⊨ (P ∗ Q) ∗ R) : m ⊨ Q ∗ (P ∗ R) :=
  Satisfies.mono (Entails.of_eq (by ac_rfl)) h

/-- A pure fact at the head of an entry's memory. -/
theorem sat_pure_first {φ : Prop} {P : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ P) : φ := by
  obtain ⟨_, hp, -⟩ := h
  rw [pure_sepConj] at hp
  exact (show φ ∧ _ from hp).1

theorem pt_pos_CM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw))
    (hT : (theFlushCM M F11 Front Lw L DF).Tiled s g) : 2 ≤ g.o.2.promoTop.toNat := by
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  exact TilesS2.le hT'.tiled

theorem acc_of_CM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) (m : Mem 64) (F : SepProp)
    (hacc : (ICM M F11 Front Lw L).Acc S B)
    (h : m ⊨ (bvarViewCM M F11 Front Lw L).VR S B s g ∗ F) :
    StoreAcc2 B S g.w.img ∧ GenAcc g.w.tv.gen := by
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g :=
    sat_pure_first (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left h))))))))))
  have hW := hP.2.1 hacc
  exact ⟨hW.1, hW.2.1.2⟩

/-- **`RehashView2.zero_of` at this instance**: `PureW`'s fifth conjunct `TabsZeroOK2`, field for field
`ZeroOK2`. -/
theorem zero_of_CM (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) (m : Mem 64) (F : SepProp)
    (h : m ⊨ (bvarViewCM M F11 Front Lw L).VR S B s g ∗ F) :
    ZeroOK2 g.w.img g.w.tv.gen := by
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g :=
    sat_pure_first (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left h))))))))))
  have hz := hP.2.2.2.2
  exact ⟨hz.lg_app, hz.lg_lam, hz.lg_pi, hz.lg_gen, hz.al_app, hz.al_lam, hz.al_pi, hz.al_gen,
    hz.wrap_app, hz.wrap_lam, hz.wrap_pi, hz.wrap_gen⟩

def rvCM (VT : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → SepProp)
    (v_tab : ∀ S B s g, (bvarViewCM M F11 Front Lw L).VR S B s g =
      (StoreCells2 B S g.w.img ∗ GenCells S g.w.tv.gen ∗ PromoTopCell S g.o.2.promoTop.toNat ∗ VT S B s g))
    (hpt : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g → g.o.2.promoTop.toNat ≤ s.core.store.top)
    (hpads : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g → PadsZero2 s.core.store g.w.img.us) :
    RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L) where
  img _ _ _ g := g.w.img
  gen _ _ _ g := g.w.tv.gen
  pt _ _ _ g := g.o.2.promoTop.toNat
  VT := VT
  v_tab := v_tab
  ok := ok_CM M F11 Front Lw L DF
  tiled S B s g hT hinv := tiled_CM M F11 Front Lw L DF S B s g hT hinv (hpt s g hT hinv) (hpads s g hT hinv)
  pt_le S B s g hT hinv := pt_le_CM M F11 Front Lw L S B s g hinv (hpt s g hT hinv)
  pt_scr := pt_scr_CM M F11 Front Lw L DF
  pt_pos := pt_pos_CM M F11 Front Lw L DF
  acc_of := acc_of_CM M F11 Front Lw L
  zero_of := zero_of_CM M F11 Front Lw L

/-- `RehashView2.tiled` at this instance from the tiling's pads below the promotion top and the edge below it. -/
theorem tiled_CM_ok (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw))
    (hT : (theFlushCM M F11 Front Lw L DF).Tiled s g) (hinv : (ICM M F11 Front Lw L).Inv s g)
    (hpt : g.o.2.promoTop.toNat ≤ s.core.store.top)
    (hedge : EdgeZAt s.core.store g.w.img.us g.o.2.promoTop.toNat) :
    TiledTo2 ((bvarViewCM M F11 Front Lw L).store s) g.w.img.us g.o.2.promoTop.toNat := by
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  have hok : StoreImgOK2 s.core.store g.w.img := hinv.1.1
  exact TiledTo2.of_padsBelow hok.wf2 hT'.tiled hT'.pt_pads hedge

def rvCM_ok (VT : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → SepProp)
    (v_tab : ∀ S B s g, (bvarViewCM M F11 Front Lw L).VR S B s g =
      (StoreCells2 B S g.w.img ∗ GenCells S g.w.tv.gen ∗ PromoTopCell S g.o.2.promoTop.toNat ∗ VT S B s g))
    (hpt : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g → g.o.2.promoTop.toNat ≤ s.core.store.top)
    (hedge : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g → EdgeZAt s.core.store g.w.img.us g.o.2.promoTop.toNat) :
    RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L) where
  img _ _ _ g := g.w.img
  gen _ _ _ g := g.w.tv.gen
  pt _ _ _ g := g.o.2.promoTop.toNat
  VT := VT
  v_tab := v_tab
  ok := ok_CM M F11 Front Lw L DF
  tiled S B s g hT hinv := tiled_CM_ok M F11 Front Lw L DF S B s g hT hinv (hpt s g hT hinv) (hedge s g hT hinv)
  pt_le S B s g hT hinv := pt_le_CM M F11 Front Lw L S B s g hinv (hpt s g hT hinv)
  pt_scr := pt_scr_CM M F11 Front Lw L DF
  pt_pos := pt_pos_CM M F11 Front Lw L DF
  acc_of := acc_of_CM M F11 Front Lw L
  zero_of := zero_of_CM M F11 Front Lw L

end

end ConLecheX86.F2.Prove.Cap16.RehashLawsCM
