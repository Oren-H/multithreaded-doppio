import ConLecheX86.F2.Compose.Values.OuterProdM
import ConLecheX86.F2.Compose.Values.F9PinsCompM
import ConLecheX86.F2.Compose.Values.PinsCIGeo
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.PinsVIGeo

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG)

namespace ConLecheX86.F2.Compose.Values.PinsVIProdM

variable [X86WP.XHost] {L2 : Lim2} (P Q : Outer L2) (area : DG P → BitVec 64)

/-- The area read through the first component. -/
abbrev areaFst (g : DG (ConLecheX86.F2.Compose.OuterAll.prod P Q)) : BitVec 64 :=
  area (ConLecheX86.F2.Compose.Values.OuterProdM.dgFst g)

end ConLecheX86.F2.Compose.Values.PinsVIProdM

namespace ConLecheX86.F2.Compose.Values.PinsVIProdM

open ConLecheX86.F2.Prove.F9.IfaceWhole (IfaceWholeLaws IfaceWholeLawsR GrowsW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

variable [X86WP.XHost]

section Reach

variable {L2 : Lim2} (M : LMap) (P Q : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (i0 : ConLecheX86.Prove.Store.StoreTImg) (W : BitVec 64)
  (area : DG P → BitVec 64)

/-- The product's `Grows` keeps it, because the first component's does (`growsW_fst`). -/
theorem areaFst_keep
    (hk : ∀ σ g σ' g',
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M P L i0).Grows σ g σ' g' →
      area (show DG P from g) = area (show DG P from g')) :
    ∀ σ g σ' g',
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M (ConLecheX86.F2.Compose.OuterAll.prod P Q) L i0).Grows
        σ g σ' g' →
      areaFst P Q area (show DG (ConLecheX86.F2.Compose.OuterAll.prod P Q) from g) =
        areaFst P Q area (show DG (ConLecheX86.F2.Compose.OuterAll.prod P Q) from g') := by
  intro σ g σ' g' hg
  change GrowsW (ConLecheX86.F2.Compose.OuterAll.prod P Q) σ g σ' g' at hg
  exact hk σ (ConLecheX86.F2.Compose.Values.OuterProdM.dgFst g) σ'
    (ConLecheX86.F2.Compose.Values.OuterProdM.dgFst g') (ConLecheX86.F2.Compose.Values.OuterProdM.growsW_fst hg)

end Reach

end ConLecheX86.F2.Compose.Values.PinsVIProdM

namespace ConLecheX86.F2.Compose.Values.PinsVIProdM.C16

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Values.OuterProdM (dgFst vw_prod growsW_prod vheld_fst)

variable [X86WP.XHost]

section Reach

variable {L2 : Lim2} (M : LMap) (P Q : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (i0 : StoreTImg) (W : BitVec 64)
  (area : DG P → BitVec 64)

theorem pinsVI_prod
    (hk : ∀ σ g σ' g',
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M P L i0).Grows σ g σ' g' →
      area (show DG P from g) = area (show DG P from g'))
    (hQp : ConLecheX86.F2.Compose.OuterAll.KeepAcross Q ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.PinStepR)
    (hQs : ConLecheX86.F2.Compose.OuterAll.KeepAcross Q ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (hV : ConLecheX86.F2.Prove.F9.PinsC.C16.PinsVIR
      (ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.AAM M P L area i0 W hk)
      (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0) W) :
    ConLecheX86.F2.Prove.F9.PinsC.C16.PinsVIR
      (ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.AAM M (ConLecheX86.F2.Compose.OuterAll.prod P Q) L
        (ConLecheX86.F2.Compose.Values.PinsVIProdM.areaFst P Q area) i0 W
        (ConLecheX86.F2.Compose.Values.PinsVIProdM.areaFst_keep M P Q L i0 area hk))
      (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0) W where
  pv := by
    intro S B σ g lo k hlo hv
    change DG (ConLecheX86.F2.Compose.OuterAll.prod P Q) at g
    change St L2 at σ
    obtain ⟨x, F, hV1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hcl⟩ :=
      hV.pv S B σ (dgFst g) lo k hlo (vheld_fst hv)
    refine ⟨x, F ∗ Q.cells S B σ g.o.2, ?_, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
    · show ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (ConLecheX86.F2.Compose.OuterAll.prod P Q) M S B σ g ⊢
        ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells S B x ∗ (F ∗ Q.cells S B σ g.o.2)
      have ha : (ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells S B x ∗ (F ∗ Q.cells S B σ g.o.2)) =
          ((ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells S B x ∗ F) ∗ Q.cells S B σ g.o.2) := by ac_rfl
      rw [ha, vw_prod P Q M S B σ g]
      exact sepConj_mono hV1 (entails_refl _)
    · intro st' w' ps' recs' pb' g' r hm hok hgr hkeep hfr hwg hpz
      obtain ⟨gA', hc, hgw, hfv, hloA⟩ := hcl st' w' ps' recs' pb' g' r hm hok hgr hkeep hfr hwg hpz
      have hbuf : ps'.buf = σ.pst.buf := h3 ▸ ConLecheX86.Link.pnVariant_bufF2 hm
      have hR : ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.PinStepR σ
          (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') := ⟨hgw.1, hbuf, rfl, rfl, rfl, rfl⟩
      obtain ⟨o2', hq2, hc2⟩ := hQp S B σ (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') g.o.2 hR
      refine ⟨⟨gA'.w, gA'.lim, gA'.phi, (gA'.o, o2')⟩, ?_, growsW_prod hgw hq2, hfv, hloA⟩
      show (ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells S B
          (ConLecheX86.F2.Prove.F9.PinsC.C16.pvAfter x st' w' ps' recs' pb' g') ∗ (F ∗ Q.cells S B σ g.o.2)) ⊢
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (ConLecheX86.F2.Compose.OuterAll.prod P Q) M S B
          (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') ⟨gA'.w, gA'.lim, gA'.phi, (gA'.o, o2')⟩
      have ha : (ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells S B
            (ConLecheX86.F2.Prove.F9.PinsC.C16.pvAfter x st' w' ps' recs' pb' g') ∗ (F ∗ Q.cells S B σ g.o.2)) =
          ((ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells S B
            (ConLecheX86.F2.Prove.F9.PinsC.C16.pvAfter x st' w' ps' recs' pb' g') ∗ F) ∗ Q.cells S B σ g.o.2) := by
        ac_rfl
      rw [ha, vw_prod P Q M S B (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps')
        ⟨gA'.w, gA'.lim, gA'.phi, (gA'.o, o2')⟩]
      exact sepConj_mono hc hc2
  splitR := by
    intro S B σ g lo hlo hv
    change DG (ConLecheX86.F2.Compose.OuterAll.prod P Q) at g
    change St L2 at σ
    obtain ⟨x, recs, F, hV1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hchk, hmk⟩ :=
      hV.splitR S B σ (dgFst g) lo hlo (vheld_fst hv)
    refine ⟨x, recs, F ∗ Q.cells S B σ g.o.2, ?_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_⟩
    · show ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (ConLecheX86.F2.Compose.OuterAll.prod P Q) M S B σ g ⊢
        ConLecheX86.F2.Prove.F9.PinsC.QCells x ∗ (W ↦₆₄* recs) ∗ (F ∗ Q.cells S B σ g.o.2)
      have ha : (ConLecheX86.F2.Prove.F9.PinsC.QCells x ∗ (W ↦₆₄* recs) ∗ (F ∗ Q.cells S B σ g.o.2)) =
          ((ConLecheX86.F2.Prove.F9.PinsC.QCells x ∗ (W ↦₆₄* recs) ∗ F) ∗ Q.cells S B σ g.o.2) := by ac_rfl
      rw [ha, vw_prod P Q M S B σ g]
      exact sepConj_mono hV1 (entails_refl _)
    · intro x' hc hq
      obtain ⟨g', h1, h2', h3', h4'⟩ := hchk x' hc hq
      refine ⟨⟨g'.w, g'.lim, g'.phi, (g'.o, g.o.2)⟩, ?_,
        growsW_prod h2' (Q.grows_refl σ g.o.2), h3', h4'⟩
      show (ConLecheX86.F2.Prove.F9.PinsC.QCells x' ∗ (W ↦₆₄* recs) ∗ (F ∗ Q.cells S B σ g.o.2)) ⊢
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (ConLecheX86.F2.Compose.OuterAll.prod P Q) M S B σ
          ⟨g'.w, g'.lim, g'.phi, (g'.o, g.o.2)⟩
      have ha : (ConLecheX86.F2.Prove.F9.PinsC.QCells x' ∗ (W ↦₆₄* recs) ∗ (F ∗ Q.cells S B σ g.o.2)) =
          ((ConLecheX86.F2.Prove.F9.PinsC.QCells x' ∗ (W ↦₆₄* recs) ∗ F) ∗ Q.cells S B σ g.o.2) := by ac_rfl
      rw [ha, vw_prod P Q M S B σ ⟨g'.w, g'.lim, g'.phi, (g'.o, g.o.2)⟩]
      exact sepConj_mono h1 (entails_refl _)
    · intro x' hm hq
      obtain ⟨g', h1, h2', h3', h4'⟩ := hmk x' hm hq
      obtain ⟨o2', hq2, hc2⟩ := hQs S B σ (ConLecheX86.F2.Compose.Values.PinsCIGeo.withStW σ x'.st) g.o.2
        ⟨h2'.1, rfl, rfl, rfl⟩
      refine ⟨⟨g'.w, g'.lim, g'.phi, (g'.o, o2')⟩, ?_, growsW_prod h2' hq2, h3', h4'⟩
      show (ConLecheX86.F2.Prove.F9.PinsC.QCells x' ∗ (W ↦₆₄* recs) ∗ (F ∗ Q.cells S B σ g.o.2)) ⊢
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (ConLecheX86.F2.Compose.OuterAll.prod P Q) M S B
          (ConLecheX86.F2.Compose.Values.PinsCIGeo.withStW σ x'.st) ⟨g'.w, g'.lim, g'.phi, (g'.o, o2')⟩
      have ha : (ConLecheX86.F2.Prove.F9.PinsC.QCells x' ∗ (W ↦₆₄* recs) ∗ (F ∗ Q.cells S B σ g.o.2)) =
          ((ConLecheX86.F2.Prove.F9.PinsC.QCells x' ∗ (W ↦₆₄* recs) ∗ F) ∗ Q.cells S B σ g.o.2) := by ac_rfl
      rw [ha, vw_prod P Q M S B (ConLecheX86.F2.Compose.Values.PinsCIGeo.withStW σ x'.st)
        ⟨g'.w, g'.lim, g'.phi, (g'.o, o2')⟩]
      exact sepConj_mono h1 hc2

end Reach

end ConLecheX86.F2.Compose.Values.PinsVIProdM.C16
