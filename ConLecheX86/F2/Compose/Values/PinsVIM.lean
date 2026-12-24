import ConLecheX86.F2.Compose.Values.PinsCIGeoM
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.PinsVIGeo
import ConLecheX86.F2.Compose.Values.F9PinsCompM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St)
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterAll.C16 (theOuter)
open ConLecheX86.F2.Compose.OuterPins.C16 (PinsPure PinsMem)

namespace ConLecheX86.F2.Compose.Values.PinsVIM.C16

variable [XHost]

theorem pvAcc_ofC16 {L2 : Lim2} {M : LMap} {Lw : Nat} (hM : M.Is Lw) (F11 Front : Outer L2) {S B : BitVec 64}
    {σ : St L2} {g : DG (theOuter F11 Front)} (k : Nat)
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g)
    (hPP : PinsPure σ g.o.1) (hA : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) :
    ConLecheX86.F2.Prove.F9.PinsC.C16.PVAcc S B
      (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front σ g k) := by
  have hW : ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w := hP.2.1 hA
  have hS : WrOK S 4096 := hA.1.2.1
  have hsm : ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ M.endB := hM.small_le_endB
  have hsmv : ConLecheX86.F2.Model.Layout.W_SMALL_MIN = 14159970304 := rfl
  rw [hsmv] at hsm
  obtain ⟨-, -, -, -, -, -, -, hp, hW8, hsb, hcls, htabs⟩ := hPP
  refine ⟨hp, fun j hj => hW8 j (by omega), hW8.sub 2097152 4194304 (by omega),
    ⟨hW.1, hW.2.1.2, hW.2.1.1⟩, ⟨?_, htabs⟩⟩
  exact ⟨RdOK.of_wr (hS.sub 840 8 (by omega)), hW8.sub 16384 (4 * 4096) (by omega),
    hW8.sub 32768 (8 * 131072) (by omega), hS.sub 864 16 (by omega),
    RdOK.of_wr (hS.sub 1616 8 (by omega)), hsb, hcls, RdOK.of_wr (hS.sub 704 8 (by omega))⟩

section View

variable {L2 : Lim2} (M : LMap) (F11 Front : Outer L2)

def kNoLitM (S : BitVec 64) (k : KeptW) : SepProp :=
  ConLecheX86.Prove.Kept.XCells S k.x ∗ ConLecheX86.Prove.Kept.PairCells S k.p ∗
    ConLecheX86.Prove.Kept.LGCells S k.l ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM
      ConLecheX86.Prove.View.oRuleS k.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM
      ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ k.lbvI.cells S ∗
    T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S k

/-- **The kept tables' cells are the literal word and the rest**, over the map. -/
theorem keptCellsWM_lit (S B : BitVec 64) (k : KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k = (LitCell S k.lr ∗ kNoLitM M S k) := by
  simp only [ConLecheX86.F2.Prove.View.WholeM.keptCellsW, kNoLitM]
  ac_rfl

/-- **The pins area as an area parameter**: the reading of the ghost. -/
abbrev areaPins (g : DG (theOuter F11 Front)) : BitVec 64 := g.o.1.W

/-- `pn_variant`'s frame over the map: the map's kept cells without the literal word and the pure part. -/
def frVM (S B : BitVec 64) (σ : St L2) (g : DG (theOuter F11 Front)) : SepProp :=
  ConLecheX86.Prove.Env.EnvCells S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    kNoLitM M S g.w.kept ∗ ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
    ⌜PinsPure σ g.o.1⌝ ∗
    (F11.cells S B σ g.o.2.1 ∗ Front.cells S B σ g.o.2.2) ∗
    ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g⌝

/-- The view over the map held: the pins part's pure facts hold. -/
theorem pinsPure_of_heldM {S B : BitVec 64} {σ : St L2} {g : DG (theOuter F11 Front)}
    (hv : ∃ h, (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuter F11 Front) M S B σ g).holds h) :
    PinsPure σ g.o.1 := by
  obtain ⟨h, hh⟩ := hv
  have he : ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuter F11 Front) M S B σ g = (⌜PinsPure σ g.o.1⌝ ∗
      (ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗
        ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
        PinsMem S σ g.o.1 ∗ (F11.cells S B σ g.o.2.1 ∗ Front.cells S B σ g.o.2.2) ∗
        ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g⌝)) := by
    rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
    show ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗
        (ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
        ((⌜PinsPure σ g.o.1⌝ ∗ PinsMem S σ g.o.1) ∗
          (F11.cells S B σ g.o.2.1 ∗ Front.cells S B σ g.o.2.2)) ∗
        ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g⌝) = _
    ac_rfl
  rw [he, pure_sepConj] at hh
  exact hh.1

theorem vw_pvM (S B : BitVec 64) (σ : St L2) (g : DG (theOuter F11 Front)) (k : Nat) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuter F11 Front) M S B σ g =
      (ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells S B
          (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front σ g k) ∗
        frVM M F11 Front S B σ g) := by
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
  show (StoreCells2 B S g.w.img ∗
      (BvarCells S g.w.tv.bv ∗ GenCells S g.w.tv.gen) ∗
      ConLecheX86.Prove.Env.EnvCells S g.w.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept) ∗
    (ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
      ((⌜PinsPure σ g.o.1⌝ ∗ PinsMem S σ g.o.1) ∗
        (F11.cells S B σ g.o.2.1 ∗ Front.cells S B σ g.o.2.2)) ∗
      ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g⌝) = _
  rw [keptCellsWM_lit]
  simp only [ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells, ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx,
    WholeCells2, frVM, PinsMem, ConLecheX86.Compose.OuterPins.C16.dumpCells_split,
    ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.dumpR_lr]
  ac_rfl

theorem pvOK_ofM {S B : BitVec 64} {σ : St L2} {g : DG (theOuter F11 Front)} (k : Nat)
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g)
    (hPP : PinsPure σ g.o.1) :
    ConLecheX86.F2.Prove.F9.PinsC.C16.PVOK (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front σ g k) := by
  have hE : ConLecheX86.F2.Prove.F7.EnvOKW (ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ) σ.rs.store g.w.img
      g.w.env := hP.1.2.2.1
  have hK : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 (ConLecheX86.F2.Prove.F9.IfaceWhole.fvW σ) g.w.img
      g.w.kept σ.rs := hP.1.2.2.2.2
  have hwf : σ.rs.store.WF2 := hP.1.1.wf2
  obtain ⟨h1, h2, h3, h4, -, -, hInl, -⟩ := hPP
  exact ⟨⟨⟨hP.1.1, hP.1.2.1.2.1, hP.1.2.1.2.2, hP.1.2.1.1⟩, hInl⟩, h1, h2, h3, h4,
    hK.2.lit.2, hE.decls, hE.declLive hwf⟩

end View

/-! ## `pv`'s closure over the map: the view after a return of `pn_variant` -/

section Close

variable {L2 : Lim2} (M : LMap) (F11 Front : Outer L2)

theorem close_pvM
    (hF11 : ConLecheX86.F2.Compose.OuterAll.KeepAcross F11 ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.PinStepR)
    (hFront : ConLecheX86.F2.Compose.OuterAll.KeepAcross Front ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.PinStepR)
    {S B : BitVec 64} {σ : St L2} {g : DG (theOuter F11 Front)} (k : Nat)
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g)
    (hPP : PinsPure σ g.o.1)
    {st' : Store} {w' : WholeImg2} {ps' : ConLecheX86.Model.Pins.PinSt}
    {recs' : List (BitVec 64)} {pb' : List (BitVec 8)} {g' : ConLecheX86.Prove.PinsC16.DumpG}
    {r : Option ConLecheX86.Model.Pins.PinSetH}
    (hm : ConLecheX86.Model.Pins.pnVariantF2 σ.inl.1 σ.inl.2 k σ.rs.store σ.pst = .ok (r, st', ps'))
    (hok : ConLecheX86.F2.Prove.F9.PinsC.C16.PVOK (ConLecheX86.F2.Prove.F9.PinsC.C16.pvAfter
      (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front σ g k) st' w' ps' recs' pb' g'))
    (hgr : WGrow2 (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front σ g k).w w')
    (hkeep : ConLecheX86.Prove.PinsC16.DumpKeep (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front σ g k).g g')
    (hfr : ConLecheX86.F2.Compose.Bridge.FreshFrom σ.rs.store st' w'.img)
    (hwg : ConLecheX86.F2.Prove.Pins.WGeo (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front σ g k).w w') :
    ∃ gA : DG (theOuter F11 Front),
      (ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells S B (ConLecheX86.F2.Prove.F9.PinsC.C16.pvAfter
          (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front σ g k) st' w' ps' recs' pb' g') ∗
          frVM M F11 Front S B σ g ⊢
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuter F11 Front) M S B
          (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') gA) ∧
      ConLecheX86.F2.Prove.F9.IfaceWhole.GrowsW (theOuter F11 Front) σ g
        (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') gA := by
  obtain ⟨-, -, hpw, -, hpi, hpv, hInl, hPA⟩ := hPP
  have hwf : σ.rs.store.WF := hP.1.1.wf
  obtain ⟨hwf', hG⟩ := ConLecheX86.Link.NatPins.pnVariant_wfGrowsF2 hwf hInl hm
  have hx : σ.rs.store.Ext st' := hG.ext
  have hbuf : ps'.buf = σ.pst.buf := ConLecheX86.Link.pnVariant_bufF2 hm
  have hpi' : ConLecheX86.Link.PinInv st' ps' :=
    ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pnVariant_pinInv hwf hInl hpi hm
  have hss : ConLecheX86.F2.Prove.F7.StoreStep2 σ.rs.store st' g.w.img w'.img :=
    ConLecheX86.F2.Prove.F7.StoreStep2.mk' hgr hfr hG.decl hG.natRes hG.strRes
      (ConLecheX86.Prove.View.storeStepR_of_grows hwf hwf' hG)
  obtain ⟨⟨hwo', hInl'⟩, hpo', hpb', -, hdk', -⟩ := hok
  obtain ⟨hks, hkl, hkc⟩ := hkeep
  change g'.sbase = g.o.1.g.sbase at hks
  change g'.lr = g.w.kept.lr at hkl
  change g'.cap = g.o.1.g.cap at hkc
  have hR : ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.PinStepR σ
      (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') := ⟨hx, hbuf, rfl, rfl, rfl, rfl⟩
  obtain ⟨o21, hg21, hc21⟩ := hF11 S B σ _ g.o.2.1 hR
  obtain ⟨o22, hg22, hc22⟩ := hFront S B σ _ g.o.2.2 hR
  let oP : ConLecheX86.Compose.OuterPins.C16.PinsG :=
    ⟨g.o.1.p, g.o.1.W, recs', pb', { g' with lr := g.o.1.g.lr }⟩
  have hPP' : PinsPure (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') oP := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hPA
    have hv' : σ.pins = ConLecheX86.Model.Pins.pinsOfBuf ps'.buf := by rw [hbuf]; exact hpv
    have a1' : RdOK g.o.1.p ps'.buf.size := by rw [hbuf]; exact a1
    have a3' : WrOK g'.sbase g'.cap := by rw [hks, hkc]; exact a3
    exact ⟨hpo', hpb', hpw, hdk', hpi', hv', hInl', a1', a2, a3', a4, a5⟩
  let gA : DG (theOuter F11 Front) :=
    { w := { img := w'.img, tv := ⟨w'.bv, w'.g⟩, env := g.w.env, kept := g.w.kept, hs := g.w.hs },
      lim := g.lim, phi := g.phi, o := (oP, (o21, o22)) }
  have hPW' : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B
      (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') gA := by
    refine ⟨⟨hwo'.img, ⟨hwo'.bv, hwo'.gen, hwo'.pay⟩,
        ConLecheX86.F2.Prove.View.law_env_step hP.1.2.2.1 hP.1.1 hx hss,
        ConLecheX86.F2.Prove.View.law_h_step hP.1.2.2.2.1 hx,
        ConLecheX86.F2.Prove.View.WholeM.kept_stepM M (ConLecheX86.F2.Prove.View.wholeLaws L2)
          hP.1.2.2.2.2 hP.1.1 hx hss⟩, fun hA => ?_, hP.2.2.1, hP.2.2.2.1,
        ConLecheX86.Prove.Store.TabsZeroOK2.of_geom hP.2.2.2.2.1 hgr.tabs hwg.1 hwg.2.1, hx.ctx.trans hP.2.2.2.2.2⟩
    have hW : ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w := hP.2.1 hA
    have hbv : WrOK w'.bv.base (4 * 65536) := by rw [hwg.2.2]; exact hW.2.1.1
    have hgn : WrOK w'.g.base (8 * 2 ^ w'.g.lg) := by rw [hwg.1, hwg.2.1]; exact hW.2.1.2
    exact ⟨ConLecheX86.Prove.Store.StoreAcc2.of_grow hW.1 hgr, ⟨hbv, hgn⟩, hW.2.2.1, hW.2.2.2⟩
  refine ⟨gA, ?_, ?_⟩
  · have hg' : ({ g' with lr := g.w.kept.lr } : ConLecheX86.Prove.PinsC16.DumpG) = g' := by rw [← hkl]
    have hpvx : ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front
          (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') gA k =
        ConLecheX86.F2.Prove.F9.PinsC.C16.pvAfter
          (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front σ g k) st' w' ps' recs' pb' g' := by
      show (⟨st', ⟨w'.img, w'.g, w'.bv⟩, σ.inl.1, σ.inl.2, k, ps', g.o.1.p, g.o.1.W, recs', pb',
          { g' with lr := g.w.kept.lr }⟩ : ConLecheX86.F2.Prove.PinsC16.VarArgs) =
        ⟨st', w', σ.inl.1, σ.inl.2, k, ps', g.o.1.p, g.o.1.W, recs', pb', g'⟩
      rw [hg']
    rw [vw_pvM M F11 Front S B (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') gA k, hpvx]
    refine sepConj_mono_right ?_
    show ConLecheX86.Prove.Env.EnvCells S g.w.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
        kNoLitM M S g.w.kept ∗ ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
        ⌜PinsPure σ g.o.1⌝ ∗
        (F11.cells S B σ g.o.2.1 ∗ Front.cells S B σ g.o.2.2) ∗
        ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g⌝ ⊢
      ConLecheX86.Prove.Env.EnvCells S g.w.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
        kNoLitM M S g.w.kept ∗ ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
        ⌜PinsPure (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') oP⌝ ∗
        (F11.cells S B (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') o21 ∗
          Front.cells S B (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') o22) ∗
        ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B
          (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.withPinW σ st' ps') gA⌝
    refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_)))
    refine pure_elim fun _ => entails_trans ?_ (pure_intro hPP')
    exact sepConj_mono (sepConj_mono hc21 hc22) (ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pv_pure hPW')
  · exact ⟨hx, List.prefix_refl _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Nat.le_refl _,
      fun _ _ => rfl, List.prefix_refl _, ⟨hwg.2.2, hwg.1, hwg.2.1⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩, hgr.len,
      rfl, rfl, ConLecheX86.F2.Prove.F9.IfaceWhole.newAtW_refl _ g, ⟨⟨rfl, rfl, hbuf, ⟨hks, rfl, hkc⟩⟩, hg21, hg22⟩,
      ⟨hgr.tabs, hgr.keep⟩, ConLecheX86.F2.Prove.F9.IfaceWhole.fireNewW_of_off_eq _ rfl,
      fun u hu _ => hgr.old u (show u < g.w.img.top from by rw [hP.1.1.top]; exact hu)⟩

end Close

section ArmsM

open ConLecheX86.F2.Prove.F9.IfaceWhole (IfaceWholeLaws IfaceWholeLawsR GrowsW)
open ConLecheX86.Prove.Store (StoreTImg)

variable {L2 : Lim2} (M : LMap) (F11 Front : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (i0 : StoreTImg) (W : BitVec 64)

/-- **`Grows` keeps the pins area**: `GrowsW`'s fifteenth conjunct (the outer's `grows`), the
pins part's second conjunct. -/
theorem areaPins_keep :
    ∀ σ g σ' g',
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M (theOuter F11 Front) L i0).Grows σ g σ' g' →
      areaPins F11 Front (show DG (theOuter F11 Front) from g) =
        areaPins F11 Front (show DG (theOuter F11 Front) from g') := by
  intro σ g σ' g' hg
  change GrowsW (theOuter F11 Front) σ g σ' g' at hg
  exact (hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1).symm

end ArmsM

section Inst

variable {L2 : Lim2} (M : LMap) (F11 Front : Outer L2)

def frRM (S B : BitVec 64) (σ : St L2) (g : DG (theOuter F11 Front)) : SepProp :=
  ConLecheX86.F2.Compose.Bridge.KeptLit.keptRestLM M S g.w.kept ∗ ConLecheX86.Prove.F7.TowerCell S false ∗
    ((⌜PinsPure σ g.o.1⌝ ∗
      (ConLecheX86.Prove.Pins.PinWords S g.o.1.p σ.pst ∗
        (g.o.1.p ↦ᵣ ConLecheX86.Prove.Pins.bitsOf σ.pst.buf) ∗
        ((g.o.1.W + 2097152#64) ↦ₛ g.o.1.pb) ∗
        ConLecheX86.Compose.OuterPins.C16.DumpCellsR S g.o.1.W g.o.1.g)) ∗
      (F11.cells S B σ g.o.2.1 ∗ Front.cells S B σ g.o.2.2))

/-- **The frame over the map IS PNSET's records and the rest** (`rw` does not see the pins ghost through
`theOuter`, so the unfolding is by `show`). -/
theorem frWM_recs (S B : BitVec 64) (σ : St L2) (g : DG (theOuter F11 Front)) :
    ConLecheX86.F2.Compose.Values.PinsCIGeoM.frW (theOuter F11 Front) M S B σ g =
      ((g.o.1.W ↦₆₄* g.o.1.recs) ∗ frRM M F11 Front S B σ g) := by
  show ConLecheX86.F2.Compose.Bridge.KeptLit.keptRestLM M S g.w.kept ∗ ConLecheX86.Prove.F7.TowerCell S false ∗
      ((⌜PinsPure σ g.o.1⌝ ∗ (ConLecheX86.Prove.Pins.PinWords S g.o.1.p σ.pst ∗
        (g.o.1.p ↦ᵣ ConLecheX86.Prove.Pins.bitsOf σ.pst.buf) ∗ (g.o.1.W ↦₆₄* g.o.1.recs) ∗
        ((g.o.1.W + 2097152#64) ↦ₛ g.o.1.pb) ∗
        ConLecheX86.Compose.OuterPins.C16.DumpCellsR S g.o.1.W g.o.1.g)) ∗
        (F11.cells S B σ g.o.2.1 ∗ Front.cells S B σ g.o.2.2)) =
    ((g.o.1.W ↦₆₄* g.o.1.recs) ∗ (ConLecheX86.F2.Compose.Bridge.KeptLit.keptRestLM M S g.w.kept ∗
      ConLecheX86.Prove.F7.TowerCell S false ∗
      ((⌜PinsPure σ g.o.1⌝ ∗ (ConLecheX86.Prove.Pins.PinWords S g.o.1.p σ.pst ∗
        (g.o.1.p ↦ᵣ ConLecheX86.Prove.Pins.bitsOf σ.pst.buf) ∗ ((g.o.1.W + 2097152#64) ↦ₛ g.o.1.pb) ∗
        ConLecheX86.Compose.OuterPins.C16.DumpCellsR S g.o.1.W g.o.1.g)) ∗
        (F11.cells S B σ g.o.2.1 ∗ Front.cells S B σ g.o.2.2))))
  ac_rfl

end Inst

section ArmsAM

open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR stO stOR)
open ConLecheX86.F2.Prove.F9.PinsC (QX QCells QRep QAcc CheckStep MakeStep VHeld VHeldR withSt withStR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (IfaceWholeLaws IfaceWholeLawsR GrowsW LoOKW)
open ConLecheX86.Prove.Store (StoreTImg)

variable {L2 : Lim2} (M : LMap) (F11 Front : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (i0 : StoreTImg) (W : BitVec 64)

/-- **The arms view over the map at geometry `i0` and pins area `W`**: the arm's own record. -/
noncomputable abbrev AM : ArmsIR :=
  ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.AAM M (theOuter F11 Front) L
    (areaPins F11 Front) i0 W (areaPins_keep M F11 Front L i0)

theorem pinsDSOK_ofM {S B : BitVec 64} {σ : St L2} {g : DG (theOuter F11 Front)}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g)
    (hPP : PinsPure σ g.o.1) :
    ConLecheX86.F2.Prove.F9.PinsC.C16.PinsDSOKR (AM M F11 Front L i0 W) σ := by
  obtain ⟨-, -, -, -, h5, h6, hInl, -⟩ := hPP
  exact ⟨h6, h5, hInl, hP.1.1.wf2⟩

/-- **`PinsVI.pv` at the map's arms view**. -/
theorem pv_AM {Lw : Nat} (hM : M.Is Lw)
    (hF11 : ConLecheX86.F2.Compose.OuterAll.KeepAcross F11 ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.PinStepR)
    (hFront : ConLecheX86.F2.Compose.OuterAll.KeepAcross Front ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.PinStepR) :
    ∀ (S B : BitVec 64) (σ : DS (AM M F11 Front L i0 W).C) (g : (AM M F11 Front L i0 W).G)
      (lo : BitVec 64) (k : Nat),
      (AM M F11 Front L i0 W).LoOK g lo → VHeldR (AM M F11 Front L i0 W) S B σ g →
      ∃ (x : ConLecheX86.F2.Prove.PinsC16.VarArgs) (F : SepProp),
        ((AM M F11 Front L i0 W).V S B σ g ⊢ ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells S B x ∗ F) ∧
        x.st = stOR (AM M F11 Front L i0 W) σ ∧ x.ps = σ.pst ∧ x.anonH = σ.inl.1 ∧
        x.lzH = σ.inl.2 ∧ x.k = k ∧ x.W = W ∧ ConLecheX86.F2.Prove.F9.PinsC.C16.PVOK x ∧
        ConLecheX86.F2.Prove.F9.PinsC.C16.PinsDSOKR (AM M F11 Front L i0 W) σ ∧
        ((AM M F11 Front L i0 W).Acc S B → ConLecheX86.F2.Prove.F9.PinsC.C16.PVAcc S B x) ∧
        (∀ (st' : Store) (w' : WholeImg2)
            (ps' : ConLecheX86.Model.Pins.PinSt) (recs' : List (BitVec 64))
            (pb' : List (BitVec 8)) (g' : ConLecheX86.Prove.PinsC16.DumpG)
            (r : Option ConLecheX86.Model.Pins.PinSetH),
          ConLecheX86.Model.Pins.pnVariantF2 x.anonH x.lzH k x.st x.ps = .ok (r, st', ps') →
          ConLecheX86.F2.Prove.F9.PinsC.C16.PVOK (ConLecheX86.F2.Prove.F9.PinsC.C16.pvAfter x st' w' ps' recs' pb' g') →
          WGrow2 x.w w' →
          ConLecheX86.Prove.PinsC16.DumpKeep x.g g' →
          ConLecheX86.F2.Compose.Bridge.FreshFrom x.st st' w'.img →
          ConLecheX86.F2.Prove.Pins.WGeo x.w w' →
          (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us) →
          ∃ gA, (ConLecheX86.F2.Prove.F9.PinsC.C16.PVCells S B
                (ConLecheX86.F2.Prove.F9.PinsC.C16.pvAfter x st' w' ps' recs' pb' g') ∗ F ⊢
              (AM M F11 Front L i0 W).V S B
                (ConLecheX86.F2.Prove.F9.PinsC.C16.withPinR (AM M F11 Front L i0 W) σ st' ps') gA) ∧
            (AM M F11 Front L i0 W).Grows σ g
              (ConLecheX86.F2.Prove.F9.PinsC.C16.withPinR (AM M F11 Front L i0 W) σ st' ps') gA ∧
            (AM M F11 Front L i0 W).fv
                (ConLecheX86.F2.Prove.F9.PinsC.C16.withPinR (AM M F11 Front L i0 W) σ st' ps') gA =
              (AM M F11 Front L i0 W).fv σ g ∧
            (AM M F11 Front L i0 W).LoOK gA lo) := by
  intro S B σ g lo k hlo hv
  change DG (theOuter F11 Front) at g
  change St L2 at σ
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g :=
    ConLecheX86.F2.Compose.Values.PinsCIGeoM.pureW_of_held (theOuter F11 Front) M hv
  have hPP : PinsPure σ g.o.1 := pinsPure_of_heldM M F11 Front hv
  have hWe : g.o.1.W = W := hlo.2
  refine ⟨ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.pvx F11 Front σ g k, frVM M F11 Front S B σ g, ?_, rfl, rfl,
    rfl, rfl, rfl, hWe, pvOK_ofM M F11 Front k hP hPP, pinsDSOK_ofM M F11 Front L i0 W hP hPP,
    fun hA => pvAcc_ofC16 hM F11 Front k hP hPP hA, ?_⟩
  · show ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuter F11 Front) M S B σ g ⊢ _
    rw [vw_pvM M F11 Front S B σ g k]
    exact entails_refl _
  ·
    intro st' w' ps' recs' pb' g' r hm hok hgr hkeep hfr hwg _hpz
    obtain ⟨gA, hc, hg⟩ := close_pvM M F11 Front hF11 hFront k hP hPP hm hok hgr hkeep hfr hwg
    exact ⟨gA, hc, hg, rfl, (AM M F11 Front L i0 W).lo_grows σ g _ gA lo hg hlo⟩

theorem splitR_AM
    (hO : ConLecheX86.F2.Compose.OuterAll.KeepAcross (theOuter F11 Front) ConLecheX86.F2.Compose.OuterAll.PinsSame) :
    ∀ (S B : BitVec 64) (σ : DS (AM M F11 Front L i0 W).C) (g : (AM M F11 Front L i0 W).G) (lo : BitVec 64),
      (AM M F11 Front L i0 W).LoOK g lo → VHeldR (AM M F11 Front L i0 W) S B σ g →
      ∃ (x : QX (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0)) (recs : List (BitVec 64)) (F : SepProp),
        ((AM M F11 Front L i0 W).V S B σ g ⊢ QCells x ∗ (W ↦₆₄* recs) ∗ F) ∧
        ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK σ.pst recs ∧ W.toNat + 8388608 < 2 ^ 64 ∧
        ((AM M F11 Front L i0 W).Acc S B → WrOK W (8 * 2048)) ∧
        x.S = S ∧ x.B = B ∧ x.st = stOR (AM M F11 Front L i0 W) σ ∧
        x.V = (AM M F11 Front L i0 W).fv σ g ∧ x.lo = lo ∧
        QRep x ∧ ((AM M F11 Front L i0 W).Acc S B → QAcc x) ∧
        (∀ x' : QX (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0), CheckStep x x' → QRep x' →
          ∃ g', (QCells x' ∗ (W ↦₆₄* recs) ∗ F ⊢ (AM M F11 Front L i0 W).V S B σ g') ∧
            (AM M F11 Front L i0 W).Grows σ g σ g' ∧
            (AM M F11 Front L i0 W).fv σ g' = (AM M F11 Front L i0 W).fv σ g ∧
            (AM M F11 Front L i0 W).LoOK g' lo) ∧
        (∀ x' : QX (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0), MakeStep x x' → QRep x' →
          ∃ g', (QCells x' ∗ (W ↦₆₄* recs) ∗ F ⊢
              (AM M F11 Front L i0 W).V S B (withStR (AM M F11 Front L i0 W) σ x'.st) g') ∧
            (AM M F11 Front L i0 W).Grows σ g (withStR (AM M F11 Front L i0 W) σ x'.st) g' ∧
            (AM M F11 Front L i0 W).fv (withStR (AM M F11 Front L i0 W) σ x'.st) g' =
              (AM M F11 Front L i0 W).fv σ g ∧
            (AM M F11 Front L i0 W).LoOK g' lo) := by
  intro S B σ g lo hlo hv
  change DG (theOuter F11 Front) at g
  change St L2 at σ
  have hlo' : (LoOKW (theOuter F11 Front) g lo ∧ ConLecheX86.F2.Prove.View.wTGeom i0 g.w.tv) ∧ g.o.1.W = W := hlo
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuter F11 Front) M S B σ g :=
    ConLecheX86.F2.Compose.Values.PinsCIGeoM.pureW_of_held (theOuter F11 Front) M hv
  obtain ⟨env, hokv⟩ :=
    ConLecheX86.F2.Compose.Values.PinsCIGeoM.okv_of_pureW (theOuter F11 Front) M hP
  have hPP : PinsPure σ g.o.1 := pinsPure_of_heldM M F11 Front hv
  have hWe : g.o.1.W = W := hlo'.2
  obtain ⟨hpo, hpb, hpw, -, -, -, -, hPA⟩ := hPP
  refine ⟨ConLecheX86.F2.Compose.Values.PinsCIGeo.qxOf (theOuter F11 Front) i0 S B σ g env lo, g.o.1.recs,
    frRM M F11 Front S B σ g, ?_, ⟨hpo.1, hpo.2.2.1, hpo.2.2.2.2⟩, hWe ▸ hpw, fun _ => ?_, rfl, rfl,
    rfl, rfl, rfl,
    ConLecheX86.F2.Compose.Values.PinsCIGeoM.qrep_of (theOuter F11 Front) M hP hlo'.1.1 hlo'.1.2 hokv,
    ConLecheX86.F2.Compose.Values.PinsCIGeoM.qacc_of (theOuter F11 Front) M hP, ?_, ?_⟩
  · show ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuter F11 Front) M S B σ g ⊢ _
    rw [ConLecheX86.F2.Compose.Values.PinsCIGeoM.vw_split (theOuter F11 Front) M i0 S B σ g env lo,
      frWM_recs, hWe]
    exact pure_elim (fun _ => entails_refl _)
  · have h8 := hPA.2.1
    rw [hWe] at h8
    exact fun j hj => h8 j (by omega)
  · intro x' hc hq
    obtain ⟨g', h1, h2, h3, h4⟩ :=
      ConLecheX86.F2.Compose.Values.PinsCIGeoM.close_check (theOuter F11 Front) M hP hlo'.1.1
        hlo'.1.2 x' hc hq
    refine ⟨g', entails_trans ?_ h1, h2, rfl, ⟨h3, h4⟩,
      ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.atAreaM_grows M (theOuter F11 Front) L
        (areaPins F11 Front) i0 W (areaPins_keep M F11 Front L i0) σ g σ g' h2 hlo'.2⟩
    rw [frWM_recs, hWe]
    try exact entails_refl _
  · intro x' hm hq
    obtain ⟨g', h1, h2, h3, h4⟩ :=
      ConLecheX86.F2.Compose.Values.PinsCIGeoM.close_make (theOuter F11 Front) M hO hP hlo'.1.1
        hlo'.1.2 x' hm hq
    refine ⟨g', entails_trans ?_ h1, h2, rfl, ⟨h3, h4⟩,
      ConLecheX86.F2.Compose.Values.F9PinsCompM.C16.atAreaM_grows M (theOuter F11 Front) L
        (areaPins F11 Front) i0 W (areaPins_keep M F11 Front L i0) σ g _ g' h2 hlo'.2⟩
    rw [frWM_recs, hWe]
    try exact entails_refl _

/-- **`PinsVI` at the map's arms view**: the arm's premise `hPVI` at this outer. -/
theorem pinsVI_AM {Lw : Nat} (hM : M.Is Lw)
    (hO : ConLecheX86.F2.Compose.OuterAll.KeepAcross (theOuter F11 Front) ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (hF11 : ConLecheX86.F2.Compose.OuterAll.KeepAcross F11 ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.PinStepR)
    (hFront : ConLecheX86.F2.Compose.OuterAll.KeepAcross Front ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.PinStepR) :
    ConLecheX86.F2.Prove.F9.PinsC.C16.PinsVIR (AM M F11 Front L i0 W) (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0) W :=
  ⟨pv_AM M F11 Front L i0 W hM hF11 hFront, splitR_AM M F11 Front L i0 W hO⟩

end ArmsAM


end ConLecheX86.F2.Compose.Values.PinsVIM.C16
