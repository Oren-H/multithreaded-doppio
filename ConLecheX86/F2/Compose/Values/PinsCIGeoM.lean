import ConLecheX86.Prove.View.RBaseHere
import ConLecheX86.F2.Compose.Values.PinsCIGeo
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Prove.View.Laws.Basic
import ConLecheX86.F2.Compose.Bridge.PinViewWhole
import ConLecheX86.F2.Compose.Values.ArmsGeoM
import ConLecheX86.F2.Compose.Values.PinsCIWhole
import ConLecheX86.F2.Compose.Bridge.KeptLit
import ConLecheX86.Prove.View.LitView
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Prove.F9.ArmsWholeFacts
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.PinsC (QX QCells QRep QAcc CheckStep MakeStep)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St St.rs fvW GrowsW LoOKW newAtW_refl)
open ConLecheX86.F2.Prove.View (KeptW wTGeom wT)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Values.PinsCIGeo (qcells_congr cacheWordsQ_eq wTGeom_two keptW' keptGeom_walk
  withStW qxOf gNext TG)
open ConLecheX86.Compose.Values.PinsCIGeo (ac_pure)
open ConLecheX86.F2.Compose.Bridge.KeptLit (keptRestLM keptRestW_lit)

namespace ConLecheX86.F2.Compose.Values.PinsCIGeoM

variable [XHost]

theorem keptAccW_walkM {M : LMap} {S B : BitVec 64} {k : KeptW} {gen : BitVec 32} {ws : List (BitVec 64)} {num : ConLecheX86.F2.Prove.Walk.Wn.NumK}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) (hl : ws.length = k.walk.length) :
    ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B (keptW' k gen ws num) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  refine ⟨a1, a2, a3, a4, a5, ?_, ?_, a8, a9, a10, a11, a12, a13⟩
  · show WrOK k.wb (8 * ws.length)
    rw [hl]; exact a6
  · show k.wb.toNat + 8 * ws.length ≤ 2 ^ 64
    rw [hl]; exact a7

section View

variable {L2 : Lim2} (O : Outer L2) (M : LMap)

omit [XHost] in
def keptFr (M : LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  ConLecheX86.Prove.Kept.XCells S k.x ∗ ConLecheX86.Prove.Kept.PairCells S k.p ∗ ConLecheX86.Prove.Kept.LGCells S k.l ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S k.mem ∗
    (ConLecheX86.Hand.Kept.WkTab.doorLeft S ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem) ∗ ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 3840#64) ↦₆₄ k.irK48)

omit [XHost] in
theorem keptCells_split (M : LMap) (S B : BitVec 64) (k : KeptW) : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k =
    ((ConLecheX86.Prove.Store.LitCell S k.lr ∗ keptFr M S k) ∗ (((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk)) ∗
      ConLecheX86.F2.Prove.F9.PinsC.MemoCells S k.mem.num) := by
  rw [ConLecheX86.F2.Compose.Bridge.KeptNum.cells_numOf, ConLecheX86.F2.Prove.F9.PinsC.memoCells_eq]
  unfold ConLecheX86.F2.Compose.Bridge.KeptNum.others ConLecheX86.F2.Compose.Bridge.RangeTabK.keptOthersW ConLecheX86.F2.Compose.Bridge.RangeTabK.walkW ConLecheX86.F2.Prove.View.walkCellsW keptFr ConLecheX86.F2.Prove.Kept.MemoTable.tblCells0
  rw [ConLecheX86.Hand.Kept.WkTab.doorCells_slot]
  generalize ConLecheX86.F2.Prove.Walk.Wn.NumCells S _ = N
  generalize ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem = T0
  generalize ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest S k.mem = M0
  ac_rfl

def frW (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  keptFr M S g.w.kept ∗ ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o

omit [XHost] in
/-- The reordering of `vw_split`, on any cells. -/
theorem ac14 (SC TC EC HC LR KR Part928 Part532 Wws N LC FC TW OC P : SepProp) :
    ((SC ∗ TC ∗ EC ∗ HC ∗ ((LR ∗ KR) ∗ (Part928 ∗ Part532 ∗ Wws) ∗ N)) ∗ ((LC ∗ FC ∗ TW) ∗ OC ∗ P)) =
      (P ∗ ((SC ∗ TC ∗ EC ∗ FC ∗ LC ∗ HC ∗ (Part532 ∗ Part928 ∗ Wws) ∗ LR ∗ N) ∗ (KR ∗ TW ∗ OC))) := by
  ac_rfl

/-- **The view over the map IS the pure part, the helpers' cells and the frame.** -/
theorem vw_split (i0 : StoreTImg) (S B : BitVec 64) (σ : St L2) (g : DG O) (env : Env) (lo : BitVec 64) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗ (QCells (qxOf O i0 S B σ g env lo) ∗
        frW O M S B σ g)) := by
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
  show (StoreCells2 B S g.w.img ∗ wT.cells S g.w.tv ∗ ConLecheX86.Prove.Env.EnvCells S g.w.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept) ∗
      ((ConLecheX86.Prove.F7.LimitCell S g.lim ∗ ConLecheX86.Prove.F7.FuelCell S g.phi ∗
        ConLecheX86.Prove.F7.TowerCell S false) ∗ O.cells S B σ g.o ∗
        ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝) = _
  rw [keptCells_split, ConLecheX86.Prove.F9.Pin.words32_eq]
  exact ac14 (StoreCells2 B S g.w.img) (wT.cells S g.w.tv) (ConLecheX86.Prove.Env.EnvCells S g.w.env)
    (X86WP.Heap.pointsToWords32 (S + 8192#64) g.w.hs) (ConLecheX86.Prove.Store.LitCell S g.w.kept.lr)
    (keptFr M S g.w.kept)
    ((S + 928#64) ↦₆₄ g.w.kept.wb) ((S + 532#64) ↦₃₂ g.w.kept.gen) (g.w.kept.wb ↦₆₄* g.w.kept.walk)
    (ConLecheX86.F2.Prove.F9.PinsC.MemoCells S g.w.kept.mem.num) (ConLecheX86.Prove.F7.LimitCell S g.lim) (ConLecheX86.Prove.F7.FuelCell S g.phi)
    (ConLecheX86.Prove.F7.TowerCell S false) (O.cells S B σ g.o)
    ⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝

/-- The view over the map held: its pure part holds. -/
theorem pureW_of_held {S B : BitVec 64} {σ : St L2} {g : DG O}
    (hv : ∃ h, (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g).holds h) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := by
  obtain ⟨h, hh⟩ := hv
  have he : ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        (ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗
          ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o)) := by
    rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
    exact ac_pure _ _ _ _
  rw [he, pure_sepConj] at hh
  exact hh.1

theorem okv_of_pureW
    {S B : BitVec 64} {σ : St L2} {g : DG O}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g) : ∃ env, EnvOKV σ.rs.store (fvW σ) env := by
  have hwf : σ.rs.store.WF := hP.1.1.wf
  have hE : ConLecheX86.F2.Prove.F7.EnvOKW (fvW σ) σ.rs.store g.w.img g.w.env := hP.1.2.2.1
  have hH : ConLecheX86.Prove.View.HOKW (fvW σ) σ.rs.store g.w.hs := hP.1.2.2.2.1
  obtain ⟨env, hd⟩ := Option.isSome_iff_exists.mp hE.envDec
  obtain ⟨os, hos⟩ := ConLecheX86.F2.Compose.Bridge.PinViewWhole.pv_mapM_some
    (f := σ.rs.store.decCI) (l := (fvW σ).ovl) (fun c hc => by cases hc)
  exact ⟨_, ConLecheX86.F2.Compose.Bridge.PinViewWhole.envOKV_ovl hwf hE.rep hd hos hH.wkOK⟩

/-- **The helpers' representation from the view's pure part over the map.** -/
theorem qrep_of {i0 : StoreTImg} {S B : BitVec 64} {σ : St L2} {g : DG O} {env : Env} {lo : BitVec 64}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g) (hlo : LoOKW O g lo) (hgeo : wTGeom i0 g.w.tv)
    (hokv : EnvOKV σ.rs.store (fvW σ) env) : QRep (qxOf O i0 S B σ g env lo) := by
  have hE : ConLecheX86.F2.Prove.F7.EnvOKW (fvW σ) σ.rs.store g.w.img g.w.env := hP.1.2.2.1
  have hH : ConLecheX86.Prove.View.HOKW (fvW σ) σ.rs.store g.w.hs := hP.1.2.2.2.1
  have hK : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 (fvW σ) g.w.img g.w.kept σ.rs := hP.1.2.2.2.2
  exact
    { img := hP.1.1
      tab := ⟨⟨hP.1.2.1, hgeo⟩, hE.decls⟩
      env := hE.rep
      okv := hokv
      pins := hH.bi
      fuel := ConLecheX86.F2.Prove.F9.IfaceWholeM.phi_lt_of_pureW O hP
      slack := hlo
      wlen := hK.1.walkLen
      wfit := hK.2.wfit
      stamps := hK.1.stamps
      lit := ConLecheX86.Prove.View.litBasis_of_wk hH hK.2.lit.1
      closed := hP.closed
      res := hK.2.res }

/-- **The R bits are sound at a state whose view over the map holds** (`KeptMore M`'s `res`). -/
theorem res_of_pureW {S B : BitVec 64} {σ : St L2} {g : DG O}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g) (env : Env)
    (hokv : EnvOKV σ.rs.store (fvW σ) env) : ConLecheX86.Link.ResOK env σ.rs.store := by
  have hK : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 (fvW σ) g.w.img g.w.kept σ.rs := hP.1.2.2.2.2
  exact ConLecheX86.Prove.View.RBase.here hP.1.1.wf hK.2.res hokv.decode

/-- **The helpers' access facts from the view's over the map** (`WrOK S M.endB` and the H-area bound
`8192 + 4 * |hs| ≤ M.endB`). -/
theorem qacc_of {i0 : StoreTImg} {S B : BitVec 64} {σ : St L2} {g : DG O} {env : Env} {lo : BitVec 64}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g)
    (hA : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) : QAcc (qxOf O i0 S B σ g env lo) := by
  have hW : ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w := hP.2.1 hA
  have hK : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 (fvW σ) g.w.img g.w.kept σ.rs := hP.1.2.2.2.2
  have hka : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B g.w.kept := hW.2.2.2
  refine ⟨hW.1, hW.2.1, hW.2.2.1, hA.1.1.sub 8192 _ hP.2.2.2.1, ?_, ConLecheX86.F2.Compose.Bridge.KeptNum.numAcc_of hka⟩
  have h6 : WrOK g.w.kept.wb (8 * g.w.kept.walk.length) := hka.2.2.2.2.2.1
  rw [hK.1.walkLen] at h6
  exact h6

/-- **A check's step closes the view over the map** at the layout with the check's fuel word and walk memo. -/
theorem close_check {i0 : StoreTImg} {S B : BitVec 64} {σ : St L2} {g : DG O} {env : Env} {lo : BitVec 64}
    (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g) (hlo : LoOKW O g lo) (hgeo : wTGeom i0 g.w.tv)
    (x' : QX (TG i0)) (hc : CheckStep (qxOf O i0 S B σ g env lo) x') (hq : QRep x') :
    ∃ g' : DG O, (QCells x' ∗ frW O M S B σ g ⊢ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g') ∧
      GrowsW O σ g σ g' ∧ LoOKW O g' lo ∧ wTGeom i0 g'.w.tv := by
  obtain ⟨hS, hB, -, himg, htv, -, -, he, hhs, hf, hlim, hwb, -, hlr⟩ := hc
  have hK : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 (fvW σ) g.w.img g.w.kept σ.rs := hP.1.2.2.2.2
  have hl : x'.ws.length = g.w.kept.walk.length := hq.wlen.trans hK.1.walkLen.symm
  have hP' : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ
      (gNext O g g.w.img g.w.tv x'.gen x'.ws x'.f g.o x'.num) := by
    refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, hP.1.2.2.2.1,
      ConLecheX86.F2.Compose.Bridge.KeptNum.keptOK_setNum (k := { g.w.kept with gen := x'.gen, walk := x'.ws }) ⟨{ hK.1 with walkLen := hq.wlen, stamps := hq.stamps }, { hK.2 with }⟩ _ _⟩, fun hA => ?_,
      Nat.le_trans hf hP.2.2.1, hP.2.2.2⟩
    have hW : ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w := hP.2.1 hA
    exact ⟨hW.1, hW.2.1, hW.2.2.1, keptAccW_walkM hW.2.2.2 hl⟩
  refine ⟨gNext O g g.w.img g.w.tv x'.gen x'.ws x'.f g.o x'.num, ?_, ?_, hlo, hgeo⟩
  · rw [vw_split O M i0 S B σ _ env lo,
      qcells_congr (y := qxOf O i0 S B σ (gNext O g g.w.img g.w.tv x'.gen x'.ws x'.f g.o x'.num) env lo)
        hS hB himg htv he rfl hlim hhs rfl hwb rfl hlr rfl]
    exact pure_intro hP'
  · exact ⟨ConLecheX86.Model.Store.Ext.refl _, List.prefix_refl _, rfl, rfl,
      ConLecheX86.F2.Prove.F9.Arms.Whole.envGeom_refl _, Nat.le_refl _,
      fun _ _ => rfl, List.prefix_refl _, ⟨rfl, rfl, rfl⟩, keptGeom_walk hl, rfl, rfl, rfl, newAtW_refl O g,
      O.grows_refl σ g.o, ConLecheX86.F2.Prove.F9.IfaceWhole.hotGeomW_refl _,
      ConLecheX86.F2.Prove.F9.IfaceWhole.fireNewW_of_off_eq O rfl,
      fun _ _ _ => rfl⟩

/-- **A maker's step closes the view over the map** at the layout with the maker's store image, tables image,
fuel word and walk memo, at the state with the maker's store. -/
theorem close_make
    (hO : ∀ (S B : BitVec 64) (σ σ' : St L2) (o : O.O),
      (Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl) →
        ∃ o' : O.O, O.grows σ o σ' o' ∧ (O.cells S B σ o ⊢ O.cells S B σ' o'))
    {i0 : StoreTImg} {S B : BitVec 64} {σ : St L2} {g : DG O}
    {env : Env} {lo : BitVec 64} (hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g) (hlo : LoOKW O g lo)
    (hgeo : wTGeom i0 g.w.tv) (x' : QX (TG i0)) (hm : MakeStep (qxOf O i0 S B σ g env lo) x') (hq : QRep x') :
    ∃ g' : DG O,
      (QCells x' ∗ frW O M S B σ g ⊢ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B (withStW σ x'.st) g') ∧
      GrowsW O σ g (withStW σ x'.st) g' ∧ LoOKW O g' lo ∧ wTGeom i0 g'.w.tv := by
  obtain ⟨hS, hB, ⟨hx, hgr, hcw, hdecl, hnat, hstr, hR⟩, -, -, he, hhs, hf, hlim, hwb, -, hacc, hlr⟩ := hm
  have hE : ConLecheX86.F2.Prove.F7.EnvOKW (fvW σ) σ.rs.store g.w.img g.w.env := hP.1.2.2.1
  have hH : ConLecheX86.Prove.View.HOKW (fvW σ) σ.rs.store g.w.hs := hP.1.2.2.2.1
  have hK : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 (fvW σ) g.w.img g.w.kept σ.rs := hP.1.2.2.2.2
  have hss : ConLecheX86.F2.Prove.F7.StoreStep2 σ.rs.store x'.st g.w.img x'.img :=
    ConLecheX86.F2.Prove.F7.StoreStep2.mk' hgr
      (fun h ent h1 h2 w hw => hcw h ent h1 h2 w (by rw [cacheWordsQ_eq]; exact hw)) hdecl hnat hstr hR.1
  have hl : x'.ws.length = g.w.kept.walk.length := hq.wlen.trans hK.1.walkLen.symm
  obtain ⟨o', hog, hoc⟩ := hO S B σ (withStW σ x'.st) g.o ⟨hx, rfl, rfl, rfl⟩
  have hK' := ConLecheX86.F2.Prove.View.WholeM.kept_stepM M (ConLecheX86.F2.Prove.View.wholeLaws L2) hK hP.1.1 hx hss
  have hP' : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B (withStW σ x'.st)
      (gNext O g x'.img x'.tv x'.gen x'.ws x'.f o' x'.num) := by
    refine ⟨⟨hq.img, hq.tab.1.1, ConLecheX86.F2.Prove.View.law_env_step hE hP.1.1 hx hss,
      ConLecheX86.F2.Prove.View.law_h_step hH hx,
      ConLecheX86.F2.Compose.Bridge.KeptNum.keptOK_setNum (k := { g.w.kept with gen := x'.gen, walk := x'.ws }) ⟨{ hK'.1 with walkLen := hq.wlen, stamps := hq.stamps }, { hK'.2 with }⟩ _ _⟩, fun hA => ?_,
      Nat.le_trans hf hP.2.2.1, hP.2.2.2.1,
      ConLecheX86.Prove.Store.TabsZeroOK2.of_geom hP.2.2.2.2.1 hgr.tabs (wTGeom_two hgeo hq.tab.1.2).2.1
        (wTGeom_two hgeo hq.tab.1.2).2.2, hx.ctx.trans hP.2.2.2.2.2⟩
    have hW : ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w := hP.2.1 hA
    refine ⟨StoreAcc2.of_grow hW.1 hgr, ?_, hW.2.2.1, keptAccW_walkM hW.2.2.2 hl⟩
    have ht := hacc hW.2.1
    rw [hS] at ht
    exact ht
  refine ⟨gNext O g x'.img x'.tv x'.gen x'.ws x'.f o' x'.num, ?_, ?_, hlo, hq.tab.1.2⟩
  · rw [vw_split O M i0 S B (withStW σ x'.st) _ env lo,
      qcells_congr (y := qxOf O i0 S B (withStW σ x'.st) (gNext O g x'.img x'.tv x'.gen x'.ws x'.f o' x'.num) env lo)
        hS hB rfl rfl he rfl hlim hhs rfl hwb rfl hlr rfl]
    refine entails_trans ?_ (pure_intro hP')
    show QCells _ ∗ (keptFr M S g.w.kept ∗
        ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o) ⊢
      QCells _ ∗ (keptFr M S g.w.kept ∗
        ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B (withStW σ x'.st) o')
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hoc))
  · exact ⟨hx, List.prefix_refl _, rfl, rfl, ConLecheX86.F2.Prove.F9.Arms.Whole.envGeom_refl _, Nat.le_refl _,
      fun _ _ => rfl, List.prefix_refl _,
      wTGeom_two hgeo hq.tab.1.2, keptGeom_walk hl, hgr.len, rfl, rfl, newAtW_refl O g, hog, ⟨hgr.tabs, hgr.keep⟩,
      ConLecheX86.F2.Prove.F9.IfaceWhole.fireNewW_of_off_eq O rfl,
      fun u hu _ => hgr.old u (show u < g.w.img.top from by rw [hP.1.1.top]; exact hu)⟩

end View

section Inst

variable {L2 : Lim2} (M : LMap) (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)

/-- **`PinsCI.split` at `armsGeoM M O L i0` and `TG i0`**, from the outer areas' keep across a store step. -/
theorem split_geoM (hO : ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (i0 : StoreTImg) :
    ∀ (S B : BitVec 64) (σ : DS (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).C)
      (g : (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).G) (lo : BitVec 64),
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).LoOK g lo →
      ConLecheX86.F2.Prove.F9.PinsC.VHeldR (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0) S B σ g →
      ∃ (x : QX (ConLecheX86.F2.Compose.Values.ArmsGeoM.TG i0)) (F : SepProp),
        ((ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).V S B σ g ⊢ QCells x ∗ F) ∧
        x.S = S ∧ x.B = B ∧
        x.st = ConLecheX86.F2.Prove.F9.Arms.stOR (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0) σ ∧
        x.V = (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).fv σ g ∧ x.lo = lo ∧
        QRep x ∧ ((ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).Acc S B → QAcc x) ∧
        (∀ x' : QX (ConLecheX86.F2.Compose.Values.ArmsGeoM.TG i0), CheckStep x x' → QRep x' →
          ∃ g', (QCells x' ∗ F ⊢ (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).V S B σ g') ∧
            (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).Grows σ g σ g' ∧
            (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).fv σ g' =
              (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).fv σ g ∧
            (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).LoOK g' lo) ∧
        (∀ x' : QX (ConLecheX86.F2.Compose.Values.ArmsGeoM.TG i0), MakeStep x x' → QRep x' →
          ∃ g', (QCells x' ∗ F ⊢ (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).V S B
              (ConLecheX86.F2.Prove.F9.PinsC.withStR (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0) σ
                x'.st) g') ∧
            (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).Grows σ g
              (ConLecheX86.F2.Prove.F9.PinsC.withStR (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0) σ
                x'.st) g' ∧
            (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).fv
                (ConLecheX86.F2.Prove.F9.PinsC.withStR (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0) σ
                  x'.st) g' =
              (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).fv σ g ∧
            (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0).LoOK g' lo) := by
  intro S B σ g lo hlo hv
  have hlo' : LoOKW O g lo ∧ wTGeom i0 (show DG O from g).w.tv := hlo
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g := pureW_of_held O M hv
  obtain ⟨env, hokv⟩ := okv_of_pureW O M hP
  refine ⟨qxOf O i0 S B σ g env lo, frW O M S B σ g, ?_, rfl, rfl, rfl, rfl, rfl,
    qrep_of O M hP hlo'.1 hlo'.2 hokv, qacc_of O M hP, ?_, ?_⟩
  · show ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ⊢ _
    rw [vw_split O M i0 S B σ g env lo]
    exact pure_elim (fun _ => entails_refl _)
  · intro x' hc hq
    obtain ⟨g', h1, h2, h3, h4⟩ := close_check O M hP hlo'.1 hlo'.2 x' hc hq
    exact ⟨g', h1, h2, rfl, h3, h4⟩
  · intro x' hm hq
    obtain ⟨g', h1, h2, h3, h4⟩ := close_make O M hO hP hlo'.1 hlo'.2 x' hm hq
    exact ⟨g', h1, h2, rfl, h3, h4⟩

/-- **THE PINS' FACTS at the per-map `armsGeoM M O L i0` and `TG i0`** (`split`, the two liveness fields, `res`), from
the outer areas' keep across a store step alone; no bound of the map. -/
theorem pinsCI_geoM (hO : ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (i0 : StoreTImg) :
    ConLecheX86.F2.Prove.F9.PinsC.PinsCIR (ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0)
      (ConLecheX86.F2.Compose.Values.ArmsGeoM.TG i0) where
  split := split_geoM M O L hO i0
  live_mp := ConLecheX86.F2.Compose.Values.PinsCIWhole.live_mp_whole O L
  live_mpr := ConLecheX86.F2.Compose.Values.PinsCIWhole.live_mpr_whole O L
  res := fun _ _ _ _ hv env hokv _ => res_of_pureW O M (pureW_of_held O M hv) env hokv

end Inst

end ConLecheX86.F2.Compose.Values.PinsCIGeoM
