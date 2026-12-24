import ConLecheX86.F2.Compose.F7Edges.F7Edges07Str
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.F7.Slc

open ConLecheX86.F2.Prove.View (WholeLaws)

variable [XHost]

theorem strLitKM_of_strLitC (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2)
    (hL : ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → LitResOK σ.store x.kept.lr)
    {entry : Int64} (h : strLitC.Meets 32 entry) {nd : Nat} (hnd : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.strLitK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hvs⟩, hrep, -, -, -, hstk⟩ := hargs
  obtain ⟨str, hstr⟩ := Option.isSome_iff_exists.mp hvs
  have hlr := hL y.fe y.x y.σ hrep
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, harea⟩ := hacc
  obtain ⟨hof, hcc, hnil, hol⟩ :=
    slotsOK_of_pins (a := ⟨y.σ.store, y.x.img, y.x.tv.gen, y.x.kept.lr, y.x.hs, y.a.v, str⟩) hh.bi
  obtain ⟨R, hR⟩ : ∃ R, ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept =
      (LitCell y.S y.x.kept.lr ∗ R) := by
    unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW
    exact ⟨_, ConLecheX86.Compose.Bridge.LitKnot.sep_fourth_front _ _ _ _ _⟩
  refine ⟨(⟨y.σ.store, y.x.img, y.x.tv.gen, y.x.kept.lr, y.x.hs, y.a.v, str⟩, y.lo),
    BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      R ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show _ ⊢ ((((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗
      GenCells t.regs.r14.toBitVec y.x.tv.gen) ∗ LitCell t.regs.r14.toBitVec y.x.kept.lr) ∗
      BihCells t.regs.r14.toBitVec y.x.hs) ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, h15]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept) ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    simp only [hR, BihCells, ConLecheX86.Compose.Bridge.LitKnot.words32_eq]
    xentU
  ·
    have hstk' : y.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hstk
    exact ⟨⟨⟨hso, hgen, hpay⟩, hlr, hh.bi.1, ⟨hof, hcc, hnil, hol⟩, hstr, hdi⟩,
      Nat.le_trans (Nat.add_le_add_left hnd _) hstk'⟩
  ·
    show (StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc y.x.tv.gen ∧
      RdOK (t.regs.r14.toBitVec + 8192#64) 16384) ∧ StackArea y.lo t.regs.rsp.toBitVec
    rw [h14, h15]
    have e4 : 4 * y.x.hs.length = 16384 := by rw [hh.bi.1]; rfl
    exact ⟨⟨hsa, hga, e4 ▸ hra⟩, harea⟩
  ·
    intro s
    show ((∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ g' : GenImg, _) ∗ _) ∗ _ ⊢ _
    rw [sepConj_assoc]
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hgo', hlr', hgr, hfresh, hgb, hgl⟩ => ?_
    have hext : y.σ.store.Ext st' := (strLitS_grows hso.wf hof hcc hnil hol hm).2.1
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hfresh (strLitS_kept hm)
        (strLitS_rstep hso.wf hof hcc hnil hol hm).2.2.2
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right
      { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
        ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, strLitS_liveE hso.wf hof hcc hnil hol hm⟩,
      ⟨hgo'.1, ⟨strLitS_bvar hso.wf hof hcc hnil hol hbv hm, hgo'.2.1, hgo'.2.2⟩,
        L.env_step henv hso hext hstep, L.h_step hh hext,
        (by first
          | exact ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
          | exact ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hext hstep)⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · show (((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        GenCells t.regs.r14.toBitVec g') ∗ LitCell t.regs.r14.toBitVec y.x.kept.lr) ∗
        BihCells t.regs.r14.toBitVec y.x.hs) ∗ _ ⊢ _
      rw [h14, h15]
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept) ∗
        ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      simp only [hR, BihCells, ConLecheX86.Compose.Bridge.LitKnot.words32_eq]
      xentU
    ·
      show (Red.strOf y.a.v >>= fun s => Red.strLitToCtorF2 s) y.σ = _
      rw [ConLecheX86.Prove.F7.RM.bind_ok (strOf_run' hstr)]
      exact ConLecheX86.F2.Prove.F7.Slc.strLitToCtor_eq hso.wf hof hcc hnil hol hm

theorem strLitKM_of_strLitC_tier (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (h : strLitC.Meets 32 (Kraken.Labels.label! "str_lit_to_ctor")) {ns : Nat} (hns : 32 ≤ ns) :
    (ConLecheX86.F2.Prove.F7.strLitK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) ns).Meets 0
      (Kraken.Labels.label! "str_lit_to_ctor") :=
  strLitKM_of_strLitC M V.WL (fun _ _ _ hr => hr.2.2.2.2.2.lit.2) h hns

end ConLecheX86.F2.Prove.F7.Slc
