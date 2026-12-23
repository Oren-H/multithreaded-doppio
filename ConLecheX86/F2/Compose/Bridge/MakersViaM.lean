import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.M2c.Forms
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KnotWords)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.MakersViaM

variable [XHost]

/-- **`st_mk_const` at `KView.withEnv` of the map's whole view**: `st_mk_const`'s native contract gives
`major_to_ctor`'s knot form at the view over the map, for every stack need `nd`. -/
theorem mkConstK_withEnv_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.M2c.mkConstK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) nd).Meets 0
      entry := by
  rw [ConLecheX86.F2.Compose.Bridge.MakerKM.kv_wholeM M L]
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hdn, hdl⟩, hrep, -, -, -, -⟩ := hargs
  have hdw := ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L y.fe y.x y.σ hrep
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, y.a.n, y.a.us⟩,
    BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept ∗ KnotWords y.S y.lim y.φ y.e ∗
      emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he.1⟩
  ·
    show _ ⊢ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗ GenCells t.regs.r14.toBitVec y.x.tv.gen) ∗ _
    rw [h14, h15]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗
      emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    xentU
  ·
    exact ⟨⟨hso, hgen, hpay⟩, hdw, hdn, hdl, hdi, hsi⟩
  ·
    show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc y.x.tv.gen
    rw [h14, h15]
    exact ⟨hsa, hga⟩
  ·
    intro s
    show GenMadePost2 _ _ _ [2, 3] _ _ s ∗ _ ⊢ _
    unfold GenMadePost2
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, hf, _⟩ => ?_
    have hm' : y.σ.store.intern2 (.e (.const y.a.n y.a.us)) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hk : y.σ.store.KidsOK (.e (.const y.a.n y.a.us)) := ⟨hdn, hdl⟩
    have hext : y.σ.store.Ext st' := ConLecheX86.F2.Compose.Bridge.L10.ext_of_intern' hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.L10.storeStep_of_intern' hso hk rfl hm' hf hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, ConLecheX86.F2.Compose.Bridge.L10.liveE_of_internE hso.wf hm⟩,
      ⟨hso', ⟨ConLecheX86.F2.Compose.Bridge.L10.bvarOK_of_intern2 hso.wf hbv (fun _ e => by cases e) hm', hgo', hpo'⟩,
        L.env_step henv hso hext hstep, L.h_step hh hext,
        ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ _ ⊢ _
      rw [h14, h15]
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗
        emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      xentU
    ·
      show mkEF2 (.const y.a.n y.a.us) y.σ = _
      exact ConLecheX86.F2.Compose.Bridge.mkE_run
        ((ConLecheX86.Model.Store.internC2_fixed (v := .e (.const y.a.n y.a.us)) rfl).trans hm')

end ConLecheX86.F2.Compose.Bridge.MakersViaM
