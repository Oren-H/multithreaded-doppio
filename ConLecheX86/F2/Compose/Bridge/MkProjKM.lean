import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KnotWords HNH)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge.L10
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Bridge.L10M

variable [XHost]

theorem declWordOK_wholeM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      DeclWordOK2 σ.store x.img.us :=
  fun fe x σ h => (show ConLecheX86.F2.Prove.F7.EnvOKW fe σ.store x.img x.env from h.2.2.1).decls

theorem mkProjK_of_mkProjCM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      DeclWordOK2 σ.store x.img.us)
    {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkProjK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hdn, hle⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  obtain ⟨ve, hve⟩ := Option.isSome_iff_exists.mp hle
  have hde : (y.σ.store.decodeE y.a.e).isSome := ConLecheX86.Link.decodeE_isSome_of_view hso.wf hve
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, y.a.s, y.a.i, y.a.e⟩,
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
    exact ⟨⟨hso, hgen, hpay⟩, hD y.fe y.x y.σ ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩, hdn, hde, hdi, hsi, hdx⟩
  ·
    show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc y.x.tv.gen
    rw [h14, h15]
    exact ⟨hsa, hga⟩
  ·
    intro s
    show GenMadePost2 _ _ _ [2] _ _ s ∗ _ ⊢ _
    unfold GenMadePost2
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, hf, _⟩ => ?_
    have hm' : y.σ.store.intern2 (.e (.proj y.a.s y.a.i y.a.e)) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hk : y.σ.store.KidsOK (.e (.proj y.a.s y.a.i y.a.e)) := ⟨hdn, hde⟩
    have hext : y.σ.store.Ext st' := ext_of_intern' hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_intern' hso hk rfl hm' hf hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, ConLecheX86.F2.Compose.Bridge.L10.liveE_of_internE hso.wf hm⟩,
      ⟨hso', ⟨bvarOK_of_mkProj2 hso.wf hbv hm, hgo', hpo'⟩, L.env_step henv hso hext hstep, L.h_step hh hext,
        ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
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
      show mkEF2 (.proj y.a.s y.a.i y.a.e) y.σ = _
      exact ConLecheX86.F2.Compose.Bridge.mkE_run
        ((ConLecheX86.Model.Store.internC2_fixed (v := .e (.proj y.a.s y.a.i y.a.e)) rfl).trans hm')

theorem mkProjK_wholeM (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkProjK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry :=
  mkProjK_of_mkProjCM M L (declWordOK_wholeM M L) h nd

end ConLecheX86.F2.Compose.Bridge.L10M
