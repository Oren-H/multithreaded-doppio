import ConLecheX86.F2.Compose.Bridge.MakerBigNat
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Compose.Bridge.MakerK
import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.Prove.View.WholeM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KnotWords)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.MakerBigNatM

variable [XHost]

omit [XHost] in
/-- **`S_LIT_RES` out of the kept tables' cells over the map**, the rest left abstract (`R`). -/
theorem keptCellsW_litOutM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64)
    (k : ConLecheX86.F2.Prove.View.KeptW) :
    ∃ R : SepProp, ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k = (LitCell S k.lr ∗ R) := by
  have h : ∀ a b c d r : SepProp, (a ∗ b ∗ c ∗ d ∗ r) = (d ∗ a ∗ b ∗ c ∗ r) := by
    intro a b c d r
    rw [sepConj_left_comm c d r, sepConj_left_comm b d (c ∗ r),
      sepConj_left_comm a d (b ∗ c ∗ r)]
  unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW
  exact ⟨_, h _ _ _ _ _⟩

theorem mkBigNatK_of_mkBigNatCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hL : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      LitResOK σ.store x.kept.lr)
    {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkBigNatK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry := by
  refine Contract.Meets.refine (ConLecheX86.F2.Compose.Bridge.MakerKnot.mkBigNat_lend h) ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi⟩, hrep, -, -, -, -⟩ := hargs
  have hlr := hL y.fe y.x y.σ hrep
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, hrd, -⟩ := hacc
  obtain ⟨Rk, hRk⟩ := keptCellsW_litOutM M y.S y.B y.x.kept
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, y.a.ls, y.x.kept.lr⟩,
    BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      Rk ∗
      KnotWords y.S y.lim y.φ y.e ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat),
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he.1⟩
  · show _ ⊢ ((t.regs.rdi.toBitVec ↦₆₄* y.a.ls) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗ GenCells t.regs.r14.toBitVec y.x.tv.gen) ∗
        LitCell t.regs.r14.toBitVec y.x.kept.lr)) ∗ _
    rw [h14, h15, hdi]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept) ∗
      KnotWords y.S y.lim y.φ y.e ∗ (y.a.buf ↦₆₄* y.a.ls) ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    rw [hRk]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  · exact ⟨⟨hso, hgen, hpay⟩, hlr, hsi⟩
  · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc y.x.tv.gen ∧
      RdOK t.regs.rdi.toBitVec (8 * y.a.ls.length)
    rw [h14, h15, hdi]
    exact ⟨hsa, hga, hrd⟩
  · intro s
    show ((t.regs.rdi.toBitVec ↦₆₄* y.a.ls) ∗ (GenMadePost2 _ _ _ [2] _ _ s ∗ LitCell t.regs.r14.toBitVec y.x.kept.lr)) ∗
      _ ⊢ _
    refine entails_trans (Q := GenMadePost2 (y.σ.store.mkNatLitC2 (limbVal y.a.ls)) y.x.img y.x.tv.gen [2]
        (placeU y.x.img.top (.e (.natLit (limbVal y.a.ls)))) t s ∗
      (((t.regs.rdi.toBitVec ↦₆₄* y.a.ls) ∗ LitCell t.regs.r14.toBitVec y.x.kept.lr) ∗
      (BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        Rk ∗
        KnotWords y.S y.lim y.φ y.e ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)))) (X86WP.Heap.Entails.of_eq (by ac_rfl)) ?_
    unfold GenMadePost2
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, hf, _⟩ => ?_
    have hm' : y.σ.store.internC2 (.e (.natLit (limbVal y.a.ls))) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hext : y.σ.store.Ext st' := ConLecheX86.F2.Compose.Bridge.MakerKnot.ext_of_internC2 hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.MakerKnot.storeStep_of_internC2 (hok := hso) (hwf' := hso'.wf) (hint := hm') (hf := fun w hw => hf w (by
        simp only [ConLecheX86.F2.Prove.F7.cacheWords2] at hw
        split at hw
        · exact absurd hw (by simp)
        · simpa [ConLecheX86.Prove.F7.cacheWords] using hw)) (hgr := hgr)
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE hso.wf hm⟩,
      ⟨hso', ⟨ConLecheX86.F2.Prove.PinsC16.bvarOK_of_internC2 hso.wf hbv (fun _ e => by cases e) hm', hgo', hpo'⟩,
        L.env_step henv hso hext hstep, L.h_step hh hext,
        ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ _ ⊢ _
      rw [h14, h15, hdi]
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept) ∗
        KnotWords y.S y.lim y.φ y.e ∗ (y.a.buf ↦₆₄* y.a.ls) ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      rw [hRk]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl)
    · show ConLecheX86.Model.M3c.mkNatLitHMkF2 (limbVal y.a.ls) y.σ = _
      unfold ConLecheX86.Model.M3c.mkNatLitHMkF2 ConLecheX86.Model.mkEMkF2
      exact ConLecheX86.Link.liftW_ok.mpr ⟨st', hm, rfl⟩

theorem mkBigNatK_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hL : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      LitResOK σ.store x.kept.lr)
    {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkBigNatK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 entry :=
  mkBigNatK_of_mkBigNatCM M L hL h nd

end ConLecheX86.F2.Compose.Bridge.MakerBigNatM
