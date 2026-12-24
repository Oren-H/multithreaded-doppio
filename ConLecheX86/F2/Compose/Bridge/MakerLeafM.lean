import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.View ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge.MakerKnot (intern_at ext_of_intern storeStep_of_intern bvarOK_of_intern2)

namespace ConLecheX86.F2.Compose.Bridge.MakerLeafM

variable [XHost]

theorem leafMkLParamKM_of_mkLParamC (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hst : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } := ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, y.a.v⟩,
    BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he.1⟩
  · show _ ⊢ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗
      GenCells t.regs.r14.toBitVec y.x.tv.gen) ∗ _
    rw [h14, h15]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    xentU
  · exact ⟨⟨hso, hgen, hpay⟩, hlive, hdi⟩
  · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc y.x.tv.gen
    rw [h14, h15]
    exact ⟨hsa, hga⟩
  · intro s
    show GenMadePost2 _ _ _ [2] _ t s ∗ _ ⊢ _
    unfold GenMadePost2
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, hf, _hpad⟩ => ?_
    have hm' : y.σ.store.intern2 (.l (.param y.a.v)) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hext : y.σ.store.Ext st' := ext_of_intern hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_intern (v := .l (.param y.a.v)) hso hlive rfl hm' hf hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveL_of_internL hso.wf hm⟩,
      ⟨hso', ⟨bvarOK_of_intern2 hso.wf hbv (fun _ e => by cases e) hm', hgo', hpo'⟩,
        L.env_step henv hso hext hstep, L.h_step hh hext, ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl, (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ _ ⊢ _
      rw [h14, h15]
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      xentU
    · exact intern_at hst hset rfl hm'

end ConLecheX86.F2.Compose.Bridge.MakerLeafM
