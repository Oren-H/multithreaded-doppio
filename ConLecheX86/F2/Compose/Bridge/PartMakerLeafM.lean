import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.LeafMakersA
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.View ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.View
variable [XHost]

theorem leafMkSortK_of_mkSortCM {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hst : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } := ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  have hdl : (y.σ.store.decodeL y.a.v).isSome := ConLecheX86.Compose.Bridge.decodeL_of_liveL hso.wf hlive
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
  · exact ⟨⟨hso, hgen, hpay⟩, hdl, hdi⟩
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
    have hm' : y.σ.store.intern2 (.e (.sort y.a.v)) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hext : y.σ.store.Ext st' := ext_of_intern hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_intern (v := .e (.sort y.a.v)) hso hdl rfl hm' hf hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 hso.wf hm⟩,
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

theorem mkConstK_of_mkConstCM {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.mkConstK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hst : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } := ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hdn, hdl⟩, hrep, -, -, -, -⟩ := hargs
  have hdw := hD y.fe y.x y.σ hrep
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, y.a.n, y.a.us⟩,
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
  · exact ⟨⟨hso, hgen, hpay⟩, hdw, hdn, hdl, hdi, hsi⟩
  · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc y.x.tv.gen
    rw [h14, h15]
    exact ⟨hsa, hga⟩
  · intro s
    show GenMadePost2 _ _ _ [2, 3] _ t s ∗ _ ⊢ _
    unfold GenMadePost2
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, hf, _hpad⟩ => ?_
    have hm' : y.σ.store.intern2 (.e (.const y.a.n y.a.us)) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hext : y.σ.store.Ext st' := ext_of_intern hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_intern (v := .e (.const y.a.n y.a.us)) hso ⟨hdn, hdl⟩ rfl hm' hf hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 hso.wf hm⟩,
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

theorem mkConstK_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 entry) (nd : Nat) : (ConLecheX86.F2.Prove.F11.mkConstK T nd).Meets 0 entry :=
  mkConstK_of_mkConstCM M L T hV (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L) h nd

end ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM

namespace ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
variable [XHost]

theorem leafMkPiK_of_mkPiCM {L2 : ConLecheX86.Model.Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.mkPiK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hst : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } :=
    ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hla, hlb⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  refine ⟨⟨y.σ.store, y.x.img, y.a.a, y.a.b⟩,
    BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial, ?_⟩
  · show _ ⊢ StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗ _
    rw [h14, h15]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    xentU
  · exact ⟨hso, ConLecheX86.Compose.Bridge.LeafMakersA.liveE_decodes hso.wf hla,
      ConLecheX86.Compose.Bridge.LeafMakersA.liveE_decodes hso.wf hlb, hdi, hsi⟩
  · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img
    rw [h14, h15]
    exact hsa
  · intro s
    show (∃∗ st' : Store, ∃∗ img' : StoreImg2,
        ⌜y.σ.store.mkForallE2 y.a.a y.a.b = some (s.regs.rax.toBitVec.toNat, st') ∧
          StoreImgOK2 st' img' ∧ Grow2 y.x.img img'⌝ ∗
        StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img') ∗ _ ⊢ _
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgr⟩ => ?_
    have hm' : y.σ.store.intern2 (.e (.forallE y.a.a y.a.b)) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hk : y.σ.store.KidsOK (.e (.forallE y.a.a y.a.b)) :=
      ⟨ConLecheX86.Compose.Bridge.LeafMakersA.liveE_decodes hso.wf hla,
        ConLecheX86.Compose.Bridge.LeafMakersA.liveE_decodes hso.wf hlb⟩
    have hext : y.σ.store.Ext st' := ConLecheX86.F2.Compose.Bridge.MakerKnot.ext_of_intern hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.MakerKnot.storeStep_of_intern hso hk rfl hm'
        (fun w hw => by simp [ConLecheX86.F2.Prove.F7.cacheWords2, Node.small] at hw) hgr
    have hok' : storeT2.ok st' img' y.x.tv := storeT2_keep.pi hm hso hso' hgr ⟨hbv, hgen, hpay⟩
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', y.x.tv, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_,
      ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 hso.wf hm⟩,
      ⟨hso', hok', L.env_step henv hso hext hstep, L.h_step hh hext, ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · show StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ _ ⊢ _
      rw [h14, h15]
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗
        ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      xentU
    · exact intern_at hst hset hm'
  · exact fun a s he => ⟨by rw [he.1]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted,
      he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩

end ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM
