import ConLecheX86.F2.Compose.Bridge.MakerStr
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KnotWords)
open ConLecheX86.Compose.Bridge.MakerK (runW_of)

namespace ConLecheX86.F2.Compose.Bridge.MakerStrM

variable [XHost]

theorem mkNStrKM_of_mkNStrC (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.mkNStrK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hpn, hsn⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  obtain ⟨np, hnp⟩ := Option.isSome_iff_exists.mp hpn
  obtain ⟨sx, hsx⟩ := Option.isSome_iff_exists.mp hsn
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, y.a.p, y.a.s⟩,
    BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he.1⟩
  · show _ ⊢ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗ GenCells t.regs.r14.toBitVec y.x.tv.gen) ∗ _
    rw [h14, h15]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    xentU
  · exact ⟨⟨hso, hgen, hpay⟩, hpn, hsn, hdi, hsi⟩
  · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc y.x.tv.gen
    rw [h14, h15]
    exact ⟨hsa, hga⟩
  · intro s
    show GenMadePost2 _ _ _ [2] _ _ s ∗ _ ⊢ _
    unfold GenMadePost2
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, hf, _⟩ => ?_
    have hint : y.σ.store.intern2 (.n (.str y.a.p y.a.s)) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hk : y.σ.store.KidsOK (.n (.str y.a.p y.a.s)) := ⟨hpn, hsn⟩
    have hext : y.σ.store.Ext st' := (ConLecheX86.Link.intern2_spec hso.wf hk hint).2.1
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.MakerStr.storeStep_of_intern2 hso hk hint hf hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, ?_⟩,
      ⟨hso', ⟨hbv.of_intern2 hso.wf (fun _ e => by cases e) hint, hgo', hpo'⟩, L.env_step henv hso hext hstep,
        L.h_step hh hext, ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ _ ⊢ _
      rw [h14, h15]
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      xentU
    · show Red.runW (·.mkNStr2 y.a.p y.a.s) y.σ = _
      exact runW_of hm
    · show (Store.decodeN _ _).isSome = true
      rw [(ConLecheX86.Link.mkNStr2_spec hso.wf hnp hsx hm).2.2]
      rfl

theorem internStrKM_of_internStrC (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.internStrK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hlend : (X86WP.Heap.lendC ConLecheX86.F2.Prove.Store.InternStr.internStrC
      (fun x t => t.regs.rdi.toBitVec ↦ₛ x.bs)
      (fun x t => StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
        GenCells t.regs.r14.toBitVec x.g)
      (fun x t s => GenMadePost2 (x.st.internSC2 x.x) x.img x.g [] (placeU x.img.top (.s x.x)) t s)).Meets 0 entry :=
    X86WP.Heap.meets_lend h _ (fun x t => t.regs.rdi.toBitVec ↦ᵣ x.bs) _ _
      (fun _ _ => ConLecheX86.Compose.Bridge.MakerStr.lends_bytes _ _)
      (fun _ _ => by
        show _ ⊢ ConLecheX86.F2.Prove.Store.InternStr.internStrC.pre _ _
        simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC]
        exact Entails.of_eq (by ac_rfl))
      (fun _ _ _ => by
        show ConLecheX86.F2.Prove.Store.InternStr.internStrC.post _ _ _ ⊢ _
        simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC]
        exact Lend.post_keep_left _ _)
      (fun _ _ _ => ConLecheX86.F2.Compose.Bridge.MakerStr.genMadePost2_noRO _ _ _ _ _ _ _)
  refine Contract.Meets.refine hlend ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, hxa, -⟩ := hacc
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, y.a.x, ConLecheX86.Prove.F11.strBytes y.a.x⟩,
    BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept ∗ KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he.1⟩
  · show _ ⊢ ((t.regs.rdi.toBitVec ↦ₛ ConLecheX86.Prove.F11.strBytes y.a.x) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗
        GenCells t.regs.r14.toBitVec y.x.tv.gen)) ∗ _
    rw [h14, h15, hdi]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗
      (y.a.p ↦ₛ ConLecheX86.Prove.F11.strBytes y.a.x) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    xentU
  · exact ⟨⟨hso, hgen, hpay⟩, rfl, by rw [hsi]⟩
  · refine ⟨?_, hga, ?_⟩
    · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img
      rw [h14, h15]
      exact hsa
    · show RdOK t.regs.rdi.toBitVec (ConLecheX86.Prove.F11.strBytes y.a.x).length
      rw [hdi]
      exact hxa
  · intro s
    show ((_ ↦ₛ _) ∗ GenMadePost2 _ _ _ [] _ _ s) ∗ _ ⊢ _
    unfold GenMadePost2
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc, sepConj_assoc, sepConj_left_comm]
    refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, _, _⟩ => ?_
    have hint : y.σ.store.internSC2 y.a.x = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hext : y.σ.store.Ext st' := (ConLecheX86.Link.internSC2_spec hso.wf hint).2.1
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.MakerStr.storeStep_of_internSC2 hso hint hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨runW_of hint, ⟨rfl, ?_⟩,
      ⟨hso', ⟨ConLecheX86.F2.Compose.Bridge.B11.bvarOK_of_genMake hso.wf hbv (fun _ e => by cases e)
          (ConLecheX86.F2.Compose.Bridge.B11.GenMake.of_internC2 (v := .s y.a.x) hint), hgo', hpo'⟩,
        L.env_step henv hso hext hstep, L.h_step hh hext, ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · show _ ⊢ (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B _ ∗ _ ∗ _ ∗ _)
      rw [h14, h15, hdi]
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗
        (y.a.p ↦ₛ ConLecheX86.Prove.F11.strBytes y.a.x) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      xentU
    · show (Store.decodeS _ _).isSome = true
      rw [(ConLecheX86.Link.internSC2_spec hso.wf hint).2.2]
      rfl

end ConLecheX86.F2.Compose.Bridge.MakerStrM
