import ConLecheX86.F2.Compose.Bridge.MakerLListX
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.F2.Compose.Bridge.MakerLListX (envCells_u32s envAcc_rdOK)
open ConLecheX86.Compose.Bridge.MakerLListX (liveL_of_decodeL)

namespace ConLecheX86.F2.Compose.Bridge.MakerLListXM

variable [XHost]

/-! ## The bridge at a small map -/

theorem mkLListXK_of_mkLListCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Iota.PA.mkLListXK T L nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hst : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } :=
    ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, -, -, -, -⟩, hxarg⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, hxa, -⟩ := hacc
  have hlt : ∀ u ∈ y.a.hs, u < 2 ^ 32 := fun u hu =>
    ConLecheX86.Compose.Bridge.LeafMakersA.liveL_lt32 hso.wf (liveL_of_decodeL (hlive u hu))
  have hmap : (ConLecheX86.Prove.F11.Leaf.u32s y.a.hs).map (·.toNat) = y.a.hs :=
    ConLecheX86.Compose.Bridge.LeafMakersA.u32s_toNat _ hlt
  have hnargs : GenImgsOK2 y.σ.store y.x.img y.x.tv.gen ∧
      (∀ hh ∈ ConLecheX86.Prove.F11.Leaf.u32s y.a.hs, (y.σ.store.decodeL hh.toNat).isSome) ∧
      t.regs.rsi.toBitVec.toNat = (ConLecheX86.Prove.F11.Leaf.u32s y.a.hs).length := by
    refine ⟨⟨hso, hgen, hpay⟩, ?_, ?_⟩
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      show (y.σ.store.decodeL (BitVec.ofNat 32 w).toNat).isSome
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt w hw)]
      exact hlive w hw
    · show t.regs.rsi.toBitVec.toNat = (y.a.hs.map (BitVec.ofNat 32)).length
      rw [List.length_map]; exact hsi
  have hsacc : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img := by rw [h14, h15]; exact hsa
  simp only [ConLecheX86.F2.Prove.F11.Iota.PA.mkLListXK, ConLecheX86.Prove.F11.Leaf.xa]
  cases hloc : y.a.loc with
  | own =>
    simp only [hloc] at hxa
    simp only [hloc, ConLecheX86.F2.Prove.F7.rmC]
    refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, ConLecheX86.Prove.F11.Leaf.u32s y.a.hs⟩,
      BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).keptCells y.S y.B y.x.kept ∗
        ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, hnargs, ?_, ?_,
      fun _ _ => trivial, fun _ _ he => he.1⟩
    · show _ ⊢ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗
        GenCells t.regs.r14.toBitVec y.x.tv.gen ∗
        ConLecheX86.Prove.Store.pointsToWords32 t.regs.rdi.toBitVec (ConLecheX86.Prove.F11.Leaf.u32s y.a.hs)) ∗ _
      rw [h14, h15, hdi]
      show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).keptCells y.S y.B y.x.kept) ∗
        ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
        ConLecheX86.Prove.F11.IbList y.a.p (ConLecheX86.Prove.F11.Leaf.u32s y.a.hs) ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
      rw [ConLecheX86.Compose.Bridge.LeafMakersA.ibList_eq]
      xentU
    · refine ⟨hsacc, hga, ?_⟩
      show RdOK t.regs.rdi.toBitVec (4 * (y.a.hs.map (BitVec.ofNat 32)).length)
      rw [hdi, List.length_map]
      exact hxa
    · intro s
      show (GenMadePost2 _ _ _ [] _ _ s ∗ _) ∗ _ ⊢ _
      rw [sepConj_assoc]
      unfold GenMadePost2
      simp only [sepExists_sepConj_left]
      refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
        Entails.sepExists_elim fun g' => ?_
      rw [sepConj_assoc]
      refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, _hf, _hpad⟩ => ?_
      rw [hmap] at hm
      have hm' : y.σ.store.internC2 (.ls y.a.hs) = some (s.regs.rax.toBitVec.toNat, st') := hm
      have hext : y.σ.store.Ext st' := ConLecheX86.F2.Compose.Bridge.MakerKnot.ext_of_internC2 hso.wf hm'
      have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
        ConLecheX86.F2.Compose.Bridge.MakerKnot.storeStep_of_internC2 hso hm'
          (fun w hw => by
            unfold ConLecheX86.F2.Prove.F7.cacheWords2 at hw
            split at hw <;> simp [ConLecheX86.Prove.F7.cacheWords] at hw)
          hgr hso'.wf
      refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
        (Entails.sepExists_right
          (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
            ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW))
        (Entails.sepExists_right y.φ ?_)))
      refine entails_trans ?_ (pure_intro ⟨?_,
        ⟨rfl, ConLecheX86.F2.Compose.Bridge.LeafMakersA.liveLs_of_internC2 hso.wf hso'.wf hm'⟩,
        ⟨hso', ⟨ConLecheX86.F2.Compose.Bridge.MakerKnot.bvarOK_of_internC2 hso.wf hbv (fun _ e => by cases e) hm',
            hgo', hpo'⟩,
          LW.env_step henv hso hext hstep, LW.h_step hh hext, ConLecheX86.F2.Prove.View.WholeM.kept_stepM M LW hkept hso hext hstep⟩,
        ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
          (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).keptGeom_refl _⟩,
        hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
      · show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
          (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).envCells y.S y.B y.x.env ∗
          ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).keptCells y.S y.B y.x.kept) ∗
          ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
          ConLecheX86.Prove.F11.IbList y.a.p (ConLecheX86.Prove.F11.Leaf.u32s y.a.hs) ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
        rw [ConLecheX86.Compose.Bridge.LeafMakersA.ibList_eq]
        show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ _ ⊢ _
        rw [h14, h15, hdi]
        xentU
      · exact ConLecheX86.F2.Compose.Bridge.LeafMakersA.intern_atC2 hst hset hm'
  | env =>
    simp only [hloc] at hxarg
    simp only [hloc, ConLecheX86.F2.Prove.F7.rmC]
    have hrepE : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img (L.img y.x.env) :=
      L.ok y.fe y.σ.store y.x.img y.x.env henv
    have haccE : EnvAcc (L.img y.x.env) := L.acc y.S y.B y.x.env hea
    have hu : ConLecheX86.F2.Prove.F11.Iota.PA.EnvU32At (L.img y.x.env) y.a.p y.a.hs := hxarg
    obtain ⟨G, hG⟩ := envCells_u32s y.S (L.img y.x.env) y.a.p y.a.hs hrepE.et_le hrepE.rt_le hu
    have hcells : (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).envCells y.S y.B y.x.env =
        ConLecheX86.Prove.Store.pointsToWords32 y.a.p (ConLecheX86.Prove.F11.Leaf.u32s y.a.hs) ∗ G := by
      rw [L.cells y.S y.B y.x.env, hG, ← ConLecheX86.Compose.Bridge.LeafMakersA.ibList_eq]
    have hrd : RdOK y.a.p (4 * y.a.hs.length) :=
      envAcc_rdOK (L.img y.x.env) y.a.p y.a.hs hrepE.et_le hrepE.rt_le haccE hu
    refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, ConLecheX86.Prove.F11.Leaf.u32s y.a.hs⟩,
      BvarCells y.S y.x.tv.bv ∗ G ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).keptCells y.S y.B y.x.kept ∗
        ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, hnargs, ?_, ?_,
      fun _ _ => trivial, fun _ _ he => he.1⟩
    · show _ ⊢ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗
        GenCells t.regs.r14.toBitVec y.x.tv.gen ∗
        ConLecheX86.Prove.Store.pointsToWords32 t.regs.rdi.toBitVec (ConLecheX86.Prove.F11.Leaf.u32s y.a.hs)) ∗ _
      rw [h14, h15, hdi]
      show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).keptCells y.S y.B y.x.kept) ∗
        ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
      rw [hcells]
      xentU
    · refine ⟨hsacc, hga, ?_⟩
      show RdOK t.regs.rdi.toBitVec (4 * (y.a.hs.map (BitVec.ofNat 32)).length)
      rw [hdi, List.length_map]
      exact hrd
    · intro s
      show (GenMadePost2 _ _ _ [] _ _ s ∗ _) ∗ _ ⊢ _
      rw [sepConj_assoc]
      unfold GenMadePost2
      simp only [sepExists_sepConj_left]
      refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
        Entails.sepExists_elim fun g' => ?_
      rw [sepConj_assoc]
      refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, _hf, _hpad⟩ => ?_
      rw [hmap] at hm
      have hm' : y.σ.store.internC2 (.ls y.a.hs) = some (s.regs.rax.toBitVec.toNat, st') := hm
      have hext : y.σ.store.Ext st' := ConLecheX86.F2.Compose.Bridge.MakerKnot.ext_of_internC2 hso.wf hm'
      have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
        ConLecheX86.F2.Compose.Bridge.MakerKnot.storeStep_of_internC2 hso hm'
          (fun w hw => by
            unfold ConLecheX86.F2.Prove.F7.cacheWords2 at hw
            split at hw <;> simp [ConLecheX86.Prove.F7.cacheWords] at hw)
          hgr hso'.wf
      refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
        (Entails.sepExists_right
          (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
            ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW))
        (Entails.sepExists_right y.φ ?_)))
      refine entails_trans ?_ (pure_intro ⟨?_,
        ⟨rfl, ConLecheX86.F2.Compose.Bridge.LeafMakersA.liveLs_of_internC2 hso.wf hso'.wf hm'⟩,
        ⟨hso', ⟨ConLecheX86.F2.Compose.Bridge.MakerKnot.bvarOK_of_internC2 hso.wf hbv (fun _ e => by cases e) hm',
            hgo', hpo'⟩,
          LW.env_step henv hso hext hstep, LW.h_step hh hext, ConLecheX86.F2.Prove.View.WholeM.kept_stepM M LW hkept hso hext hstep⟩,
        ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
          (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).keptGeom_refl _⟩,
        hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
      · show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
          (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).envCells y.S y.B y.x.env ∗
          ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          (ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW).keptCells y.S y.B y.x.kept) ∗
          ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
        rw [hcells]
        show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ _ ⊢ _
        rw [h14, h15, hdi]
        xentU
      · exact ConLecheX86.F2.Compose.Bridge.LeafMakersA.intern_atC2 hst hset hm'

end ConLecheX86.F2.Compose.Bridge.MakerLListXM
