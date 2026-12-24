import ConLecheX86.F2.Compose.Bridge.MkNatLitKM
import ConLecheX86.F2.Prove.Store.GenMkByteLit2
import ConLecheX86.F2.Prove.F7.ByteLit.Callees

open Kraken.X64

open X86WP X86WP.Heap SepProp X86WP.Mech
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.Prove.F7 (LiveE KnotWords)
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.MkByteLitKM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View
open ConLecheX86.F2.Compose.Bridge.MkNatLitKM (keptNoLitWM)

variable [XHost]

/-- **`st_mk_bytelit` as a callee on the knot**, at the whole view over the map `M`, given that the kept word
`S_LIT_RES` stands for the store's literal flags at every image of the knot (`hL`). -/
theorem mkByteLitK_of_mkByteLitCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (V : ConLecheX86.F2.Prove.F7.KView)
    (hV : V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hL : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      LitResOK σ.store x.kept.lr)
    {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkByteLit.mkByteLitC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkByteLitK V nd).Meets 0 entry := by
  subst hV
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, -, -, -, -⟩ := hargs
  have hlr := hL y.fe y.x y.σ hrep
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  have hb : (y.σ.store.decodeB y.a.v).isSome := hlive
  have hg : (Node.e (.strLit (y.a.v + byteMark))).chunk2 = false := rfl
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, y.a.v, y.x.kept.lr⟩,
    BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      keptNoLitWM M y.S y.x.kept ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he.1⟩
  ·
    show _ ⊢ ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗
      GenCells t.regs.r14.toBitVec y.x.tv.gen) ∗ LitCell t.regs.r14.toBitVec y.x.kept.lr) ∗ _
    rw [h14, h15]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW
    xentU
  ·
    exact ⟨⟨hso, hgen, hpay⟩, hlr, hb, hdi⟩
  ·
    show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∧ GenAcc y.x.tv.gen
    rw [h14, h15]
    exact ⟨hsa, hga⟩
  ·
    intro s
    show (GenMadePost2 _ _ _ [2] _ _ s ∗ LitCell t.regs.r14.toBitVec y.x.kept.lr) ∗ _ ⊢ _
    unfold GenMadePost2
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun g' => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun ⟨hm, hso', hgo', hpo', hgr, hgb, hgl, hf, _⟩ => ?_
    have hm' : y.σ.store.intern2 (.e (.strLit (y.a.v + byteMark))) = some (s.regs.rax.toBitVec.toNat, st') := hm
    obtain ⟨b, hbd⟩ := Option.isSome_iff_exists.mp hb
    have hk : y.σ.store.KidsOK (.e (.strLit (y.a.v + byteMark))) := ConLecheX86.Link.kidsOK_byteLit hbd
    have hext : y.σ.store.Ext st' := ConLecheX86.F2.Compose.Bridge.MakerKnot.ext_of_intern hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.MakerKnot.storeStep_of_intern hso hk hg hm' hf hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_,
      ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 (v := .strLit (y.a.v + byteMark)) hso.wf hm'⟩,
      ⟨hso', ⟨ConLecheX86.F2.Compose.Bridge.MakerKnot.bvarOK_of_intern2 hso.wf hbv (fun _ e => by cases e) hm',
        hgo', hpo'⟩,
        L.env_step henv hso hext hstep, L.h_step hh hext,
        ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptGeom_refl _⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗
        LitCell t.regs.r14.toBitVec y.x.kept.lr ∗ _ ⊢ _
      rw [h14, h15]
      show _ ⊢ (StoreCells2 y.B y.S img' ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S g') ∗
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
        ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW
      xentU
    ·
      show mkEF2 (.strLit (y.a.v + byteMark)) y.σ = _
      exact ConLecheX86.Link.liftW_ok.mpr ⟨st', hm', rfl⟩

end ConLecheX86.F2.Compose.Bridge.MkByteLitKM
