import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)

namespace ConLecheX86.F2.Compose.Bridge.MkNatLitKM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

variable [XHost]

abbrev keptNoLitWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S k

omit [XHost] in
/-- **The kept cells over the map are the literal word and the frame**. -/
theorem keptCellsW_litM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k = (LitCell S k.lr ∗ keptNoLitWM M S k) := by
  unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW keptNoLitWM
  rw [sepConj_left_comm (LGCells S k.l), sepConj_left_comm (PairCells S k.p), sepConj_left_comm (XCells S k.x)]

section Twin
open X86WP.Mech ConLecheX86.Model.M3c
open ConLecheX86.Prove.F7 (LiveE KnotWords)
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

theorem mkNatLitK_of_mkNatLitCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (V : ConLecheX86.F2.Prove.F7.KView)
    (hV : V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hL : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      LitResOK σ.store x.kept.lr)
    {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkNatLitK V nd).Meets 0 entry := by
  subst hV
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, hdi, hrep, -, -, -, -⟩ := hargs
  have hlr := hL y.fe y.x y.σ hrep
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  have hv : y.a.v < 2 ^ 64 := hdi ▸ t.regs.rdi.toBitVec.isLt
  have hg : (Node.e (.natLit y.a.v)).chunk2 = false := by
    simp only [Node.chunk2, decide_eq_false_iff_not, Nat.not_le]; exact hv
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
    exact ⟨⟨hso, hgen, hpay⟩, hlr, hdi⟩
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
    have hm' : y.σ.store.intern2 (.e (.natLit y.a.v)) = some (s.regs.rax.toBitVec.toNat, st') := by
      rw [ConLecheX86.Model.Store.mkNatLitC2_small hv] at hm; exact hm
    have hk : y.σ.store.KidsOK (.e (.natLit y.a.v)) := trivial
    have hext : y.σ.store.Ext st' := ConLecheX86.F2.Compose.Bridge.MakerKnot.ext_of_intern hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.MakerKnot.storeStep_of_intern hso hk hg hm' hf hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_,
      ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 (v := .natLit y.a.v) hso.wf hm'⟩,
      ⟨hso', ⟨ConLecheX86.F2.Compose.Bridge.MakerKnot.bvarOK_of_intern2 hso.wf hbv (fun _ e => by cases e) hm',
        hgo', hpo'⟩,
        L.env_step henv hso hext hstep, L.h_step hh hext,
        ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, ⟨rfl, hgb, hgl⟩, rfl, rfl,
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
      show mkEF2 (.natLit y.a.v) y.σ = _
      first
      | exact ConLecheX86.Link.liftW_ok.mpr ⟨st', hm', rfl⟩
      | exact ConLecheX86.Link.liftW_ok.mpr ⟨st', (ConLecheX86.Model.Store.internC2_fixed hg).trans hm', rfl⟩

end Twin

end ConLecheX86.F2.Compose.Bridge.MkNatLitKM
