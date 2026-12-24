import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Compose.Bridge.EnvLinkW
import ConLecheX86.F2.Compose.Bridge.WkGen
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.InstListWEM
import ConLecheX86.F2.Compose.Bridge.OpenPisI
import ConLecheX86.F2.Compose.Bridge.OpenPisD
import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.F2.Prove.F11.G0.OpenPis
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Store.GenFixCuts2
import ConLecheX86.F2.Prove.Store.MkFVarFix2
import ConLecheX86.F2.Prove.Store.MkConstFix2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.F11.DreadSlotsEntry
import ConLecheX86.F2.Prove.F11.DreadSlotsLoop
import ConLecheX86.F2.Prove.F11.DreadSlotsPr
import ConLecheX86.F2.Prove.F11.DreadSlotsMs
import ConLecheX86.F2.Prove.F11.DreadSlotsFill
import ConLecheX86.F2.Prove.F11.DreadSlotsNext
import ConLecheX86.F2.Prove.Lvl.LeqFn
import ConLecheX86.F2.Prove.Lvl.LeqTop
import ConLecheX86.F2.Prove.Lvl.LeqRest1A
import ConLecheX86.F2.Prove.Lvl.LeqRest1B
import ConLecheX86.F2.Prove.Lvl.LeqRest2
import ConLecheX86.F2.Prove.Lvl.LeqImax2
import ConLecheX86.F2.Prove.Lvl.LeqImax3
import ConLecheX86.F2.Prove.Lvl.Split
import ConLecheX86.F2.Prove.Lvl.FlatMeets
import ConLecheX86.F2.Prove.Lvl.Nf.Top
import ConLecheX86.F2.Prove.F11.DreadMinorL
import ConLecheX86.F2.Prove.F11.DreadMinorN
import ConLecheX86.F2.Prove.F11.DreadReadREntry
import ConLecheX86.F2.Prove.F11.DreadReadRN
import ConLecheX86.F2.Prove.F11.DreadReadRLoop
import ConLecheX86.F2.Prove.F11.DreadReadRHd

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.View ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM

variable [XHost]

theorem leafMkFVarIK_of_mkFVarCM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hst : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } := ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨ve, hve⟩ := Option.isSome_iff_exists.mp hlive
  have hde : (y.σ.store.decodeE y.a.h).isSome := ConLecheX86.Link.decodeE_isSome_of_view hso.wf hve
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, y.a.i, y.a.h⟩,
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
  · exact ⟨⟨hso, hgen, hpay⟩, hde, hdi, hsi⟩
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
    have hm' : y.σ.store.intern2 (.e (.fvar y.a.i y.a.h)) = some (s.regs.rax.toBitVec.toNat, st') := (ConLecheX86.Link.mkFVar2_ok hm).2
    have hext : y.σ.store.Ext st' := ext_of_intern hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_intern (v := .e (.fvar y.a.i y.a.h)) hso hde rfl hm' hf hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 hso.wf hm'⟩,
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
    · exact fvar_at hst hset hm

end ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM

namespace ConLecheX86.F2.Compose.F11Edges.Part88c.PartRM

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

variable [XHost]

end ConLecheX86.F2.Compose.F11Edges.Part88c.PartRM

/-! ## `ib_open_pis`'s edge into `inst_list` and its closing, over the map -/

namespace ConLecheX86.F2.Compose.F11Edges.Part279.PartRM

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Compose.Bridge (freshT wTg dwT WkE)

variable [XHost]

theorem edge_ib_open_pis__inst_listM
    (T : ConLecheX86.F2.Prove.F11.TierI) (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (fe : EnvV) (σ0 : RState) (x0 : ConLecheX86.F2.Prove.F7.KImg T.V) (φ0 : Nat) (lim : BitVec 64)
    {nw dm : Nat} (hnw : 32 ≤ nw) (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us)
    (hm : ∀ (st0 : Store) (i0 : ConLecheX86.Prove.Store.StoreTImg) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (freshT (dwT (wTg i0)) st0) g) dm dd).Meets dd
        (Kraken.Labels.label! "inst_list")) :
    (@ConLecheX86.F2.Prove.F11.G0.instListWC _ RState T.I (WkE T fe σ0 x0 φ0 lim nw)).Meets 0
      (Kraken.Labels.label! "inst_list") :=
  ConLecheX86.F2.Compose.Bridge.instListWC_of_rangeC_EM T M L hV fe σ0 x0 φ0 lim hnw hdm hD hm

end ConLecheX86.F2.Compose.F11Edges.Part279.PartRM

namespace ConLecheX86.F2.Compose.Closed.Part279.PartRM

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Compose.Bridge (freshT wTg dwT WkE)

variable [XHost]

end ConLecheX86.F2.Compose.Closed.Part279.PartRM

/-! ## The two readers over the map, and on the version's text -/

namespace ConLecheX86.F2.Compose.Closed.PartRead.PartRM

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Compose.Closed

end ConLecheX86.F2.Compose.Closed.PartRead.PartRM

/-! Axiom lists, guarded. -/
