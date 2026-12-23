import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.F2.Compose.Placed3C16.Part2
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.CutTieC16
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.M1.LinkIntern
import ConLecheX86.M2.ResOK
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Compose.Bridge.LeafMakersAM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Store.MkLListFull2
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KnotWords)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.MakerKnot.MAt95

theorem node_of_intern2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) : st'.node? h = some v := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (hwf.index v h).mp hidx
  · exact ConLecheX86.Link.addNode2_node_place st v

theorem liveL_of_intern2 {st st' : Store} {v : NodeL} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 (.l v) = some (h, st')) : ConLecheX86.Prove.F11.Leaf.LiveL st' h := by
  unfold ConLecheX86.Prove.F11.Leaf.LiveL
  rw [ConLecheX86.Link.viewL_of_node (node_of_intern2 hwf hi)]
  rfl

/-- An `intern2` grows the store. -/
theorem ext_of_intern2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hint : st.intern2 v = some (h, st')) : st.Ext st' := by
  rcases ConLecheX86.Link.intern2_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact ConLecheX86.Link.addNode2_ext hwf v

/-- An intern's store step, second form, for a node of a fixed kind whose kids decode. -/
theorem storeStep_of_intern2 {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hok : StoreImgOK2 st img) (hk : st.KidsOK v) (hg : v.chunk2 = false) (hint : st.intern2 v = some (h, st'))
    (hf : ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 v, Fresh02 img img' h w) (hgr : Grow2 img img') :
    ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img' := by
  have hfl := ConLecheX86.Link.Kept.intern_fieldsF2 hint
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2, ConLecheX86.Prove.View.storeStepR_intern2 hok.wf hk hg hint⟩
  intro g ent hg' hn w hw
  rcases ConLecheX86.Link.intern2_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg'] at hn; exact absurd hn (by simp)
  · rw [ConLecheX86.Link.addNode2_nodes] at hg'
    split at hg'
    · rename_i htop
      subst htop
      cases hg'
      exact hf w hw (by rw [hok.top]; exact top_le_place _ _)
    · rw [hg'] at hn; exact absurd hn (by simp)

/-- An `intern2` of a node that is not a bvar node keeps the bvar table's view. -/
theorem bvarOK_of_intern2 {st st' : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) {v : Node}
    (hv : ∀ i, v ≠ .e (.bvar i)) {h : Handle} (hi : st.intern2 v = some (h, st')) : BvarOK st' b := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact hb
  · have hX := ConLecheX86.Link.addNode2_ext hwf v
    refine ⟨hb.len, fun i hi hs => hX.node? (hb.sound i hi hs), fun g i hg => ?_⟩
    rw [ConLecheX86.Link.addNode2_node?] at hg
    split at hg
    · exact absurd (Option.some.inj hg) (hv i)
    · exact hb.complete g i hg

/-- The tier's `internLNodeF2 v` runs with the store's `intern2` answer, the state's store replaced. -/
theorem internLNode_run {I : IndCtx RState} (hst : ∀ s, I.store s = s.store)
    (hset : ∀ s st, I.setStore s st = { s with store := st }) {σ : RState} {v : NodeL} {h : Handle}
    {st' : Store} (hm : σ.store.intern2 (.l v) = some (h, st')) :
    (@internLNodeF2 RState I v) σ = .ok (h, { σ with store := st' }) := by
  show (@internF2 RState I (.l v)) σ = _
  simp only [internF2, getStore, setStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    modify, modifyGet, MonadStateOf.modifyGet, hst, hset, Pure.pure, StateT.pure, Except.pure, Except.bind]
  rw [hm]
  rfl

variable [XHost]

theorem leafMkLParamK_of_mkLParamC (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hst : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } :=
    ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hso, ⟨hbv, hgen, hpay⟩, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, ⟨hba, hga⟩, hea, hra, hka⟩, -, -⟩ := hacc
  refine ⟨⟨y.σ.store, y.x.img, y.x.tv.gen, y.a.v⟩,
    BvarCells y.S y.x.tv.bv ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept ∗ KnotWords y.S y.lim y.φ y.e ∗
      emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he.1⟩
  · show _ ⊢ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img ∗ GenCells t.regs.r14.toBitVec y.x.tv.gen) ∗ _
    rw [h14, h15]
    show (StoreCells2 y.B y.S y.x.img ∗ (BvarCells y.S y.x.tv.bv ∗ GenCells y.S y.x.tv.gen) ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).envCells y.S y.B y.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗ KnotWords y.S y.lim y.φ y.e ∗
      emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    xentU
  · exact ⟨⟨hso, hgen, hpay⟩, hlive, hdi⟩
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
    have hm' : y.σ.store.intern2 (.l (.param y.a.v)) = some (s.regs.rax.toBitVec.toNat, st') := hm
    have hext : y.σ.store.Ext st' := ext_of_intern2 hso.wf hm'
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_intern2 hso (show y.σ.store.KidsOK (.l (.param y.a.v)) from hlive) rfl hm' hf hgr
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right
        (⟨img', ⟨y.x.tv.bv, g'⟩, y.x.env, y.x.kept, y.x.hs⟩ :
          ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, liveL_of_intern2 hso.wf hm'⟩,
      ⟨hso', ⟨bvarOK_of_intern2 hso.wf hbv (fun _ e => by cases e) hm', hgo', hpo'⟩,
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
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells y.S y.B y.x.kept) ∗
        KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
      xentU
    · exact internLNode_run hst hset hm'

end ConLecheX86.F2.Compose.Bridge.MakerKnot.MAt95

namespace ConLecheX86.F2.Compose.Bridge.LeafMakersA.MAt95

variable [XHost]

theorem leafMkLListK_of_mkLListC (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {entry : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.mkLListK T nd).Meets 0 entry :=
  ConLecheX86.F2.Compose.Bridge.LeafMakersAM.leafMkLListKM_of_mkLListC M L T hV h nd

end ConLecheX86.F2.Compose.Bridge.LeafMakersA.MAt95

/-! ## `ib_param_levels` at the map -/

namespace ConLecheX86.F2.Compose.Values.ParamLevelsM

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

theorem paramLevels_of_maker_textsM {code ro : Program}
    (f_st_mk_lparam : ∀ [XHost] [HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.st_mk_lparam k →
        ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (p_st_mk_lparam : ConLecheX86.Text.F2.fn.st_mk_lparam <:+: code)
    (f_st_mk_llist : ∀ [XHost] [HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version14.fn.st_mk_llist k →
        ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (p_st_mk_llist : ConLecheX86.Text.Version14.fn.st_mk_llist <:+: code) :
    ∀ [XHost] [HostOf code ro] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_param_levels k →
        ∀ {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : ConLecheX86.Model.Lim2}
          {Lw : ConLecheX86.F2.Prove.View.WholeLaws L2}, T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
          ∀ nd : Nat, 24 ≤ nd →
            (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG T nd).Meets 0
              (Kraken.Labels.label! "ib_param_levels") := by
  intro _ _ T _ hk M L2 Lw hV nd hnd
  obtain ⟨_, hlp⟩ := HostOf.placed (ro := ro) p_st_mk_lparam
  obtain ⟨_, hll⟩ := HostOf.placed (ro := ro) p_st_mk_llist
  exact ConLecheX86.F2.Prove.F11.Leaf.ParamLevels.ib_param_levels_meets (T := T) hk 0 nd hnd
    (by decide)
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.MAt95.leafMkLParamK_of_mkLParamC M Lw T hV
      (f_st_mk_lparam hlp) 0)
    (ConLecheX86.F2.Compose.Bridge.LeafMakersA.MAt95.leafMkLListK_of_mkLListC M Lw T hV
      (f_st_mk_llist hll) 0)

theorem inf3t_F11Leaf1_ib_param_levels_c16 :
    ConLecheX86.Text.F2.fn.ib_param_levels <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Leaf1_ib_param_levels_c3,
    ← ConLecheX86.F2.Compose.CutTieC16.ib_param_levels_c16c3]
  exact ConLecheX86.F2.Compose.Placed3C16.inf3_ib_param_levels

theorem paramLevels_c16 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_param_levels k →
        ∀ {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : ConLecheX86.Model.Lim2}
          {Lw : ConLecheX86.F2.Prove.View.WholeLaws L2}, T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
          ∀ nd : Nat, 24 ≤ nd →
            (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG T nd).Meets 0
              (Kraken.Labels.label! "ib_param_levels") :=
  paramLevels_of_maker_textsM (code := ConLecheX86.Text.Version14.code) (ro := ro)
    (fun hk => by
      obtain ⟨_, hkf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_gen_fix
      exact ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets_full hk hkf)
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lparam
    (fun hk => by
      obtain ⟨_, hkv⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
      exact ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_full_f2 hk hkv)
    ConLecheX86.F2.Compose.Placed3.inf3t_F1Fast1_st_mk_llist

theorem theTierM_V_whole [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (ConLecheX86.F2.Compose.TierM.theTierMR M L).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L :=
  ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M L

theorem paramLevels_theTierM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (nd : Nat) (hnd : 24 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG (ConLecheX86.F2.Compose.TierM.theTierMR M L) nd).Meets 0
      (Kraken.Labels.label! "ib_param_levels") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) inf3t_F11Leaf1_ib_param_levels_c16
  exact paramLevels_c16 (ro := ro) (ConLecheX86.F2.Compose.TierM.theTierMR M L) hk (theTierM_V_whole M L) nd hnd

theorem paramLevels_tierOfM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nd : Nat) (hnd : 24 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_param_levels") :=
  paramLevels_theTierM (ro := ro) M V.WL nd hnd

end ConLecheX86.F2.Compose.Values.ParamLevelsM
