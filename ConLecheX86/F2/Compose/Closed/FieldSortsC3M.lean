import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.LinkF8.LeqvRelB
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.F2.Prove.Lvl.SimpFn
import ConLecheX86.F2.Prove.Lvl.LeqAll
import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.Lvl.Equiv
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.EnvLStep
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Compose.Closed.F4Levels
import ConLecheX86.F2.Compose.Closed.FieldSortsC3
import ConLecheX86.F2.Compose.Closed.lvl_leq
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Bridge.LeafReadersBText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.Store (StoreTImg)

namespace ConLecheX86.F2.Compose.Closed.FieldSortsC3M

variable [XHost]

/-! ## 1. `LvlLaws` at the whole view over the map -/

theorem lvlLaws_ls_wholeM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep T.V fe x σ → ConLecheX86.F2.Prove.Lvl.LvlC.LsRel σ x.img.us := by
  obtain ⟨V, K, I, hI, hno⟩ := T
  change V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L at hV
  subst hV
  intro fe x σ h
  exact ConLecheX86.F2.Compose.Bridge.LvlM.lsRel_of_keptOKW M fe x.img x.kept σ h.2.2.2.2

theorem lvl_step_wholeM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :
    ∀ (fe : EnvV) (S : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ σ' : RState) (img' : ConLecheX86.Prove.Store.StoreImg2)
      (vi' : T.V.T.Img),
      ConLecheX86.F2.Prove.F7.KRep T.V fe x σ →
      ConLecheX86.F2.Prove.Lvl.LvlC.LPost T.V.T S σ σ' x.img img' vi' →
      (∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v) →
      ConLecheX86.F2.Prove.F7.KRep T.V fe ⟨img', vi', x.env, x.kept, x.hs⟩ σ' := by
  obtain ⟨V, K, I, hI, hno⟩ := T
  change V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L at hV
  subst hV
  intro fe S x σ σ' img' vi' hrep hP hlsg
  obtain ⟨hstore, _htabs, henvW, hhW, hkept⟩ := hrep
  obtain ⟨hc, hl⟩ := ConLecheX86.F2.Prove.Lvl.Equiv.lpost_leqv hP
  have hrel : ConLecheX86.Prove.Lvl.EquivN.LeqvRel σ' x.kept.leqv :=
    (ConLecheX86.Compose.LinkF8.leqvRel_of_side hkept.1.side hkept.1.leqvVals).of_eq hc hl
  have honly : σ' = { σ with store := σ'.store, lsimp := σ'.lsimp, leqvC := σ'.leqvC } := by
    rw [hc]; exact hP.only
  exact ⟨hP.imgOK, hP.tabs,
    ConLecheX86.F2.Prove.F7.EnvOKW.of_lstep henvW hstore hP.imgOK.wf2 hP.ext hP.grow hP.fresh hP.decl,
    L.h_step hhW hP.ext,
    ConLecheX86.F2.Compose.Bridge.LvlM.keptStepM M fe x.img img' x.kept x.kept σ σ' hkept hstore hP.imgOK hP.ls
      hP.grow hP.ext honly hP.fresh hP.decl hP.natRes hP.strRes hP.rbits rfl hkept.1.side.qshape hrel rfl rfl
      hlsg⟩

/-- The map's kept tables' cells without the LLQ table: `WholeM.keptCellsW M`'s factors with
`LlqKnot.irTailNoLlq` in place of `irTailW`. -/
def keptCellsNoLlqM (M : LMap) (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  ConLecheX86.Prove.Kept.XCells S k.x ∗ ConLecheX86.Prove.Kept.PairCells S k.p ∗
    ConLecheX86.Prove.Kept.LGCells S k.l ∗ ConLecheX86.Prove.Store.LitCell S k.lr ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM
      ConLecheX86.Prove.View.oRuleS k.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM
      ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗ k.lbvI.cells S ∗
    ConLecheX86.Prove.Store.T1MCells S k.t1m ∗ ConLecheX86.Prove.Store.T2MCells S k.t2m ∗
    ConLecheX86.Hand.Compose.LlqKnot.irTailNoLlq S k

/-- **The map's kept tables' cells are `keptCellsNoLlqM` and the LLQ table**: `irTailW`'s split
(`LlqKnot.irTailW_split`) at the last factor. -/
theorem keptCellsW_llqM (M : LMap) (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k =
      (keptCellsNoLlqM M S k ∗ (ConLecheX86.Hand.Prove.Lvl.LeqLlq.llqBase S ↦₆₄* k.mem.fr.llq.ws)) := by
  simp only [ConLecheX86.F2.Prove.View.WholeM.keptCellsW, keptCellsNoLlqM,
    ConLecheX86.Hand.Compose.LlqKnot.irTailW_split, sepConj_assoc] <;> ac_rfl

theorem lvlLaws_llq_wholeM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :
    ConLecheX86.F2.Compose.Bridge.LvlLlqLaw T := by
  obtain ⟨V, K, I, hI, hno⟩ := T
  change V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L at hV
  subst hV
  intro fe S B x σ hrep hacc
  have hent := ConLecheX86.F2.Compose.Bridge.LvlM.llq_entryM M hrep.1 hrep.2.2.2.2
  refine ⟨keptCellsNoLlqM M S x.kept, x.kept.mem.fr.llq.ws, keptCellsW_llqM M S B x.kept, hent.1, hent.2.1,
    ConLecheX86.F2.Compose.Bridge.LvlM.llq_accM M (B := B) hacc hent.1, fun q' hq' => ?_⟩
  refine ⟨ConLecheX86.Hand.Compose.LlqKnot.withLlq x.kept ⟨q'⟩, keptCellsW_llqM M S B _, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ConLecheX86.Hand.Compose.LlqKnot.memSame_withLlq x.kept x.kept.leqv ⟨q'⟩ (hent.1.trans hq'.symm)⟩
  · intro σ' img' vi' h' hI' hls'
    exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1,
      ConLecheX86.F2.Compose.Bridge.LvlM.keptOKW_withLlqM M h'.2.2.2.2
        (ConLecheX86.Hand.Compose.LlqKnot.llqOK_of_post h'.1 hls' hq' hI')⟩

/-- **`LvlLaws` at the whole view over the map, with no premise but the view equation**: the triple of the
three theorems above. -/
theorem lvlLaws_whole_closedM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :
    ConLecheX86.F2.Compose.Bridge.LvlLaws T :=
  ⟨lvlLaws_ls_wholeM M L T hV, lvl_step_wholeM M L T hV, lvlLaws_llq_wholeM M L T hV⟩

/-! ## 2. The two level callees at the cut, at the map's view -/

theorem leq_tgT_c3M {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :
    ∀ vi0 : T.V.T.Img,
      (ConLecheX86.F2.Prove.Lvl.LvlC.leqC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.tgT T vi0))).Meets 0
        (Kraken.Labels.label! "lvl_leq") := by
  obtain ⟨TV, K, I, hI, hno⟩ := T
  change TV = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L at hV
  subst hV
  intro vi0
  exact ConLecheX86.F2.Compose.Closed.FieldSortsC3.leq_wTg_c3 (ro := ro)
    (@ConLecheX86.F2.Compose.Closed.lvl_leq_closed _) vi0

theorem equivK_c3M {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (_V : Views) {L2 : Lim2} (L : WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :
    (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "lvl_equiv") := by
  rw [hV]
  refine ConLecheX86.F2.Compose.Bridge.equivK_of_lvlEquivC ?_
  obtain ⟨_, h_eqv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv
  obtain ⟨_, h_simp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lvl_simplify
  obtain ⟨_, h_leq⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lvl_leq
  obtain ⟨_, h_subst⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
  obtain ⟨_, h_succ⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, h_max⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, h_imax⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  obtain ⟨_, h_zero⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, h_get⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_leqv_get
  obtain ⟨_, h_put⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_leqv_put
  have nsucc := ConLecheX86.F2.Compose.Values.F2C3.st_mk_lsucc_c3 (ro := ro) h_succ
  have nmax := ConLecheX86.F2.Compose.Values.F2C3.st_mk_lmax_c3 (ro := ro) h_max
  have nimax := ConLecheX86.F2.Compose.Values.F2C3.st_mk_limax_c3 (ro := ro) h_imax
  have nzero := ConLecheX86.F2.Compose.Values.F2C3.st_mk_lzero_c3 (ro := ro) h_zero
  refine ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_meetsK_closedM M L (fun vi0 => ?_)
    ConLecheX86.Prove.F7.fuelTop
  have G := ConLecheX86.F2.Compose.Bridge.genPartG vi0
  have hsucc := ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G nsucc (d := 0)
  have hmax := ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G nmax (d := 0)
  have himax := ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G nimax (d := 0)
  have hzero := ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native G nzero (d := 0)
  have hsubst := ConLecheX86.F2.Prove.Lvl.SubstM.lvl_subst_m_meets h_subst _ hsucc hmax himax
  have hkeep : ConLecheX86.F2.Prove.Lvl.LvlC.LKeep (ConLecheX86.F2.Compose.Bridge.wTg vi0) :=
    ConLecheX86.F2.Compose.Bridge.LvlM.lkeep_wTg ConLecheX86.F2.Prove.View.lkeep_storeT vi0
  have hsimp := ConLecheX86.F2.Prove.Lvl.Simp.lvl_simplify_meets h_simp hsucc hmax himax hkeep
  have hcore := ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.split_llq h_leq hsimp hsubst hzero hsucc hmax himax
  exact ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq.equiv_llq h_leq h_eqv
    (ConLecheX86.F2.Prove.Kept.LeqvGet.leqv_get_meets_f2 h_get)
    (ConLecheX86.F2.Prove.Kept.LeqvPut.leqv_put_meets_f2 h_put) hsimp hcore

/-! ## 3. `ib_field_sorts` at the map's view -/

theorem fieldSortsG_c3M {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (V : Views) {L2 : Lim2}
    (L : WholeLaws L2) (T : TierI) (hTV : T.V = ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L)
    (c nd : Nat) (hnd : 80 + c ≤ nd) (h48 : 48 ≤ c)
    (hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "infer"))
    (hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts") := by
  have hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L :=
    hTV.trans (ConLecheX86.F2.Compose.Bridge.MakerKM.kv_wholeM M L)
  obtain ⟨_, h_fs⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_field_sorts
  obtain ⟨_, h_lz⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, h_lh⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lps_has
  have hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T c).Meets 0 (Kraken.Labels.label! "st_mk_lzero") :=
    ConLecheX86.F2.Compose.Bridge.MakerKM.mkLZeroK_of_mkLZeroCM M L T hV c (Nat.zero_le c)
      (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets h_lz
        (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 h_gf))
  exact ConLecheX86.F2.Compose.Closed.F4Levels.ib_field_sorts_closed_of T
    (lvlLaws_whole_closedM M L T hV) h_fs c nd hnd h48 hin hes
    (leq_tgT_c3M (ro := ro) M L T hV) hlz
    (equivK_c3M (ro := ro) M V L T hV)
    (ConLecheX86.F2.Compose.Bridge.LeafReadersB.leafLpsHasK_of_text h_lh T c)

/-- The views form of `fieldSortsG_c3M`, the one-line instance at `L := V.WL`. -/
theorem fieldSortsG_c3M_at_views {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (V : Views)
    (T : TierI) (hTV : T.V = ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
    (c nd : Nat) (hnd : 80 + c ≤ nd) (h48 : 48 ≤ c)
    (hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
      (Kraken.Labels.label! "infer"))
    (hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort")) :
    (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts") :=
  fieldSortsG_c3M (ro := ro) M V V.WL T hTV c nd hnd h48 hin hes

end ConLecheX86.F2.Compose.Closed.FieldSortsC3M
