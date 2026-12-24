import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.HalfMKept
import ConLecheX86.F2.Compose.FrPost.CellsHalfJ5
import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.Hand.Kept.TblHead
import ConLecheX86.Hand.Kept.FreeRange

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' nb)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.LayoutJoinM (genCell)
open ConLecheX86.F2.Prove.F0.LayoutJoinM (lgLocal)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)

namespace ConLecheX86.F2.Compose.FrPost.PostJ5Cap

variable [XHost]

/-! ## The lists of the stage-5 frame -/

/-- **The five words of the frame that the kept group takes**: the X-record limit at the map's record count, then
the four memo words. -/
def keptFrWords (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_XREC_LIMIT, nb M.cXrec), (S_LOCAL_BASE, at' W M.lmemo), (S_LOCAL_MASK, nb ((2 ^ lgLocal inl - 1) * 2 ^ 5)),
   (S_LOCAL_SHIFT, nb (59 - lgLocal inl)), (S_LBV_BASE, at' W M.lbv)]

omit [XHost] in
#kernel_rfl frWordsJ5_app_fn (fun (M : LMap) (W : BitVec 64) (inl L : Nat) => ConLecheX86.F2.Compose.FrPost.FrameJ5.frWordsJ5 M W inl L)
  (fun (M : LMap) (W : BitVec 64) (inl _ : Nat) => ConLecheX86.F2.Compose.FrPostM.frWords5 M W inl ++ keptFrWords M W inl)

omit [XHost] in
theorem frWordsJ5_app (M : LMap) (W : BitVec 64) (inl L : Nat) :
    ConLecheX86.F2.Compose.FrPost.FrameJ5.frWordsJ5 M W inl L =
      ConLecheX86.F2.Compose.FrPostM.frWords5 M W inl ++ keptFrWords M W inl :=
  congrFun (congrFun (congrFun (congrFun frWordsJ5_app_fn M) W) inl) L

omit [XHost] in
/-- **The five kept cells out of the stage-5 frame's cells.** -/
theorem cellsAt_frWordsJ5_split (M : LMap) (W : BitVec 64) (inl L : Nat) :
    cellsAt W (ConLecheX86.F2.Compose.FrPost.FrameJ5.frWordsJ5 M W inl L) =
      cellsAt W (ConLecheX86.F2.Compose.FrPostM.frWords5 M W inl) ∗ cellsAt W (keptFrWords M W inl) := by
  rw [frWordsJ5_app, ConLecheX86.Prove.F0.Layout.cellsAt_append]

omit [XHost] in
set_option maxRecDepth 100000 in
/-- **The two frames' zero words are the same ten.** -/
theorem zeros_eq :
    ConLecheX86.F2.Compose.FrPost.FrameJ.frZerosJ = ConLecheX86.F2.Compose.FrPostM.frZeroWords := by
  decide

omit [XHost] in
/-- The walk generation's address, as the two sides write it. -/
theorem gen4_eq (W : BitVec 64) : W + BitVec.ofNat 64 S_OVL_GEN + 4#64 = W + 532#64 := by
  have h : BitVec.ofNat 64 S_OVL_GEN + 4#64 = 532#64 := by decide
  rw [BitVec.add_assoc, h]

omit [XHost] in
set_option maxHeartbeats 1000000 in
/-- **The stage-5 frame's fifteen areas ARE T15's, LBV's, the free range's and the twelve of stage 5.** -/
theorem frAreasJ5_split (M : LMap) (W : BitVec 64) :
    zeroAreas W (ConLecheX86.F2.Compose.FrPost.FrameJ5.frAreasJ5 M) =
      ((pointsToBytes (at' W M.lmemo) (List.replicate (32 * 2 ^ C_LOCAL_MAXLOG) 0) ∗
          pointsToBytes (at' W M.lbv) (List.replicate C_LBV_BYTES 0)) ∗
        zeroAreas W [(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (2490368, 151552)]) ∗
        zeroAreas W ((ConLecheX86.F2.Compose.FrPostM.frAreas5K M).map Prod.snd) := by
  simp only [ConLecheX86.F2.Compose.FrPost.FrameJ5.frAreasJ5, ConLecheX86.F2.Compose.FrPostM.frAreas5K,
    List.map_cons, List.map_nil, zeroAreas, sepConj_emp]
  ac_rfl

omit [XHost] in
theorem lgLocal_le (inl : Nat) : lgLocal inl ≤ C_LOCAL_MAXLOG :=
  Nat.min_le_right _ _

omit [XHost] in
/-- **T15's sets come out of its zero area**, with the bytes above them left over. -/
theorem lmemo_area_split (M : LMap) (W : BitVec 64) (inl : Nat) :
    pointsToBytes (at' W M.lmemo) (List.replicate (32 * 2 ^ C_LOCAL_MAXLOG) 0) =
      (at' W M.lmemo ↦₆₄* List.replicate (4 * 2 ^ lgLocal inl) (0 : BitVec 64)) ∗
        ConLecheX86.Prove.View.areaTail W M.lmemo (32 * 2 ^ C_LOCAL_MAXLOG) (4 * 2 ^ lgLocal inl) := by
  refine ConLecheX86.Prove.View.area_split W M.lmemo _ _ ?_
  have h2 : 0 < 2 := by lia
  have h : (2 : Nat) ^ lgLocal inl ≤ 2 ^ C_LOCAL_MAXLOG := Nat.pow_le_pow_right h2 (lgLocal_le inl)
  lia

omit [XHost] in
/-- **LBV's table is its whole zero area** (`8 * lbvWords = C_LBV_BYTES`). -/
theorem lbv_area_split (M : LMap) (W : BitVec 64) :
    pointsToBytes (at' W M.lbv) (List.replicate C_LBV_BYTES 0) =
      (at' W M.lbv ↦₆₄* List.replicate ConLecheX86.Prove.F5.Read.lbvWords (0 : BitVec 64)) ∗
        ConLecheX86.Prove.View.areaTail W M.lbv C_LBV_BYTES ConLecheX86.Prove.F5.Read.lbvWords :=
  ConLecheX86.Prove.View.area_split W M.lbv _ _ (by decide)

/-! ## Obligation (1) at the layout -/

/-- **What the stage-5 frame holds beyond the two groups**: T15's area above its table and LBV's (empty) tail. -/
def frJ5Surplus (M : LMap) (W : BitVec 64) (inl : Nat) : SepProp :=
  ConLecheX86.Prove.View.areaTail W M.lmemo (32 * 2 ^ C_LOCAL_MAXLOG) (4 * 2 ^ lgLocal inl) ∗
    ConLecheX86.Prove.View.areaTail W M.lbv C_LBV_BYTES ConLecheX86.Prove.F5.Read.lbvWords

omit [XHost] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem frLayoutJ5_eq_kee (M : LMap) (a : CallArgs) (L : Nat) :
    ConLecheX86.F2.Compose.FrPost.FrameJ5.FrLayoutJ5 M (Wof a) a.b.size L ∗
        ConLecheX86.F2.Compose.FrPost.SideLay M (Wof a) a.b.size =
      ((ConLecheX86.Compose.FrPostM.keptEntryExtraM M.toLMap (Wof a) (lZ M a) (liZ M a) ∗
          ConLecheX86.F2.Compose.FrPostM.FrLayout5K M (Wof a) a.b.size) ∗
        frJ5Surplus M (Wof a) a.b.size) ∗ zeroAreas (Wof a) [(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (2490368, 151552)] := by
  rw [ConLecheX86.F2.Compose.FrPost.FrameJ5.FrLayoutJ5, cellsAt_frWordsJ5_split, frAreasJ5_split,
    lmemo_area_split M (Wof a) a.b.size, lbv_area_split, zeros_eq, gen4_eq]
  simp only [ConLecheX86.Compose.FrPostM.keptEntryExtraM, ConLecheX86.F2.Compose.FrPostM.FrLayout5K,
    ConLecheX86.Compose.Bridge.FrPreSplitM.Cells3,
    ConLecheX86.Prove.Kept.LCells, ConLecheX86.Prove.F5.Read.LbvImg.cells,
    ConLecheX86.Prove.F5.Read.sLbvBase, lZ, liZ, frJ5Surplus, keptFrWords, genCell, cellsAt,
    S_XREC_LIMIT, S_LOCAL_BASE, S_LOCAL_MASK, S_LOCAL_SHIFT, S_LBV_BASE, nb, sepConj_emp]
  ac_rfl

attribute [local irreducible] ConLecheX86.F2.Prove.Kept.MemoTable.frCells ConLecheX86.F2.Prove.Kept.MemoTable.frCellsNS

omit [XHost] in
/-- The rearrangement of the last step with the free range and the level memo's base word `Ex` (in the cap words'
share), and the counts' table `Cn`: the zero area `Z`, `Ex` and `Cn` give the tenants' cells `Fc`, which join the head `Th` of the kept memo field;
the surplus joins `anyHeap`. -/
theorem perm_drop_frx (Cw Th Ex Cn Fc K F Sur Z R : SepProp) (hz : Cn ∗ (Z ∗ Ex) ⊢ Fc ∗ anyHeap) :
    (Cw ∗ Th ∗ Ex) ∗ (Cn ∗ ((((K ∗ F) ∗ Sur) ∗ Z) ∗ R ∗ anyHeap)) ⊢ K ∗ (Th ∗ Fc) ∗ Cw ∗ (F ∗ R ∗ anyHeap) := by
  refine entails_trans (Entails.of_eq (by ac_rfl :
    (Cw ∗ Th ∗ Ex) ∗ (Cn ∗ ((((K ∗ F) ∗ Sur) ∗ Z) ∗ R ∗ anyHeap)) =
      (Cn ∗ (Z ∗ Ex)) ∗ (K ∗ Th ∗ Cw ∗ F ∗ R ∗ Sur ∗ anyHeap))) ?_
  refine entails_trans (sepConj_mono_left hz) ?_
  refine entails_trans (Entails.of_eq (by ac_rfl :
    (Fc ∗ anyHeap) ∗ (K ∗ Th ∗ Cw ∗ F ∗ R ∗ Sur ∗ anyHeap) =
      K ∗ (Th ∗ Fc) ∗ Cw ∗ (F ∗ R ∗ (Sur ∗ anyHeap ∗ anyHeap)))) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (entails_anyHeap _)))))

omit [XHost] in
theorem part_on {C Z X V V' Q T T' Fr : SepProp} (h : C ∗ (Z ∗ (X ∗ Q)) ⊢ (T ∗ Fr) ∗ anyHeap) (hv : V ⊢ V' ∗ anyHeap) (ht : T ∗ V' ⊢ T') :
    C ∗ (Z ∗ ((X ∗ V) ∗ Q)) ⊢ (T' ∗ Fr) ∗ anyHeap := by
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = (C ∗ (Z ∗ (X ∗ Q))) ∗ V)) ?_
  refine entails_trans (sepConj_mono h hv) ?_
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((T ∗ V') ∗ Fr) ∗ (anyHeap ∗ anyHeap))) ?_
  exact sepConj_mono (sepConj_mono_left ht) (entails_anyHeap _)

omit [XHost] in
theorem wk_words (S : BitVec 64) : ConLecheX86.Hand.Kept.WkZero.WkZ S ⊢
    (((S + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* List.replicate (2 * ConLecheX86.Hand.Kept.WkTab.wkFront) 0#64) ∗
      ((S + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* List.replicate (2 * ConLecheX86.Hand.Kept.WkTab.wkArea) 0#64) ∗
      ((S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* List.replicate ConLecheX86.Hand.Kept.WkTab.wkNodes 0#64)) ∗ anyHeap := by
  unfold ConLecheX86.Hand.Kept.WkZero.WkZ
  rw [ConLecheX86.Hand.Kept.WkZero.wkRow_split, ConLecheX86.Hand.Kept.WkZero.WK_WORDS_eq, ConLecheX86.Hand.Kept.WkZero.WKN_WORDS_eq]
  refine entails_trans (Entails.of_eq ((fun a b c d e => by ac_rfl : ∀ a b c d e : SepProp, (a ∗ b ∗ c ∗ d) ∗ e = (e ∗ d ∗ b) ∗ (a ∗ c)) _ _ _ _ _)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem fr_zero_entry (S pb xb xl ab hb : BitVec 64) (m : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg)
    (hz3 : m.ws3 = List.replicate ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS 0)
    {mk : BitVec 64} (hzn : m.num = ConLecheX86.F2.Prove.Walk.Wn.numEntry mk) :
    ConLecheX86.F2.Compose.FrPost.FrameJ5.CntLay S ∗ (zeroAreas S [(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (2490368, 151552)] ∗
        ((ConLecheX86.Hand.Kept.FrLx.entryExtra S ∗ ConLecheX86.Hand.Kept.WkZero.WkZ S) ∗
          ((pb ↦₆₄* List.replicate ConLecheX86.Hand.Kept.FrPwm.PWM_WORDS 0#64) ∗
            ConLecheX86.Hand.Kept.FrPwm.entryExtra S pb) ∗
          (ConLecheX86.Hand.Kept.FrCtx.entryExtra S ∗ ConLecheX86.Hand.Kept.FrXs.entryExtra S) ∗
          (((ab ↦₆₄* List.replicate ConLecheX86.Hand.Kept.FrAsk.ASK_WORDS 0#64) ∗ ConLecheX86.Hand.Kept.FrAsk.entryExtra S ab) ∗
            ((hb ↦₆₄* List.replicate ConLecheX86.Hand.Kept.FrHome.HOME_WORDS 0#64) ∗ ConLecheX86.Hand.Kept.FrHome.entryExtra S hb) ∗ ConLecheX86.Hand.Kept.FrLater.entryZ S ∗ ((S + 3888#64) ↦₃₂ 0#32)))) ⊢
      (ConLecheX86.Hand.Kept.TblHead.tblLow S m ∗
        ConLecheX86.F2.Prove.Kept.MemoTable.frCellsNS S (ConLecheX86.F2.Prove.Kept.MemoTable.frEntry pb xb xl ab hb)) ∗ anyHeap := by
  refine part_on ?_ (wk_words S) (ConLecheX86.Hand.Kept.TblHead.tblLow_entry S m hz3 hzn)
  refine entails_trans (sepConj_mono_right (Entails.of_eq ((fun Z X P C D => by ac_rfl : ∀ Z X P C D : SepProp, Z ∗ (X ∗ P ∗ C ∗ D) = ((Z ∗ X) ∗ P) ∗ C ∗ D) _ _ _ _ _))) ?_
  refine entails_trans (ConLecheX86.F2.Prove.Kept.MemoTable.fr_entry_cells S pb xb xl ab hb) ?_
  unfold ConLecheX86.F2.Prove.Kept.MemoTable.longWords
  exact Entails.of_eq (by ac_rfl)

omit [XHost] in
theorem pull_last (a b c d e f x R : SepProp) : (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ x) ∗ R = ((a ∗ b ∗ c ∗ d ∗ e ∗ f) ∗ R) ∗ x := by ac_rfl

omit [XHost] in
/-- (variables only) -/
theorem put_first (k t c f x : SepProp) : (k ∗ t ∗ c ∗ f) ∗ x = (k ∗ x) ∗ t ∗ c ∗ f := by ac_rfl

/-! ## Obligation (1) at the widened frame -/

theorem frFJ5_entails_keeM {M : LMap} (a : CallArgs)
    (hM : ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a = M)
    (cg : ConLecheX86.Compose.OuterCap.CapG)
    (hcg : cg = ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ M (Wof a) a.b.size (Lof a))
    :
    ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢
      (ConLecheX86.Compose.FrPostM.keptEntryExtraM M.toLMap (Wof a) (lZ M a) (liZ M a) ∗ (ConLecheX86.F2.Prove.Kept.SecondX.X2Cells (Wof a) (ConLecheX86.F2.Prove.Kept.SecondX.x2Entry (at' (Wof a) M.x2)) ∗
        ((Wof a + 56098816#64) ↦₆₄* List.replicate ConLecheX86.Prove.Kept.SPARE_WORDS 0#64))) ∗
        ConLecheX86.Hand.Kept.TblHead.tblNS (Wof a)
          (ConLecheX86.Hand.KeptTblEntry.tblEntry M (Wof a) a.b.size) ∗
        ConLecheX86.F2.Compose.OuterCap.capWordsNS (Wof a) cg ∗
          ConLecheX86.F2.Compose.FrPostM.FrF5K M a := by
  unfold ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5o
    ConLecheX86.F2.Compose.FrPost.FrameJ5.CapLay ConLecheX86.F2.Compose.FrPostM.FrF5K
  rw [hM, hcg, ConLecheX86.Hand.Kept.TblHead.tblNS,
    show (ConLecheX86.Hand.KeptTblEntry.tblEntry M (Wof a) a.b.size).fr =
      ConLecheX86.F2.Prove.Kept.MemoTable.frEntry (at' (Wof a) M.pwm) (at' (Wof a) M.xstk)
        (at' (Wof a) (M.xstk + M.cXstk)) (at' (Wof a) M.ask) (at' (Wof a) M.pair2) from rfl]
  have e : ConLecheX86.F2.Compose.FrPost.FrameJ5.FrLayoutJ5 M (Wof a) a.b.size (Lof a) ∗
        ConLecheX86.F2.Compose.FrPost.SideLay M (Wof a) a.b.size ∗
          ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap =
      (((ConLecheX86.Compose.FrPostM.keptEntryExtraM M.toLMap (Wof a) (lZ M a) (liZ M a) ∗
          ConLecheX86.F2.Compose.FrPostM.FrLayout5K M (Wof a) a.b.size) ∗
        frJ5Surplus M (Wof a) a.b.size) ∗ zeroAreas (Wof a) [(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (2490368, 151552)]) ∗
        ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap := by
    rw [← frLayoutJ5_eq_kee M a (Lof a)]
    ac_rfl
  rw [e]
  refine entails_trans (Entails.of_eq (pull_last _ _ _ _ _ _ _ _)) ?_
  refine entails_trans (sepConj_mono_left ?_) (Entails.of_eq (put_first _ _ _ _ _))
  exact perm_drop_frx _ _ _ _ _ _ _ _ _ _ (fr_zero_entry (Wof a) (at' (Wof a) M.pwm) _ _ (at' (Wof a) M.ask) (at' (Wof a) M.pair2) _ rfl rfl)

end ConLecheX86.F2.Compose.FrPost.PostJ5Cap

/-! ## The axioms of what this file adds -/
