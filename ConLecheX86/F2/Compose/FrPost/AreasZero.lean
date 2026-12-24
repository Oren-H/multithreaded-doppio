import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.SideShare
import ConLecheX86.Hand.KeptTblEntry
import ConLecheX86.Hand.Kept.TblHead
import ConLecheX86.Hand.Kept.FrHome
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.F2.Prove.F0.LayoutSpecM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout hiding W_WSC C_WSC_BYTES W_LLQ C_LLQ_BYTES
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' nb words64_zero zbytes_add zeroAreas_append)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small fixedAreas T1B_BYTES)
open ConLecheX86.F2.Prove.F0.LayoutM (lgT1M lgT2M)
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM)
open ConLecheX86.Hand.Prove.F0.CellsLayout (W_WSC C_WSC_BYTES W_LLQ C_LLQ_BYTES W_LVCNT C_LVCNT_BYTES W_FMASK C_FMASK_BYTES W_CTX_SER)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)

namespace ConLecheX86.F2.Compose.FrPost.AreasZero

/-! ## The areas -/

def tableAreas (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(2490368, 151552), (W_LVCNT, C_LVCNT_BYTES), (W_FMASK, C_FMASK_BYTES), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (W_WSC, C_WSC_BYTES),
   (W_CTX_SER, 1572864), (56623104, 1081344), (56098816, 524288), (M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_PBYTES), (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN), (276824064, 58720256), (W_LLQ, C_LLQ_BYTES),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.ib, M.cIb), (M.env, M.cEnv),
   (M.pair, 32 * 2 ^ M.pairMaxLog), (M.xmap, 8 * 2 ^ M.xmapMaxLog), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG),
   (M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES), (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES), (M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.lbv, C_LBV_BYTES), (M.t1m, 8 * 2 ^ lgT1M M inl), (M.t2m, 8 * 2 ^ lgT2M M inl), (M.arena - T1B_BYTES, T1B_BYTES), (58265664, 262208)]

/-- The instantiation memo's first two tables, one behind the other from `M.inst` on, `2 ^ lgInstM M inl` words each. -/
def instArea (M : LMap) (inl : Nat) : Nat × Nat := (M.inst, 8 * (2 ^ lgInstM M inl + 2 ^ lgInstM M inl))

/-- **All of them**: the instantiation memo's two tables and `tableAreas`. -/
def zeroList (M : LMap) (inl : Nat) : List (Nat × Nat) := instArea M inl :: tableAreas M inl

/-- **The areas hold zeros**, at the call's map. It names no host. -/
def AreasZ (a : CallArgs) : SepProp := zeroAreas (Wof a) (zeroList (mapOf a) a.b.size)

/-! ## The frame holds them -/

/-- The part of the list that the cap words' share holds. -/
def capAreas (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [instArea M inl, (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES), (W_CTX_SER, 1572864), (M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES), (56623104, 1081344),
   (M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES), (58265664, 262208), (M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_PBYTES), (56098816, 524288)]

def capAreas0 (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [instArea M inl, (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), (58265728, 262144), (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES), (W_CTX_SER, 1572864), (M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES), (56623104, 1081344),
   (M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES), (58265664, 64), (M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_PBYTES), (56098816, 524288)]

/-- Two parts, each with a rest. -/
theorem sep_any2 {P P' Q Q' : SepProp} (h1 : P ⊢ P' ∗ anyHeap) (h2 : Q ⊢ Q' ∗ anyHeap) : P ∗ Q ⊢ (P' ∗ Q') ∗ anyHeap := by
  refine entails_trans (sepConj_mono h1 h2) ?_
  refine entails_trans (Entails.of_eq (by ac_rfl : (P' ∗ anyHeap) ∗ (Q' ∗ anyHeap) = (P' ∗ Q') ∗ (anyHeap ∗ anyHeap))) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-- A part that is dropped. -/
theorem sep_drop {P P' Q : SepProp} (h1 : P ⊢ P' ∗ anyHeap) : Q ∗ P ⊢ P' ∗ anyHeap := by
  refine entails_trans (sepConj_mono (entails_anyHeap Q) h1) ?_
  refine entails_trans (Entails.of_eq (by ac_rfl : anyHeap ∗ (P' ∗ anyHeap) = P' ∗ (anyHeap ∗ anyHeap))) ?_
  exact sepConj_mono_right (entails_anyHeap _)

theorem sep_drop_right {P P' Q : SepProp} (h1 : P ⊢ P' ∗ anyHeap) : P ∗ Q ⊢ P' ∗ anyHeap := by
  rw [sepConj_comm]; exact sep_drop h1

theorem one_area (W : BitVec 64) (o n : Nat) : zeroAreas W [(o, n)] = (at' W o ↦ₛ List.replicate n 0) := by
  simp only [zeroAreas, sepConj_emp]

theorem cons_area (W : BitVec 64) (p : Nat × Nat) (l : List (Nat × Nat)) : zeroAreas W (p :: l) = zeroAreas W [p] ∗ zeroAreas W l := by
  obtain ⟨o, n⟩ := p
  simp only [zeroAreas, sepConj_emp]

/-- An area as its zero words. -/
theorem words_area (W : BitVec 64) (o k n : Nat) (hn : n = 8 * k) : (at' W o ↦₆₄* List.replicate k 0#64) = zeroAreas W [(o, n)] := by
  rw [one_area, hn]; exact words64_zero _ _

/-- Two neighbours' zero words are one area. -/
theorem two_words_area (W : BitVec 64) (o k k' n : Nat) (b' : BitVec 64) (hb : b' = at' W o + BitVec.ofNat 64 (8 * k)) (hn : n = 8 * k + 8 * k') :
    (at' W o ↦₆₄* List.replicate k 0#64) ∗ (b' ↦₆₄* List.replicate k' 0#64) = zeroAreas W [(o, n)] := by
  rw [one_area, hn, zbytes_add, hb]
  exact congr (congrArg _ (words64_zero _ _)) (words64_zero _ _)

theorem take_ctx (a b c d e x y z : SepProp) : a ∗ b ∗ c ∗ d ∗ e ∗ x ∗ y ∗ z ⊢ (x ∗ y) ∗ anyHeap := by
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = (x ∗ y) ∗ (a ∗ b ∗ c ∗ d ∗ e ∗ z))) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-- The open context's words hold the places' numbers and the largest places' table. -/
theorem ctx_area (W : BitVec 64) : ConLecheX86.Hand.Kept.FrCtx.entryExtra W ⊢ zeroAreas W [(W_CTX_SER, 1572864)] ∗ anyHeap := by
  rw [← two_words_area W W_CTX_SER 65536 131072 1572864 (W + 55050240#64) (by unfold W_CTX_SER; rw [BitVec.add_assoc]; rfl) rfl]
  unfold ConLecheX86.Hand.Kept.FrCtx.entryExtra
  exact take_ctx _ _ _ _ _ _ _ _

/-- The states' share holds the answers about recursors and the heads that come back. -/
theorem ask_area (W b : BitVec 64) : ConLecheX86.Hand.Kept.FrAsk.entryExtra W b ⊢ zeroAreas W [(56623104, 1081344)] ∗ anyHeap := by
  rw [← two_words_area W 56623104 ConLecheX86.Hand.Kept.FrRk.RK_WORDS ConLecheX86.Hand.Prove.F0.CellsLayout.HOT_WORDS 1081344 (ConLecheX86.Hand.Kept.FrAsk.hotBase W)
    (by rw [ConLecheX86.Hand.Kept.FrRk.RK_WORDS_eq]
        show W + 57671680#64 = W + 56623104#64 + BitVec.ofNat 64 (8 * 131072)
        rw [BitVec.add_assoc]; rfl)
    (by rw [ConLecheX86.Hand.Kept.FrRk.RK_WORDS_eq]; rfl)]
  unfold ConLecheX86.Hand.Kept.FrAsk.entryExtra
  refine sep_drop ?_
  exact entails_trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right (entails_anyHeap _))

theorem take_inst (a b c x d e y r : SepProp) : ((a ∗ b ∗ c ∗ x) ∗ (d ∗ e ∗ y)) ∗ r ⊢ (x ∗ y) ∗ anyHeap := by
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = (x ∗ y) ∗ (a ∗ b ∗ c ∗ d ∗ e ∗ r))) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-- The kept memo's head at the entry holds the instantiation memo's two tables, zero. -/
theorem inst_area (M : LMap) (W : BitVec 64) (inl : Nat) :
    ConLecheX86.Hand.Kept.TblHead.tblHead W (ConLecheX86.Hand.KeptTblEntry.tblEntry M W inl) ⊢ zeroAreas W [instArea M inl] ∗ anyHeap := by
  unfold instArea
  rw [← two_words_area W M.inst (2 ^ lgInstM M inl) (2 ^ lgInstM M inl) _ (at' W M.inst + nb (2 ^ lgInstM M inl * 8)) (by rw [Nat.mul_comm]) (Nat.mul_add _ _ _)]
  unfold ConLecheX86.Hand.Kept.TblHead.tblHead ConLecheX86.F2.Prove.Kept.MemoTable.tbl1Cells ConLecheX86.F2.Prove.Kept.MemoTable.tbl2Cells
  exact take_inst _ _ _ _ _ _ _ _

/-- The zero words of the questions asked later: the first eight are their numbers. -/
theorem later_area (W : BitVec 64) : ConLecheX86.Hand.Kept.FrLater.entryZ W ⊢ zeroAreas W [(58265664, 64)] ∗ anyHeap := by
  unfold ConLecheX86.Hand.Kept.FrLater.entryZ
  rw [← words_area W 58265664 8 64 rfl]
  exact sepConj_mono_right (entails_anyHeap _)

theorem take_x2 (a b c x : SepProp) : a ∗ b ∗ c ∗ x ⊢ x ∗ anyHeap := by
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = x ∗ (a ∗ b ∗ c))) ?_
  exact sepConj_mono_right (entails_anyHeap _)

theorem x2_area (M : LMap) (W : BitVec 64) :
    ConLecheX86.F2.Prove.Kept.SecondX.X2Cells W (ConLecheX86.F2.Prove.Kept.SecondX.x2Entry (at' W M.x2)) ⊢
      zeroAreas W [(M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_PBYTES)] ∗ anyHeap := by
  rw [← words_area W M.x2 (2 ^ ConLecheX86.F2.Prove.Kept.SecondX.x2Lg) _ (by decide)]
  unfold ConLecheX86.F2.Prove.Kept.SecondX.X2Cells ConLecheX86.F2.Prove.Kept.SecondX.x2Entry
  exact take_x2 _ _ _ _

theorem spare_area (W : BitVec 64) : ((W + 56098816#64) ↦₆₄* List.replicate ConLecheX86.Prove.Kept.SPARE_WORDS 0#64) ⊢ zeroAreas W [(56098816, 524288)] ∗ anyHeap := by
  refine entails_trans (Entails.of_eq (words_area W 56098816 ConLecheX86.Prove.Kept.SPARE_WORDS 524288 (by rw [ConLecheX86.Prove.Kept.SPARE_WORDS_eq]))) ?_
  exact entails_trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right (entails_anyHeap _))

theorem wk_area (W : BitVec 64) : ConLecheX86.Hand.Kept.WkZero.WkZ W ⊢
    (zeroAreas W [(ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES)] ∗ zeroAreas W [(58265728, 262144)]) ∗ anyHeap := by
  rw [← words_area W ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA ConLecheX86.Hand.Kept.WkZero.WKA_WORDS _ ConLecheX86.Hand.Kept.WkZero.wka_bytes, ← words_area W 58265728 32768 262144 rfl]
  exact entails_trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right (entails_anyHeap _))

theorem group_last (a b c l x s : SepProp) : ((a ∗ b) ∗ (c ∗ l)) ∗ (x ∗ s) = a ∗ b ∗ c ∗ l ∗ x ∗ s := by ac_rfl

theorem capLay_areas0 (M : LMap) (W : BitVec 64) (inl L : Nat) :
    ConLecheX86.F2.Compose.FrPost.FrameJ5.CapLay M W inl L ⊢ zeroAreas W (capAreas0 M inl) ∗ anyHeap := by
  unfold ConLecheX86.F2.Compose.FrPost.FrameJ5.CapLay capAreas0
  rw [cons_area, cons_area W (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, _), cons_area W (58265728, _), cons_area W (M.pwm, _), cons_area W (W_CTX_SER, _), cons_area W (M.ask, _), cons_area W (56623104, _), cons_area W (M.pair2, _), cons_area W (58265664, _), cons_area W (M.x2, _)]
  refine sep_drop (sep_any2 (inst_area M W inl) (entails_trans (sep_any2 (sep_drop (wk_area W)) (sep_any2 ?_ ?_)) (sepConj_mono_left (Entails.of_eq (sepConj_assoc _ _ _)))))
  · rw [← words_area W M.pwm ConLecheX86.Hand.Kept.FrPwm.PWM_WORDS _ ConLecheX86.Hand.Prove.F0.PwmLayout.pwm_bytes]
    exact sepConj_mono_right (entails_anyHeap _)
  · refine sep_any2 (sep_drop_right (ctx_area W)) ?_
    refine entails_trans ?_ (sepConj_mono_left (Entails.of_eq (group_last _ _ _ _ _ _)))
    refine sep_any2 (sep_any2 (sep_any2 ?_ (ask_area W _)) ?_) (sep_any2 (x2_area M W) (spare_area W))
    · rw [← words_area W M.ask ConLecheX86.Hand.Kept.FrAsk.ASK_WORDS _ (by rw [ConLecheX86.Hand.Kept.FrAsk.ASK_WORDS_eq]; rfl)]
      exact entails_trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right (entails_anyHeap _))
    · refine sep_any2 ?_ (sep_drop_right (later_area W))
      rw [← words_area W M.pair2 ConLecheX86.Hand.Kept.FrHome.HOME_WORDS _ ConLecheX86.Hand.Kept.FrHome.home_bytes]
      exact sepConj_mono_right (entails_anyHeap _)

theorem capLay_areas (M : LMap) (W : BitVec 64) (inl L : Nat) :
    ConLecheX86.F2.Compose.FrPost.FrameJ5.CapLay M W inl L ⊢ zeroAreas W (capAreas M inl) ∗ anyHeap := by
  refine entails_trans (capLay_areas0 M W inl L) (sepConj_mono_left (Entails.of_eq ?_))
  have h : zeroAreas W [(58265664, 262208)] = zeroAreas W [(58265664, 64)] ∗ zeroAreas W [(58265728, 262144)] := by
    rw [one_area, one_area, one_area, show (262208 : Nat) = 64 + 262144 from rfl, zbytes_add]
    rw [show at' W 58265664 + BitVec.ofNat 64 64 = at' W 58265728 by unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  unfold capAreas0 capAreas
  simp only [zeroAreas, sepConj_emp] at h ⊢
  rw [h]
  ac_rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- The list is the four shares' lists, put together. -/
theorem zeroList_shares (M : LMap) (W : BitVec 64) (inl : Nat) :
    zeroAreas W (zeroList M inl) =
      zeroAreas W (capAreas M inl) ∗ (zeroAreas W [(W_LVCNT, C_LVCNT_BYTES), (W_FMASK, C_FMASK_BYTES)] ∗
        (zeroAreas W (ConLecheX86.F2.Compose.FrPost.FrameJ5.frAreasJ5 M) ∗ zeroAreas W (ConLecheX86.F2.Compose.FrPost.sideAreasT M inl))) := by
  simp only [zeroList, tableAreas, capAreas, instArea, ConLecheX86.F2.Compose.FrPost.FrameJ5.frAreasJ5, ConLecheX86.F2.Compose.FrPost.sideAreasT, zeroAreas, sepConj_emp]
  ac_rfl

theorem take_frame {C CA : SepProp} (Cn a b X g w s z Y R : SepProp) (h : C ⊢ CA ∗ anyHeap) :
    C ∗ (Cn ∗ ((a ∗ b ∗ X ∗ g ∗ w) ∗ (s ∗ z ∗ Y) ∗ R)) ⊢ (CA ∗ (Cn ∗ (X ∗ Y))) ∗ anyHeap := by
  refine sep_any2 h ?_
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = (Cn ∗ (X ∗ Y)) ∗ (a ∗ b ∗ g ∗ w ∗ s ∗ z ∗ R))) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-- **The frame around `fr_main` holds every area of the list, zero.** -/
theorem frFJ5_areas [XHost] (a : CallArgs) : ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 a ⊢ AreasZ a ∗ anyHeap := by
  unfold AreasZ
  rw [zeroList_shares]
  unfold ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5 ConLecheX86.F2.Compose.FrPost.FrameJ5.FrFJ5o ConLecheX86.F2.Compose.FrPost.FrameJ5.FrLayoutJ5
    ConLecheX86.F2.Compose.FrPost.SideLay ConLecheX86.F2.Compose.FrPost.FrameJ5.CntLay
  exact take_frame _ _ _ _ _ _ _ _ _ _ (capLay_areas (mapOf a) (Wof a) a.b.size (Lof a))

/-! ## The areas' places -/

/-- The small map's numbers: 32 areas. -/
def smallNumbers : List (Nat × Nat) :=
    [(2490368, 151552), (2785280, 65536), (2850816, 262144), (4194304, 16777216), (20971520, 16777216), (37748736, 16777216),
     (54525952, 1572864), (56623104, 1081344), (56098816, 524288), (ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_SM, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_PBYTES), (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), (67108864, 201326592), (268435456, 8388608), (276824064, 58720256), (520093696, 16777216),
     (536870912, 16777216), (553648128, 16777216), (587202560, 16777216), (7383023616, 16777216), (922746880, 134217728),
     (2751463424, 134217728), (2885681152, 268435456), (3154116608, 67108864), (7516192768, 33554432), (7549747200, 16777216), (7583301632, 268435456),
     (8589934592, 536870912), (9126805504, 67108864), (9193914368, 536870912), (9730785280, 268435456), (9999220736, 268435456), (58265664, 262208)]

/-- `tableAreas` with the two side tables' logs as arguments. -/
def tableAreasAt (M : LMap) (t1 t2 : Nat) : List (Nat × Nat) :=
  [(2490368, 151552), (W_LVCNT, C_LVCNT_BYTES), (W_FMASK, C_FMASK_BYTES), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (W_WSC, C_WSC_BYTES),
   (W_CTX_SER, 1572864), (56623104, 1081344), (56098816, 524288), (M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_PBYTES), (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN), (276824064, 58720256), (W_LLQ, C_LLQ_BYTES),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.ib, M.cIb), (M.env, M.cEnv),
   (M.pair, 32 * 2 ^ M.pairMaxLog), (M.xmap, 8 * 2 ^ M.xmapMaxLog), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG),
   (M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES), (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES), (M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.lbv, C_LBV_BYTES), (M.t1m, 8 * 2 ^ t1), (M.t2m, 8 * 2 ^ t2), (M.arena - T1B_BYTES, T1B_BYTES), (58265664, 262208)]

/-- They do not depend on the region's length. -/
theorem tableAreasAt_zero (L t1 t2 : Nat) : tableAreasAt (small L) t1 t2 = tableAreasAt (small 0) t1 t2 := by
  simp only [tableAreasAt, small]

theorem tableAreasAt_small : tableAreasAt (small 0) C_T1M_SM_LOG C_T2M_SM_SZLOG = smallNumbers := by decide

/-- **The small map's areas are these numbers**, at every length of the work region and of the input. -/
theorem tableAreas_small (L inl : Nat) : tableAreas (small L) inl = smallNumbers := by
  have h1 := ConLecheX86.F2.Prove.F0.LayoutM.lgT1M_small L inl
  have h2 := ConLecheX86.F2.Prove.F0.LayoutM.lgT2M_small L inl
  have h : tableAreas (small L) inl = tableAreasAt (small L) (lgT1M (small L) inl) (lgT2M (small L) inl) := by unfold tableAreas tableAreasAt; rfl
  rw [h, h1, h2, tableAreasAt_zero, tableAreasAt_small]

theorem instArea_small (L inl : Nat) : (instArea (small L) inl).1 = 570425344 ∧ (instArea (small L) inl).2 ≤ 16777216 := by
  refine ⟨rfl, ?_⟩
  have h : lgInstM (small L) inl ≤ 20 :=
    Nat.le_trans (ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le_side (small L) inl)
      (ConLecheX86.Hand.Prove.F0.MemoLayout.lgSideM_range (M := small L) (show C_SIDE_MINLOG ≤ C_SIDE_MAXLOG_SM by decide) inl).2
  have h' : 2 ^ lgInstM (small L) inl ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) h
  show 8 * (2 ^ lgInstM (small L) inl + 2 ^ lgInstM (small L) inl) ≤ 16777216
  lia

theorem lgT_le (y mn mx : Nat) : ConLecheX86.Prove.F0.Layout.logOf y mn mx ≤ mx := Nat.min_le_right _ _

/-- **Every area of the list lies behind the first 2 MiB and inside the map**, at the map that the layout chooses. -/
theorem zeroList_place {M : LMap} {L : Nat} (hM : M.Is L) (inl : Nat) : ∀ p ∈ zeroList M inl, 2097152 ≤ p.1 ∧ p.1 + p.2 ≤ L := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · rcases hM with ⟨rfl, hL⟩ | ⟨rfl, hL, -⟩
    · refine ⟨by show 2097152 ≤ W_INST; decide, ?_⟩
      have h : lgInstM full inl ≤ 21 := ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le full inl
      have h' : 2 ^ lgInstM full inl ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) h
      have h2 : W_INST + 2 ^ 25 ≤ W_END := by decide
      show W_INST + 8 * (2 ^ lgInstM full inl + 2 ^ lgInstM full inl) ≤ L
      lia
    · obtain ⟨h1, h2⟩ := instArea_small L inl
      have h3 : 570425344 + 16777216 ≤ W_SMALL_MIN := by decide
      lia
  · rcases hM with ⟨rfl, hL⟩ | ⟨rfl, hL, -⟩
    · have h1 : 2 ^ lgT1M full inl ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (lgT_le _ _ _)
      have h2 : 2 ^ lgT2M full inl ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (lgT_le _ _ _)
      simp only [tableAreas, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
        refine ⟨by show 2097152 ≤ W_T1M; decide, ?_⟩
        have h3 : W_T1M + 8 * 2 ^ 29 ≤ W_END := by decide
        show W_T1M + 8 * 2 ^ lgT1M full inl ≤ L
        lia
      case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
        refine ⟨by show 2097152 ≤ W_T2M; decide, ?_⟩
        have h3 : W_T2M + 8 * 2 ^ 30 ≤ W_END := by decide
        show W_T2M + 8 * 2 ^ lgT2M full inl ≤ L
        lia
      all_goals exact ⟨by decide, Nat.le_trans (by decide) hL⟩
    · rw [tableAreas_small] at hp
      have h : ∀ p ∈ smallNumbers, 2097152 ≤ p.1 ∧ p.1 + p.2 ≤ W_SMALL_MIN := by decide
      exact ⟨(h p hp).1, Nat.le_trans (h p hp).2 hL⟩

/-- **No area touches the place of the state block's copy and the word behind it.** -/
theorem zeroList_apart {M : LMap} {L : Nat} (hM : M.Is L) (inl : Nat) : ∀ p ∈ zeroList M inl, p.1 + p.2 ≤ 57737216 ∨ 57741320 ≤ p.1 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · exact Or.inr (by show 57741320 ≤ W_INST; decide)
    · exact Or.inr (by rw [(instArea_small L inl).1]; decide)
  · rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · simp only [tableAreas, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact Or.inr (by dsimp only; decide)
        | exact Or.inl (by dsimp only; decide)
    · rw [tableAreas_small] at hp
      have h : ∀ p ∈ smallNumbers, p.1 + p.2 ≤ 57737216 ∨ 57741320 ≤ p.1 := by decide
      exact h p hp

theorem take_out {S : BitVec 64} {q : Nat × Nat} : ∀ {l : List (Nat × Nat)}, q ∈ l → zeroAreas S l = zeroAreas S [q] ∗ zeroAreas S (l.erase q)
  | [], hq => absurd hq List.not_mem_nil
  | r :: l, hq => by
    by_cases e : r = q
    · subst e; rw [List.erase_cons_head, cons_area S r l]
    · rw [List.erase_cons_tail (by simpa using e), cons_area S r l, cons_area S r (l.erase q), take_out ((List.mem_cons.mp hq).resolve_left (Ne.symm e)), sepConj_left_comm]

theorem some_of {S : BitVec 64} : ∀ {qs l : List (Nat × Nat)}, qs.Nodup → (∀ q ∈ qs, q ∈ l) → zeroAreas S l ⊢ zeroAreas S qs ∗ anyHeap
  | [], l, _, _ => by show _ ⊢ emp ∗ anyHeap; rw [emp_sepConj]; exact entails_anyHeap _
  | q :: qs, l, hn, h => by
    obtain ⟨hq, hn⟩ := List.nodup_cons.mp hn
    rw [take_out (h q List.mem_cons_self), cons_area S q qs, sepConj_assoc]
    refine sepConj_mono_right (some_of hn fun p hp => (List.mem_erase_of_ne ?_).mpr (h p (List.mem_cons_of_mem _ hp)))
    rintro rfl; exact hq hp

theorem join_eq (S : BitVec 64) (o n m : Nat) : zeroAreas S [(o, n)] ∗ zeroAreas S [(o + n, m)] = zeroAreas S [(o, n + m)] := by
  rw [one_area, one_area, one_area, zbytes_add]
  rw [show at' S (o + n) = at' S o + BitVec.ofNat 64 n by unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]

theorem x2_wka (S : BitVec 64) {l : List (Nat × Nat)}
    (h : ∀ q ∈ [(6979325952, 134217728), (6979325952 + 134217728, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), (6979325952 + (134217728 + ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), 16777216)], q ∈ l) :
    zeroAreas S l ⊢ zeroAreas S [(6979325952, 134217728 + ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES + 16777216)] ∗ anyHeap := by
  refine entails_trans (some_of (by decide) h) (sepConj_mono_left (Entails.of_eq ?_))
  rw [cons_area, cons_area S (6979325952 + 134217728, _), ← sepConj_assoc, join_eq, join_eq]

/-! ## Two assertions on the same heap -/

/-- **`P` and `Q` on the same heap.** -/
def meet (P Q : SepProp) : SepProp := ⟨fun h => P.holds h ∧ Q.holds h⟩

theorem meet_left (A B : SepProp) : meet A B ⊢ A := fun _ h => h.1

theorem meet_right (A B : SepProp) : meet A B ⊢ B := fun _ h => h.2

end ConLecheX86.F2.Compose.FrPost.AreasZero

/-! ## The axioms of what this file adds -/
