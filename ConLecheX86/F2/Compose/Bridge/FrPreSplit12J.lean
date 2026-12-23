import ConLecheX86.Compose.Bridge.FrPreSplit8J
import ConLecheX86.Compose.Bridge.FrPreSplit4M
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutCellsM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.Bridge.FrPreSplit12J
import ConLecheX86.F2.Prove.F10.BiInit.Whole
import ConLecheX86.F2.Compose.Bridge.FrPreSplit8J
import ConLecheX86.F2.Compose.Bridge.FrPreSplit4M
import ConLecheX86.Hand.KeptTblEntry
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Layout ConLecheX86.F2.Prove.Store
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.Layout (bv0 cellsAt zeroAreas)
open ConLecheX86.F2.Prove.F0.LayoutM (gen0M)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK Hole top B mapOf)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplit3H (T12 taken4Z)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)
open ConLecheX86.Compose.Bridge.FrPreSplit4M (taken4A)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit4M (viPre vi_cells)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit8J (rest4AJ)
open ConLecheX86.Compose.FrPost.FrameJ5 (LimbLay limbLay_eq)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (capGJ CapLay)
open ConLecheX86.F2.Prove.F10.BiInit (wholeT)
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM)
open ConLecheX86.Hand.KeptTblEntry (tblEntry)

namespace ConLecheX86.F2.Compose.Bridge.FrPreSplit12J
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## Stage 4: the store tables' part -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem rest4WJ_T12 (a : CallArgs) :
    (ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ a).filter (fun p => inT T12 p.1) = ConLecheX86.F2.Compose.Bridge.FrPreSplit4M.taken4W a := by
  simp only [ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ, ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest3WJ,
    ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2WJ, ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest15WJ, ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest1WJ, ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.restWJ, List.filter_filter]
  rfl

set_option maxRecDepth 100000 in
theorem rest4ZJ_T12 : ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4ZJ.filter (inT T12) = taken4Z := by
  decide

set_option maxHeartbeats 8000000 in
theorem rest4AJ_T12 (M : LMap) (inl : Nat) :
    (rest4AJ M inl).filter (fun p => inT T12 p.1) = taken4A M.toLMap inl := by
  rfl

/-- The words left after stage 4. -/
def rest5WJ (a : CallArgs) : List (Nat × BitVec 64) := (ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ a).filter (fun p => !inT T12 p.1)

/-- The zero words left after stage 4. -/
def rest5ZJ : List Nat := ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4ZJ.filter (fun o => !inT T12 o)

def rest5AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest4AJ M inl).filter (fun p => !inT T12 p.1)

def capOffs6 : List Nat :=
  [S_SCR_BASE, S_SCR_MARK, S_TAPP_MARKR, S_TLAM_MARKR, S_TPI_MARKR, S_TGEN_MARK, S_FLUSH_N, S_PROMO_TOP,
    S_PROMO_LIMIT, S_SMALL, S_ARENA_END, S_ENV_SCAN, S_INST_MASK, S_INST_BASE, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_MASK, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_MASK2,
    ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_IDX2, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_IDX,
    ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_BASE2, ConLecheX86.Hand.Prove.F0.LxLayout.S_LX_BASE, W_INST,
    ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL]

set_option maxRecDepth 100000 in
theorem rest5ZJ_cap : rest5ZJ.filter (inT capOffs6) =
    [ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, S_FLUSH_N, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT] := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem rest5AJ_cap (M : LMap) (inl : Nat) :
    (rest5AJ M inl).filter (fun p => inT capOffs6 p.1) =
      [(W_INST, M.inst, 16 * 2 ^ M.sideMaxLog), (ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL, M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES)] := by
  rfl

/-- The words left after stage 6. -/
def rest6WJ (a : CallArgs) : List (Nat × BitVec 64) := (rest5WJ a).filter (fun p => !inT capOffs6 p.1)

/-- The zero words left after stage 6. -/
def rest6ZJ : List Nat := rest5ZJ.filter (fun o => !inT capOffs6 o)

def rest6AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest5AJ M inl).filter (fun p => !inT capOffs6 p.1)

variable [XHost]

def capWordsJ (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  [(S_SCR_BASE, (capGJ M W inl L).scrBase), (S_SCR_MARK, (capGJ M W inl L).scrMark),
    (S_PROMO_TOP, (capGJ M W inl L).promoTop), (S_PROMO_LIMIT, (capGJ M W inl L).promoLimit),
    (S_TAPP_MARKR, (capGJ M W inl L).tappMark), (S_TLAM_MARKR, (capGJ M W inl L).tlamMark),
    (S_TPI_MARKR, (capGJ M W inl L).tpiMark), (S_TGEN_MARK, (capGJ M W inl L).tgenMark),
    (S_INST_MASK, (tblEntry M W inl).zmask),
    (S_INST_BASE, (tblEntry M W inl).base), (S_ENV_SCAN, (capGJ M W inl L).envScan),
    (S_SMALL, (capGJ M W inl L).small), (S_ARENA_END, (capGJ M W inl L).arenaEnd),
    (ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_MASK, (tblEntry M W inl).mask), (ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_MASK2, (tblEntry M W inl).mask2),
    (ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_IDX2, (tblEntry M W inl).mask2 >>> 6), (ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_IDX, (tblEntry M W inl).mask >>> 5),
    (ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_BASE2, (tblEntry M W inl).base2),
    (ConLecheX86.Hand.Prove.F0.LxLayout.S_LX_BASE,
      ConLecheX86.Prove.F0.Layout.at' W ConLecheX86.Hand.Prove.F0.LxLayout.W_LX),
    (ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, ConLecheX86.Prove.F0.Layout.at' W M.pwm)]

omit [XHost] in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem rest5WJ_cap (a : CallArgs) :
    (rest5WJ a).filter (fun p => inT capOffs6 p.1) = capWordsJ (mapOf a) (Wof a) a.b.size (Lof a) := by
  simp only [rest5WJ, ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ, ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest3WJ,
    ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2WJ, ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest15WJ, ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest1WJ, ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.restWJ, List.filter_filter]
  rfl

omit [XHost] in
/-- **The INST table's log is at most the map's largest side log.** -/
theorem lgInstM_le_max (M : LMap) (inl : Nat) : lgInstM M inl ≤ M.sideMaxLog :=
  Nat.le_trans (ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le_side M inl)
    (ConLecheX86.Compose.Bridge.FrPreSplit12J.lgSideM_le M.toLMap inl)

omit [XHost] in
/-- **The second table's base is the first's plus one table's bytes**, in the form the word arrays' split writes. -/
theorem base2_entry (M : LMap) (W : BitVec 64) (inl : Nat) :
    ConLecheX86.Prove.F0.Layout.at' W M.inst + BitVec.ofNat 64 (8 * 2 ^ lgInstM M inl) =
      (tblEntry M W inl).base2 := by
  show _ = ConLecheX86.Prove.F0.Layout.at' W M.inst + BitVec.ofNat 64 (2 ^ lgInstM M inl * 8)
  rw [Nat.mul_comm 8 (2 ^ lgInstM M inl)]

omit [XHost] in
set_option maxRecDepth 100000 in
theorem capJ6 (M : LMap) (W : BitVec 64) (inl L : Nat) :
    Cells3 W (capWordsJ M W inl L) [ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, S_FLUSH_N, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT]
        [(W_INST, M.inst, 16 * 2 ^ M.sideMaxLog), (ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL, M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES)] ⊢
      CapLay M W inl L ∗ anyHeap := by
  obtain ⟨d, hd⟩ : ∃ d, 16 * 2 ^ M.sideMaxLog = 8 * (2 ^ lgInstM M inl + 2 ^ lgInstM M inl) + d :=
    ⟨16 * 2 ^ M.sideMaxLog - 8 * (2 ^ lgInstM M inl + 2 ^ lgInstM M inl), by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (lgInstM_le_max M inl); omega⟩
  simp only [Cells3, List.map_nil, List.map_cons, zeroAreas, sepConj_emp]
  rw [hd, ConLecheX86.Prove.F0.Layout.zbytes_add, ← ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero',
    ← List.replicate_append_replicate, ConLecheX86.WordArrays.pointsToWords64_append, List.length_replicate,
    base2_entry, ConLecheX86.Hand.Prove.F0.PwmLayout.pwm_bytes, ← ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero']
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_right (entails_anyHeap
    ((ConLecheX86.Prove.F0.Layout.at' W M.inst +
        BitVec.ofNat 64 (8 * (2 ^ lgInstM M inl + 2 ^ lgInstM M inl))) ↦ₛ List.replicate d 0)))
  unfold CapLay ConLecheX86.F2.Compose.OuterCap.capWords ConLecheX86.Hand.Kept.TblHead.tblHead
    ConLecheX86.F2.Prove.Kept.MemoTable.tbl1Cells
    ConLecheX86.F2.Prove.Kept.MemoTable.tbl2Cells ConLecheX86.Hand.Kept.FrLx.entryExtra
    ConLecheX86.Hand.Kept.FrPwm.entryExtra
  simp only [capWordsJ, cellsAt, sepConj_emp, tblEntry,
    S_SCR_BASE, S_SCR_MARK, S_TAPP_MARKR, S_TLAM_MARKR, S_TPI_MARKR, S_TGEN_MARK, S_FLUSH_N, S_PROMO_TOP,
    S_PROMO_LIMIT, S_SMALL, S_ARENA_END, S_ENV_SCAN, S_INST_MASK, S_INST_BASE, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_MASK, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_MASK2,
    ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_IDX2, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_IDX, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_BASE2,
    ConLecheX86.Hand.Prove.F0.LxLayout.S_LX_BASE, ConLecheX86.Hand.Prove.F0.LxLayout.W_LX,
    ConLecheX86.Hand.Kept.FrLx.lxBase, ConLecheX86.Hand.Kept.FrLx.WIN_BASE, ConLecheX86.Hand.Lx.oLxBase,
    ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, ConLecheX86.Hand.Kept.FrPwm.PWM_WORDS,
    ConLecheX86.Model.Layout.S_SCR_BASE, ConLecheX86.Model.Layout.S_SCR_MARK, ConLecheX86.Model.Layout.S_TAPP_MARK, ConLecheX86.Model.Layout.S_TLAM_MARK,
    ConLecheX86.Model.Layout.S_TPI_MARK, ConLecheX86.Model.Layout.S_TGEN_MARK, ConLecheX86.Model.Layout.S_FLUSH_N, ConLecheX86.Model.Layout.S_PROMO_TOP,
    ConLecheX86.Model.Layout.S_PROMO_LIMIT, ConLecheX86.Model.Layout.S_SMALL, ConLecheX86.Model.Layout.S_ARENA_END, ConLecheX86.Model.Layout.S_ENV_SCAN]
  ac_rfl

theorem rest5_cap (a : CallArgs) :
    Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size) ⊢
      (CapLay (mapOf a) (Wof a) a.b.size (Lof a) ∗ anyHeap) ∗
        Cells3 (Wof a) (rest6WJ a) rest6ZJ (rest6AJ (mapOf a) a.b.size) := by
  rw [ConLecheX86.Compose.Bridge.FrPreSplitM.take (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size) capOffs6,
    rest5WJ_cap, rest5ZJ_cap, rest5AJ_cap]
  · exact sepConj_mono_left (capJ6 (mapOf a) (Wof a) a.b.size (Lof a))
  all_goals rfl

/-! ## The front's view at the entry, over the map -/

/-- **The front's view image at the entry**: the store tables' (the empty bvar table and T_GEN at the map's place
and log) and the limb space's `frontNL M` zero words. -/
def viOfLM (M : LMap) (W : BitVec 64) (inl : Nat) : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img :=
  (((⟨bv0 W, gen0M M W inl⟩ : StoreTImg) : wholeT.V.Img),
    List.replicate (ConLecheX86.F2.Compose.Bridge.FrontTM.frontNL M) 0)

theorem frontTM_cells (M : LMap) (W : BitVec 64) (i : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.Img) :
    (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.cells W i =
      wholeT.V.cells W i.1 ∗
        ConLecheX86.Compose.Bridge.LimbAt W (ConLecheX86.Prove.View.WholeM.limbW M.toLMap W) i.2 :=
  rfl

theorem vi_cellsLM (M : LMap) (W : BitVec 64) (inl : Nat) (h8 : M.cLimb % 8 = 0) :
    viPre M W inl ∗ LimbLay M.toLMap W =
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT M).V.cells W (viOfLM M W inl) := by
  rw [frontTM_cells, limbLay_eq M.toLMap W h8, vi_cells]
  rfl

/-! ## The split -/

/-! ## The split -/

theorem fr_pre_split12J (a : CallArgs) (hok : ElOK a) (R : SepProp) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (Wof a + 4096#64) 2093048 ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.HoleR a ∗ R ⊢
      (LimbLay (mapOf a).toLMap (Wof a) ∗
          ConLecheX86.F2.Compose.FrPost.FrameJ5.FrLayoutJ5 (mapOf a) (Wof a) a.b.size (Lof a)) ∗
        ConLecheX86.F2.Compose.FrPost.SideLay (mapOf a) (Wof a) a.b.size ∗
        (ConLecheX86.Prove.F9.FrPreLCellsM.ownCells (mapOf a).toLMap (Wof a) ∗
          ConLecheX86.Compose.Bridge.FrPreSplitM.hPre (mapOf a).toLMap (Wof a) ∗
          (ConLecheX86.Compose.Bridge.FrPreIdsM.idWords (mapOf a).toLMap (Wof a) ∗
            ConLecheX86.Compose.Bridge.FrPreIdsM.idBytes (mapOf a).toLMap (Wof a)) ∗
          ConLecheX86.Compose.Bridge.FrPreSplitM.declPre (mapOf a).toLMap (Wof a) ∗
          ConLecheX86.Prove.F9.FrPreWords.Words (Wof a) 0#64 0#64 0#64 0#64 0#64 ∗
          ConLecheX86.F2.Compose.Bridge.FrPreSplitM.FixOwn a ∗
          ConLecheX86.F2.Compose.Bridge.FrPreSplit3M.biPre (mapOf a) (Wof a) a.b.size ∗
          ConLecheX86.Compose.Bridge.FrPreSplit3M.orderPre (mapOf a).toLMap (Wof a) ∗
          (((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).hoistBytes) ∗
            ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf) ∗
            ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cStrbuf) ∗
            zbytes (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO)) ∗
          (viPre (mapOf a) (Wof a) a.b.size ∗ Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size))) ∗
        anyHeap ∗ R := by
  have h := ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.fr_pre_split9J a hok R
  have e : Cells3 (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ a) ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4ZJ (rest4AJ (mapOf a) a.b.size) =
      viPre (mapOf a) (Wof a) a.b.size ∗ Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size) := by
    rw [ConLecheX86.Compose.Bridge.FrPreSplitM.take (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ a) ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4ZJ
        (rest4AJ (mapOf a) a.b.size) T12,
      rest4WJ_T12, rest4ZJ_T12, rest4AJ_T12, ConLecheX86.F2.Compose.Bridge.FrPreSplit4M.taken4_eq]
    all_goals rfl
  rw [e, ConLecheX86.F2.Compose.FrPost.FrameJ5.frLayoutJ_split] at h
  exact h

end ConLecheX86.F2.Compose.Bridge.FrPreSplit12J

/-! ## The axioms of what this file adds -/
