import ConLecheX86.Hand.Prove.F0.XlimWord
import ConLecheX86.F2.Compose.AgainCells
import ConLecheX86.Hand.Kept.FrLater
import ConLecheX86.Compose.Bridge.FrPreSplit8J
import ConLecheX86.Hand.PinTie.KRfl
import ConLecheX86.Compose.Bridge.FrPreSplit4M
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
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

/-! ## Stage 4: the store tables' part and the word `S_GAPS` -/

/-- The state word that holds `S_GAPS` in its low half: zero at the entry, no word the text writes there. -/
def S_GAPS : Nat := 3696

/-- Stage 4's pick: the table view's and `S_GAPS`. -/
def T12G : List Nat := T12 ++ [S_GAPS]

#kernel_rfl rest4WJ_T12_fn (fun (a : CallArgs) => (ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ a).filter (fun p => inT T12G p.1))
  (fun (a : CallArgs) => ConLecheX86.F2.Compose.Bridge.FrPreSplit4M.taken4W a)

theorem rest4WJ_T12 (a : CallArgs) :
    (ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ a).filter (fun p => inT T12G p.1) = ConLecheX86.F2.Compose.Bridge.FrPreSplit4M.taken4W a := congrFun rest4WJ_T12_fn a

#kernel_rfl rest4ZJ_T12_fn (ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4ZJ.filter (inT T12G))
  (taken4Z ++ [S_GAPS])

theorem rest4ZJ_T12 : ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4ZJ.filter (inT T12G) = taken4Z ++ [S_GAPS] := rest4ZJ_T12_fn

#kernel_rfl rest4AJ_T12_fn (fun (M : LMap) (inl : Nat) => (rest4AJ M inl).filter (fun p => inT T12G p.1))
  (fun (M : LMap) (inl : Nat) => taken4A M.toLMap inl)

theorem rest4AJ_T12 (M : LMap) (inl : Nat) :
    (rest4AJ M inl).filter (fun p => inT T12G p.1) = taken4A M.toLMap inl := congrFun (congrFun rest4AJ_T12_fn M) inl

/-- One zero word more. -/
theorem cells3_zero (W : BitVec 64) (lw : List (Nat × BitVec 64)) (lz : List Nat) (la : List (Nat × Nat × Nat)) (o : Nat) :
    Cells3 W lw (lz ++ [o]) la = Cells3 W lw lz la ∗ ((W + BitVec.ofNat 64 o) ↦₆₄ 0#64) := by
  unfold Cells3
  rw [List.map_append, ConLecheX86.Prove.F0.Layout.cellsAt_append]
  simp only [List.map_cons, List.map_nil, cellsAt, sepConj_emp]
  ac_rfl

/-- The words left after stage 4. -/
def rest5WJ (a : CallArgs) : List (Nat × BitVec 64) := (ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ a).filter (fun p => !inT T12G p.1)

/-- The zero words left after stage 4. -/
def rest5ZJ : List Nat := ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4ZJ.filter (fun o => !inT T12G o)

def rest5AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest4AJ M inl).filter (fun p => !inT T12G p.1)

/-- The state word that holds the running walk's number and the older one (two u32): zero at the entry, no word the text writes there. -/
def S_WN_NUM : Nat := 3640

/-- The word whose upper half (`3660`) says when a closing begins to ask: zero at the entry, no word the text writes there. -/
def S_CTX_FIRST : Nat := 3656

/-- The last number given to a place (`S_CTX_SER`): zero at the entry, no word the text writes there. -/
def S_CTX_SER : Nat := 3664

/-- The word that carries a term from `whnf_core` to the head machine: zero at the entry, no word the text writes there. -/
def S_HEAD_SCR : Nat := 3712

def S_MQ_PLACE : Nat := 3744
def S_MQ_GATE : Nat := 3824
def S_MQ_CRED : Nat := 3832

/-- The two words of the heads that come back: zero at the entry, no word the text writes there. -/
def S_HEAD_ON : Nat := 3848
def S_SUM_OFF : Nat := 3752

/-- How many nests are open whose bodies are inferred (`S_DEEP_OPEN`): zero at the entry, no word the text writes there. -/
def S_DEEP_OPEN : Nat := 3760

def S_DEEP_SEEN : Nat := 3768

/-- The number of names given (`S_CTX_TOP`): zero at the entry, no word the text writes there. -/
def S_CTX_TOP : Nat := 3672

/-- The closing walk's word (`S_CTX_LOW`): zero at the entry, no word the text writes there. -/
def S_CTX_LOW : Nat := 3680

/-- The nine words of the list of far numbers (its mask, its room and its place, the three words of the last question, the three counters): zero at the entry, no word the
text writes there. -/
def farOffs : List Nat := [3720, 3728, 3736, 3776, 3784, 3792, 3800, 3808, 3816]

/-- **The list's memory at the entry**: its words 0, its area zero. -/
def FarZ (M : LMap) (W : BitVec 64) : SepProp :=
  (((W + 3720#64) ↦₆₄ 0#64) ∗ ((W + 3728#64) ↦₆₄ 0#64) ∗ ((W + 3736#64) ↦₆₄ 0#64)) ∗
    (((W + 3776#64) ↦₆₄ 0#64) ∗ ((W + 3784#64) ↦₆₄ 0#64) ∗ ((W + 3792#64) ↦₆₄ 0#64)) ∗
    (((W + 3800#64) ↦₆₄ 0#64) ∗ ((W + 3808#64) ↦₆₄ 0#64) ∗ ((W + 3816#64) ↦₆₄ 0#64)) ∗
    zbytes (ConLecheX86.Prove.F0.Layout.at' W M.far) (16 * 2 ^ M.farMaxLog)

/-- The two words of the reader's level name masks: zero at the entry, no word the text writes there. -/
def maskZeros : List Nat := [4032, 4040]

/-- **Those words at the entry**, with the bound of the expressions' masks (`S_XMLIM`), which the text writes, and the levels' masks (`MasksLayout.W_LMSK`), all zero. -/
def MskZ (W : BitVec 64) (xl : Nat) : SepProp := ((W + 4032#64) ↦₆₄ 0#64) ∗ ((W + 4040#64) ↦₆₄ 0#64) ∗ ((W + 4048#64) ↦₆₄ ConLecheX86.Prove.F0.Layout.nb xl) ∗
  zbytes (W + 57741376#64) 524288

def capOffs6 : List Nat :=
  [S_SCR_BASE, S_SCR_MARK, S_TAPP_MARKR, S_TLAM_MARKR, S_TPI_MARKR, S_TGEN_MARK, S_FLUSH_N, S_PROMO_TOP,
    S_PROMO_LIMIT, S_SMALL, S_ARENA_END, S_ENV_SCAN, S_INST_MASK, S_INST_BASE, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_MASK, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_MASK2,
    ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_IDX2, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_IDX,
    ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_BASE2, ConLecheX86.Hand.Prove.F0.LxLayout.S_LX_BASE, W_INST,
    ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL,
    S_WN_NUM, ConLecheX86.F2.Prove.F0.LayoutJoinM.S_WN_D1, S_CTX_TOP, S_CTX_LOW, S_CTX_FIRST, S_CTX_SER, S_HEAD_SCR, S_MQ_PLACE, S_SUM_OFF, S_DEEP_OPEN, S_DEEP_SEEN, S_MQ_GATE, S_MQ_CRED, S_HEAD_ON,
    ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.AskLayout.S_ASK_BASE, ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL,
    ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR2_BASE, ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR_ROOM, ConLecheX86.Hand.Prove.F0.X2Words.S_X2_BASE, ConLecheX86.Hand.Prove.F0.X2Words.S_X2_ON, 3888, 3896, 3904, 3912, 3920, 3928, 3936, 3944, 3992, 4000, 4008, 4016, 4024, ConLecheX86.F2.Prove.F0.LayoutJoinM.S_WK_MARK, ConLecheX86.F2.Prove.F0.LayoutJoinM.S_PLACE_SPENT] ++
    farOffs ++ [ConLecheX86.Hand.Prove.F0.FarLayout.W_FAR_FULL, ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL, ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_FULL, ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA] ++ maskZeros ++ [ConLecheX86.Hand.Prove.F0.XlimWord.S_XMLIM]

#kernel_rfl rest5ZJ_cap_fn (rest5ZJ.filter (inT capOffs6))
  (([ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, S_FLUSH_N, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT, S_WN_NUM, S_CTX_FIRST, S_CTX_SER,
      S_CTX_TOP, S_CTX_LOW, S_HEAD_SCR, 3720, 3728, 3736, S_MQ_PLACE, S_SUM_OFF, S_DEEP_OPEN, S_DEEP_SEEN, 3776, 3784, 3792, 3800, 3808, 3816, S_MQ_GATE, S_MQ_CRED, S_HEAD_ON, 3888, 3896, 3904, 3912, 3920, 3928, 3936, 3944, 3992, 4000, 4008, 4016, 4024, 4032, 4040] : List Nat))

theorem rest5ZJ_cap :
    rest5ZJ.filter (inT capOffs6) =
    [ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, S_FLUSH_N, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT, S_WN_NUM, S_CTX_FIRST, S_CTX_SER,
      S_CTX_TOP, S_CTX_LOW, S_HEAD_SCR, 3720, 3728, 3736, S_MQ_PLACE, S_SUM_OFF, S_DEEP_OPEN, S_DEEP_SEEN, 3776, 3784, 3792, 3800, 3808, 3816, S_MQ_GATE, S_MQ_CRED, S_HEAD_ON, 3888, 3896, 3904, 3912, 3920, 3928, 3936, 3944, 3992, 4000, 4008, 4016, 4024, 4032, 4040] := rest5ZJ_cap_fn

#kernel_rfl rest5AJ_cap_fn (fun (M : LMap) (inl : Nat) => (rest5AJ M inl).filter (fun p => inT capOffs6 p.1))
  (fun (M : LMap) (inl : Nat) => [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES),
        (ConLecheX86.Hand.Prove.F0.FarLayout.W_FAR_FULL, M.far, 16 * 2 ^ M.farMaxLog), (W_INST, M.inst, 16 * 2 ^ M.sideMaxLog), (ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL, M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES),
        (ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL, M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES),
        (ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL, M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES),
        (ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_FULL, M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES),
        (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES)])

theorem rest5AJ_cap (M : LMap) (inl : Nat) :
    (rest5AJ M inl).filter (fun p => inT capOffs6 p.1) =
      [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES),
        (ConLecheX86.Hand.Prove.F0.FarLayout.W_FAR_FULL, M.far, 16 * 2 ^ M.farMaxLog), (W_INST, M.inst, 16 * 2 ^ M.sideMaxLog), (ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL, M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES),
        (ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL, M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES),
        (ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL, M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES),
        (ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_FULL, M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES),
        (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES)] := congrFun (congrFun rest5AJ_cap_fn M) inl

/-- The words left after stage 6. -/
def rest6WJ (a : CallArgs) : List (Nat × BitVec 64) := (rest5WJ a).filter (fun p => !inT capOffs6 p.1)

/-- The zero words left after stage 6. -/
def rest6ZJ : List Nat := rest5ZJ.filter (fun o => !inT capOffs6 o)

def rest6AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest5AJ M inl).filter (fun p => !inT capOffs6 p.1)

variable [XHost]

def capWordsJ0 (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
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
    (ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, ConLecheX86.Prove.F0.Layout.at' W M.pwm),
    (ConLecheX86.Hand.Prove.F0.AskLayout.S_ASK_BASE, ConLecheX86.Prove.F0.Layout.at' W M.ask),
    (ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR2_BASE, ConLecheX86.Prove.F0.Layout.at' W M.pair2),
    (ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR_ROOM, ConLecheX86.Hand.Prove.F0.Pair2Words.roomNumW),
    (ConLecheX86.Hand.Prove.F0.XlimWord.S_XMLIM, ConLecheX86.Prove.F0.Layout.nb (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM M inl)),
    (ConLecheX86.Hand.Prove.F0.X2Words.S_X2_BASE, ConLecheX86.Prove.F0.Layout.at' W M.x2), (ConLecheX86.Hand.Prove.F0.X2Words.S_X2_ON, ConLecheX86.Hand.Prove.F0.X2Words.x2TopW),
    (ConLecheX86.F2.Prove.F0.LayoutJoinM.S_WN_D1, ConLecheX86.Hand.Kept.wnStep), (ConLecheX86.F2.Prove.F0.LayoutJoinM.S_WK_MARK, ConLecheX86.Hand.KeptTblEntry.softMark M W)]

def capWordsJ (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  capWordsJ0 M W inl L ++ [(ConLecheX86.F2.Prove.F0.LayoutJoinM.S_PLACE_SPENT, ConLecheX86.F2.Prove.F0.LayoutJoinM.spentOf M)]

omit [XHost] in
theorem words_spent (M : LMap) (W : BitVec 64) (inl L : Nat) :
    cellsAt W (capWordsJ M W inl L) ⊢ ConLecheX86.F2.Prove.Ctx.placeSpent W ∗ cellsAt W (capWordsJ0 M W inl L) := by
  rw [capWordsJ, ConLecheX86.Prove.F0.Layout.cellsAt_append, sepConj_comm]
  refine sepConj_mono_left ?_
  show ((W + 3976#64) ↦₆₄ ConLecheX86.F2.Prove.F0.LayoutJoinM.spentOf M) ∗ emp ⊢ _
  rw [sepConj_emp]
  exact ConLecheX86.F2.Prove.Ctx.placeSpent_in W _

omit [XHost] in
#kernel_rfl rest5WJ_cap_fn (fun (a : CallArgs) => (rest5WJ a).filter (fun p => inT capOffs6 p.1))
  (fun (a : CallArgs) => capWordsJ (mapOf a) (Wof a) a.b.size (Lof a))

omit [XHost] in
theorem rest5WJ_cap (a : CallArgs) :
    (rest5WJ a).filter (fun p => inT capOffs6 p.1) = capWordsJ (mapOf a) (Wof a) a.b.size (Lof a) := congrFun rest5WJ_cap_fn a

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
/-- The table of the states met before is `ASK_WORDS` words. -/
theorem ask_words : ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES = 8 * ConLecheX86.Hand.Kept.FrAsk.ASK_WORDS := by
  rw [ConLecheX86.Hand.Kept.FrAsk.ASK_WORDS_eq]; rfl

omit [XHost] in
/-- The word of the room and the number is the image's two words of four bytes. -/
theorem roomNum_halves (W : BitVec 64) :
    ((W + 3856#64) ↦₆₄ ConLecheX86.Hand.Prove.F0.Pair2Words.roomNumW) =
      (((W + 3856#64) ↦₃₂ BitVec.ofNat 32 ConLecheX86.F2.Prove.Kept.PairHome.hBound) ∗ ((W + 3860#64) ↦₃₂ 1#32)) := by
  have e : W + 3856#64 + 4#64 = W + 3860#64 := by rw [BitVec.add_assoc]; rfl
  rw [X86WP.Heap.pointsTo64_halves, e]
  rfl

/-- The list of the questions that are asked later with its two words, as the entry finds it: every word 0. -/
def LaterZ (W : BitVec 64) : SepProp := ConLecheX86.Hand.Kept.FrLater.entryZ W

omit [XHost] in
theorem x2_zero (b : BitVec 64) :
    (b ↦ₛ List.replicate ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES 0) = (b ↦₆₄* List.replicate (2 ^ ConLecheX86.F2.Prove.Kept.SecondX.x2Lg) 0#64) := by
  have e : ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES = 8 * 2 ^ ConLecheX86.F2.Prove.Kept.SecondX.x2Lg := by decide
  rw [e, ← ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero']

omit [XHost] in
theorem wka_zero (W : BitVec 64) : (ConLecheX86.Prove.F0.Layout.at' W ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA ↦ₛ List.replicate ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES 0) = ConLecheX86.Hand.Kept.WkZero.WkRow W := by
  rw [ConLecheX86.Hand.Kept.WkZero.wka_bytes, ← ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero']
  rfl

omit [XHost] in
theorem lenOn_halves (W : BitVec 64) : ((W + 3888#64) ↦₆₄ 0#64) = (((W + 3888#64) ↦₃₂ 0#32) ∗ ((W + 3892#64) ↦₃₂ 0#32)) := by
  have e : W + 3888#64 + 4#64 = W + 3892#64 := by rw [BitVec.add_assoc]; rfl
  rw [X86WP.Heap.pointsTo64_halves, e]
  rfl

omit [XHost] in
theorem kept_halves (W : BitVec 64) : ((W + 3912#64) ↦₆₄ 0#64) = (((W + 3912#64) ↦₃₂ 0#32) ∗ ((W + 3916#64) ↦₃₂ 0#32)) := by
  have e : W + 3912#64 + 4#64 = W + 3916#64 := by rw [BitVec.add_assoc]; rfl
  rw [pointsTo64_halves, e]; rfl

omit [XHost] in
theorem x2Top_halves (W : BitVec 64) :
    ((W + 3872#64) ↦₆₄ ConLecheX86.Hand.Prove.F0.X2Words.x2TopW) = (((W + 3872#64) ↦₃₂ 0#32) ∗ ((W + 3876#64) ↦₃₂ BitVec.ofNat 32 1)) := by
  have e : W + 3872#64 + 4#64 = W + 3876#64 := by rw [BitVec.add_assoc]; rfl
  rw [X86WP.Heap.pointsTo64_halves, e]
  rfl

omit [XHost] in
theorem places_zero (W : BitVec 64) :
    (ConLecheX86.Prove.F0.Layout.at' W ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER ↦ₛ List.replicate ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES 0) =
      (((W + 54525952#64) ↦₆₄* List.replicate 65536 0#64) ∗ ((W + 55050240#64) ↦₆₄* List.replicate 131072 0#64)) ∗
        ((W + 56098816#64) ↦₆₄* List.replicate ConLecheX86.Prove.Kept.SPARE_WORDS 0#64) ∗ (ConLecheX86.Hand.Kept.FrAsk.rkBase W ↦₆₄* List.replicate ConLecheX86.Hand.Kept.FrRk.RK_WORDS 0#64) ∗
        (ConLecheX86.Hand.Kept.FrAsk.hotBase W ↦₆₄* List.replicate ConLecheX86.Hand.Prove.F0.CellsLayout.HOT_WORDS 0#64) ∗ ((W + 57704448#64) ↦ₛ List.replicate 561216 0) ∗
        ConLecheX86.Hand.Kept.WkZero.WkFirst W ∗ ((W + 58527872#64) ↦ₛ List.replicate 192384 0) ∗ LaterZ W := by
  have e : ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES = 8 * 65536 + (8 * 131072 + (8 * 65536 + (8 * 131072 + (8 * 4096 + (561216 + (8 * 8 + (8 * 32768 + (192384 + 8 * (8 + 1048568))))))))) := rfl
  have a1 : ConLecheX86.Prove.F0.Layout.at' W ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER = W + 54525952#64 := rfl
  have a2 : W + 54525952#64 + BitVec.ofNat 64 (8 * 65536) = W + 55050240#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : W + 55050240#64 + BitVec.ofNat 64 (8 * 131072) = W + 56098816#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : W + 56098816#64 + BitVec.ofNat 64 (8 * 65536) = ConLecheX86.Hand.Kept.FrAsk.rkBase W := by rw [BitVec.add_assoc]; rfl
  have a5 : ConLecheX86.Hand.Kept.FrAsk.rkBase W + BitVec.ofNat 64 (8 * 131072) = ConLecheX86.Hand.Kept.FrAsk.hotBase W := by
    show W + 56623104#64 + BitVec.ofNat 64 (8 * 131072) = W + 57671680#64
    rw [BitVec.add_assoc]; rfl
  have a6 : ConLecheX86.Hand.Kept.FrAsk.hotBase W + BitVec.ofNat 64 (8 * 4096) = W + 57704448#64 := by
    show W + 57671680#64 + BitVec.ofNat 64 (8 * 4096) = W + 57704448#64
    rw [BitVec.add_assoc]; rfl
  have a7 : W + 57704448#64 + BitVec.ofNat 64 561216 = W + 58265664#64 := by rw [BitVec.add_assoc]; rfl
  have a8 : W + 58265664#64 + BitVec.ofNat 64 (8 * 8) = W + 58265728#64 := by rw [BitVec.add_assoc]; rfl
  have a9 : W + 58265728#64 + BitVec.ofNat 64 (8 * 32768) = W + 58527872#64 := by rw [BitVec.add_assoc]; rfl
  have a10 : W + 58527872#64 + BitVec.ofNat 64 192384 = W + 58720256#64 := by rw [BitVec.add_assoc]; rfl
  unfold LaterZ ConLecheX86.Hand.Kept.FrLater.entryZ ConLecheX86.Hand.Kept.WkZero.WkFirst
  rw [ConLecheX86.Hand.Kept.FrLater.WORDS_eq]
  rw [ConLecheX86.Prove.Kept.SPARE_WORDS_eq, ConLecheX86.Hand.Kept.FrRk.RK_WORDS_eq, show ConLecheX86.Hand.Prove.F0.CellsLayout.HOT_WORDS = 4096 from rfl, ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero',
    ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', e, a1, ConLecheX86.Prove.F0.Layout.zbytes_add, a2, ConLecheX86.Prove.F0.Layout.zbytes_add, a3,
    ConLecheX86.Prove.F0.Layout.zbytes_add, a4, ConLecheX86.Prove.F0.Layout.zbytes_add, a5, ConLecheX86.Prove.F0.Layout.zbytes_add, a6, ConLecheX86.Prove.F0.Layout.zbytes_add, a7, ConLecheX86.Prove.F0.Layout.zbytes_add, a8,
    ConLecheX86.Prove.F0.Layout.zbytes_add, a9, ConLecheX86.Prove.F0.Layout.zbytes_add, a10]
  ac_rfl

omit [XHost] in
theorem ac_gap (x y z u l : SepProp) : x ∗ y ∗ z ∗ u ∗ l = l ∗ ((y ∗ z) ∗ (x ∗ u)) := by ac_rfl

omit [XHost] in
theorem ac_notes (s f a b x l c g : SepProp) : (((s ∗ f) ∗ (a ∗ b ∗ x)) ∗ c) ∗ (l ∗ g) = (((s ∗ f) ∗ (a ∗ b ∗ x ∗ l)) ∗ c) ∗ g := by ac_rfl

omit [XHost] in
/-- The gap behind the table of the heads that come back holds the place of the state block's copy, the word 0 behind it and, up to its end, the levels' masks. -/
theorem gap_again (W : BitVec 64) :
    ((W + 57704448#64) ↦ₛ List.replicate 561216 0) ⊢ zbytes (W + 57741376#64) 524288 ∗ (ConLecheX86.F2.Compose.Again0 W ∗ anyHeap) := by
  have e : 561216 = 32768 + (4096 + (8 * 1 + (56 + 524288))) := rfl
  have a1 : W + 57704448#64 + BitVec.ofNat 64 32768 = W + 57737216#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : W + 57737216#64 + BitVec.ofNat 64 4096 = W + 57741312#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : W + 57741312#64 + BitVec.ofNat 64 (8 * 1) = W + 57741320#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : W + 57741320#64 + BitVec.ofNat 64 56 = W + 57741376#64 := by rw [BitVec.add_assoc]; rfl
  have w1 : ((W + 57741312#64) ↦ₛ List.replicate (8 * 1) 0) = ((W + 57741312#64) ↦₆₄ 0#64) := by
    rw [← ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero']
    show ((W + 57741312#64) ↦₆₄ 0#64) ∗ emp = _
    rw [sepConj_emp]
  have r1 : ((W + 57737216#64) ↦ₛ List.replicate 4096 0) ⊢ memRegion (W + 57737216#64) 4096 := ConLecheX86.Prove.F9.ClCheck.zb_region _ 4096
  rw [e, ConLecheX86.Prove.F0.Layout.zbytes_add, a1, ConLecheX86.Prove.F0.Layout.zbytes_add, a2, ConLecheX86.Prove.F0.Layout.zbytes_add, w1, a3, ConLecheX86.Prove.F0.Layout.zbytes_add, a4]
  unfold ConLecheX86.F2.Compose.Again0
  refine entails_trans (sepConj_mono_right (sepConj_mono_left r1)) ?_
  exact entails_trans (Entails.of_eq (ac_gap _ _ _ _ _)) (sepConj_mono_right (sepConj_mono_right (entails_anyHeap _)))

omit [XHost] in
theorem door_zero (W : BitVec 64) :
    (((W + 3920#64) ↦₆₄ 0#64) ∗ ((W + 3928#64) ↦₆₄ 0#64)) ∗ (((W + 3992#64) ↦₆₄ 0#64) ∗ (((W + 4008#64) ↦₆₄ 0#64) ∗ (((W + 4016#64) ↦₆₄ 0#64) ∗ ((W + 4024#64) ↦₆₄ 0#64)))) ⊢
      ConLecheX86.Hand.Kept.WkTab.doorCells W ∗ ((W + 3932#64) ↦₃₂ 0#32) := by
  have e1 : W + 3928#64 + 4#64 = W + 3932#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : W + 4016#64 + 4#64 = W + 4020#64 := by rw [BitVec.add_assoc]; rfl
  rw [pointsTo64_halves (W + 3928#64), pointsTo64_halves (W + 4016#64), e1, e2]
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = (((W + 3920#64) ↦₆₄ 0#64) ∗ (((W + 3928#64) ↦₃₂ _) ∗ (((W + 3992#64) ↦₆₄ 0#64) ∗ (((W + 4008#64) ↦₆₄ 0#64) ∗ (((W + 4016#64) ↦₃₂ _) ∗ ((W + 4024#64) ↦₆₄ 0#64)))))) ∗
    (((W + 4020#64) ↦₃₂ _) ∗ ((W + 3932#64) ↦₃₂ _)))) ?_
  refine entails_trans (sepConj_mono (ConLecheX86.Hand.Kept.WkTab.door_in W ⟨0#64, _, 0#64, 0#64, _, 0#64⟩) (sepConj_mono_left (ConLecheX86.Hand.Kept.WkTab.word_bytes _ _))) ?_
  exact Entails.of_eq (sepConj_assoc _ _ _).symm

omit [XHost] in
theorem zeros_door (W : BitVec 64) :
    cellsAt W ([ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, S_FLUSH_N, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT, S_WN_NUM,
        S_CTX_FIRST, S_CTX_SER, S_CTX_TOP, S_CTX_LOW, S_HEAD_SCR, 3720, 3728, 3736, S_MQ_PLACE, S_SUM_OFF, S_DEEP_OPEN, S_DEEP_SEEN, 3776, 3784, 3792, 3800, 3808, 3816, S_MQ_GATE, S_MQ_CRED, S_HEAD_ON, 3888, 3896, 3904, 3912, 3920, 3928, 3936, 3944, 3992, 4000, 4008, 4016, 4024, 4032, 4040].map (·, 0#64)) ⊢ ConLecheX86.Hand.Kept.WkTab.doorCells W ∗ (((W + 3932#64) ↦₃₂ 0#32) ∗
      cellsAt W ([ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, S_FLUSH_N, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT, S_WN_NUM,
        S_CTX_FIRST, S_CTX_SER, S_CTX_TOP, S_CTX_LOW, S_HEAD_SCR, 3720, 3728, 3736, S_MQ_PLACE, S_SUM_OFF, S_DEEP_OPEN, S_DEEP_SEEN, 3776, 3784, 3792, 3800, 3808, 3816, S_MQ_GATE, S_MQ_CRED, S_HEAD_ON, 3888, 3896, 3904, 3912, 3936, 3944, 4000, 4032, 4040].map (·, 0#64))) := by
  simp only [List.map_nil, List.map_cons, cellsAt, sepConj_emp]
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((((W + 3920#64) ↦₆₄ 0#64) ∗ ((W + 3928#64) ↦₆₄ 0#64)) ∗ (((W + 3992#64) ↦₆₄ 0#64) ∗ (((W + 4008#64) ↦₆₄ 0#64) ∗ (((W + 4016#64) ↦₆₄ 0#64) ∗ ((W + 4024#64) ↦₆₄ 0#64))))) ∗ _))
    (entails_trans (sepConj_mono_left (door_zero W)) (Entails.of_eq (sepConj_assoc _ _ _)))

omit [XHost] in
set_option maxRecDepth 100000 in
theorem capJ6 (M : LMap) (W : BitVec 64) (inl L : Nat) :
    Cells3 W (capWordsJ M W inl L) [ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, S_FLUSH_N, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT, S_WN_NUM,
        S_CTX_FIRST, S_CTX_SER, S_CTX_TOP, S_CTX_LOW, S_HEAD_SCR, 3720, 3728, 3736, S_MQ_PLACE, S_SUM_OFF, S_DEEP_OPEN, S_DEEP_SEEN, 3776, 3784, 3792, 3800, 3808, 3816, S_MQ_GATE, S_MQ_CRED, S_HEAD_ON, 3888, 3896, 3904, 3912, 3920, 3928, 3936, 3944, 3992, 4000, 4008, 4016, 4024, 4032, 4040]
        [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES),
        (ConLecheX86.Hand.Prove.F0.FarLayout.W_FAR_FULL, M.far, 16 * 2 ^ M.farMaxLog), (W_INST, M.inst, 16 * 2 ^ M.sideMaxLog), (ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL, M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES),
        (ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL, M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES),
        (ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL, M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES),
        (ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_FULL, M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES),
        (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES)] ⊢
      ((((W + 2184#64) ↦₆₄ ConLecheX86.Compose.OuterCap.smallBit L) ∗ FarZ M W) ∗ MskZ W (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM M inl)) ∗ (CapLay M W inl L ∗ (ConLecheX86.F2.Compose.Again0 W ∗ anyHeap)) := by
  rw [← sepConj_assoc]
  unfold MskZ
  refine entails_trans ?_ (Entails.of_eq (ac_notes _ _ _ _ _ _ _ _))
  obtain ⟨d, hd⟩ : ∃ d, 16 * 2 ^ M.sideMaxLog = 8 * (2 ^ lgInstM M inl + 2 ^ lgInstM M inl) + d :=
    ⟨16 * 2 ^ M.sideMaxLog - 8 * (2 ^ lgInstM M inl + 2 ^ lgInstM M inl), by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (lgInstM_le_max M inl); lia⟩
  refine entails_trans (sepConj_mono (words_spent M W inl L) (sepConj_mono_left (zeros_door W))) ?_
  simp only [List.map_nil, List.map_cons, zeroAreas, sepConj_emp]
  rw [hd, ConLecheX86.Prove.F0.Layout.zbytes_add, ← ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero',
    ← List.replicate_append_replicate, ConLecheX86.WordArrays.pointsToWords64_append, List.length_replicate,
    base2_entry, ConLecheX86.Hand.Prove.F0.PwmLayout.pwm_bytes, ← ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', ask_words,
    ← ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', ConLecheX86.Hand.Kept.FrHome.home_bytes, ← ConLecheX86.Compose.Bridge.FrPreSplit12J.words64_zero', places_zero, x2_zero, wka_zero]
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_right (entails_trans (sepConj_mono_left (gap_again W)) (by
    rw [sepConj_assoc, sepConj_assoc]
    exact sepConj_mono_right (sepConj_mono_right (entails_anyHeap (anyHeap ∗ (((ConLecheX86.Prove.F0.Layout.at' W M.inst +
        BitVec.ofNat 64 (8 * (2 ^ lgInstM M inl + 2 ^ lgInstM M inl))) ↦ₛ List.replicate d 0) ∗ ((W + 3872#64) ↦₃₂ 0#32) ∗ ((W + 3916#64) ↦₃₂ 0#32) ∗ ((W + 3932#64) ↦₃₂ 0#32) ∗ ((W + 58527872#64) ↦ₛ List.replicate 192384 0))))))))
  unfold LaterZ FarZ CapLay ConLecheX86.F2.Compose.OuterCap.capWordsNS ConLecheX86.Hand.Kept.TblHead.tblHead
    ConLecheX86.F2.Prove.Kept.MemoTable.tbl1Cells
    ConLecheX86.F2.Prove.Kept.MemoTable.tbl2Cells ConLecheX86.Hand.Kept.FrLx.entryExtra
    ConLecheX86.Hand.Kept.FrPwm.entryExtra ConLecheX86.Hand.Kept.FrCtx.entryExtra ConLecheX86.Hand.Kept.FrXs.entryExtra ConLecheX86.Hand.Kept.HmW.zeros ConLecheX86.Hand.Kept.FrAsk.entryExtra ConLecheX86.Hand.Kept.FrHome.entryExtra ConLecheX86.Hand.Kept.WkZero.WkZ
  unfold ConLecheX86.F2.Prove.Kept.SecondX.X2Cells ConLecheX86.F2.Prove.Kept.SecondX.x2Entry
  rw [← sepConj_assoc ((W + 3856#64) ↦₃₂ _), ← roomNum_halves]
  rw [show (tblEntry M W inl).num = ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark M W) from rfl, ConLecheX86.Hand.Kept.TblHead.numHead_entry]
  generalize ((W + 54525952#64) ↦₆₄* List.replicate 65536 0#64) = Z1
  generalize ((W + 55050240#64) ↦₆₄* List.replicate 131072 0#64) = Z2
  generalize (ConLecheX86.Hand.Kept.FrAsk.rkBase W ↦₆₄* List.replicate ConLecheX86.Hand.Kept.FrRk.RK_WORDS 0#64) = Z3
  generalize ((W + 56098816#64) ↦₆₄* List.replicate ConLecheX86.Prove.Kept.SPARE_WORDS 0#64) = Z4
  generalize ((W + 57704448#64) ↦ₛ List.replicate 561216 0) = Z7
  generalize ((W + 58527872#64) ↦ₛ List.replicate 192384 0) = Z9
  generalize ConLecheX86.Hand.Kept.WkZero.WkFirst W = Z10
  generalize ConLecheX86.Hand.Kept.WkTab.doorCells W = Z12
  generalize ConLecheX86.F2.Prove.Ctx.placeSpent W = Z13
  generalize ConLecheX86.Hand.Kept.FrLater.entryZ W = Z8
  generalize (ConLecheX86.Prove.F0.Layout.at' W M.pair2 ↦₆₄* List.replicate ConLecheX86.Hand.Kept.FrHome.HOME_WORDS 0#64) = Z6
  generalize ConLecheX86.Hand.Kept.WkZero.WkRow W = Z9
  generalize (ConLecheX86.Prove.F0.Layout.at' W M.x2 ↦₆₄* List.replicate (2 ^ ConLecheX86.F2.Prove.Kept.SecondX.x2Lg) 0#64) = Z7
  generalize (ConLecheX86.Hand.Kept.FrAsk.hotBase W ↦₆₄* List.replicate ConLecheX86.Hand.Prove.F0.CellsLayout.HOT_WORDS 0#64) = Z5
  simp only [capWordsJ0, capGJ, cellsAt, sepConj_emp, tblEntry, zbytes,
    S_SCR_BASE, S_SCR_MARK, S_TAPP_MARKR, S_TLAM_MARKR, S_TPI_MARKR, S_TGEN_MARK, S_FLUSH_N, S_PROMO_TOP,
    S_PROMO_LIMIT, S_SMALL, S_ARENA_END, S_ENV_SCAN, S_INST_MASK, S_INST_BASE, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_SLOT, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_MASK, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_MASK2,
    ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_IDX2, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_IDX, ConLecheX86.Hand.Prove.F0.MemoLayout.S_IM_BASE2,
    ConLecheX86.Hand.Prove.F0.LxLayout.S_LX_BASE, ConLecheX86.Hand.Prove.F0.LxLayout.W_LX,
    ConLecheX86.Hand.Kept.FrLx.lxBase, ConLecheX86.Hand.Kept.FrLx.WIN_BASE, ConLecheX86.Hand.Lx.oLxBase,
    S_WN_NUM, ConLecheX86.F2.Prove.F0.LayoutJoinM.S_WN_D1, ConLecheX86.F2.Prove.F0.LayoutJoinM.S_WK_MARK, S_CTX_TOP, S_CTX_LOW, S_CTX_FIRST, S_CTX_SER, S_HEAD_SCR, S_MQ_PLACE, S_SUM_OFF, S_DEEP_OPEN, S_DEEP_SEEN, S_MQ_GATE, S_MQ_CRED, S_HEAD_ON, ConLecheX86.Hand.Prove.F0.AskLayout.S_ASK_BASE,
    ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR2_BASE, ConLecheX86.Hand.Prove.F0.Pair2Words.S_PAIR_ROOM, ConLecheX86.Hand.Prove.F0.X2Words.S_X2_BASE, ConLecheX86.Hand.Prove.F0.X2Words.S_X2_ON, ConLecheX86.Hand.Prove.F0.XlimWord.S_XMLIM, ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_BASE, ConLecheX86.Hand.Prove.F0.PwmLayout.S_PWM_COUNT, ConLecheX86.Hand.Kept.FrPwm.PWM_WORDS,
    ConLecheX86.Model.Layout.S_SCR_BASE, ConLecheX86.Model.Layout.S_SCR_MARK, ConLecheX86.Model.Layout.S_TAPP_MARK, ConLecheX86.Model.Layout.S_TLAM_MARK,
    ConLecheX86.Model.Layout.S_TPI_MARK, ConLecheX86.Model.Layout.S_TGEN_MARK, ConLecheX86.Model.Layout.S_FLUSH_N, ConLecheX86.Model.Layout.S_PROMO_TOP,
    ConLecheX86.Model.Layout.S_PROMO_LIMIT, ConLecheX86.Model.Layout.S_ARENA_END, ConLecheX86.Model.Layout.S_ENV_SCAN]
  rw [x2Top_halves, lenOn_halves, kept_halves]
  ac_rfl

theorem rest5_cap (a : CallArgs) :
    Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size) ⊢
      ((((Wof a + 2184#64) ↦₆₄ ConLecheX86.Compose.OuterCap.smallBit (Lof a)) ∗ FarZ (mapOf a) (Wof a)) ∗ MskZ (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM (mapOf a) a.b.size)) ∗
        ((CapLay (mapOf a) (Wof a) a.b.size (Lof a) ∗ (ConLecheX86.F2.Compose.Again0 (Wof a) ∗ anyHeap)) ∗
          Cells3 (Wof a) (rest6WJ a) rest6ZJ (rest6AJ (mapOf a) a.b.size)) := by
  rw [ConLecheX86.Compose.Bridge.FrPreSplitM.take (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size) capOffs6,
    rest5WJ_cap, rest5ZJ_cap, rest5AJ_cap, ← sepConj_assoc]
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
        zbytes (Wof a + 4096#64) 2093016 ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.HoleR a ∗ R ⊢
      (LimbLay (mapOf a).toLMap (Wof a) ∗
          ConLecheX86.F2.Compose.FrPost.FrameJ5.FrLayoutJ5 (mapOf a) (Wof a) a.b.size (Lof a)) ∗
        ConLecheX86.F2.Compose.FrPost.SideLay (mapOf a) (Wof a) a.b.size ∗
        (ConLecheX86.Prove.F9.FrPreLCellsM.ownCells (mapOf a).toLMap (Wof a) ∗
          ConLecheX86.Compose.Bridge.FrPreSplitM.hPre (mapOf a).toLMap (Wof a) ∗
          (ConLecheX86.Compose.Bridge.FrPreIdsM.idWords (mapOf a).toLMap (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.capM (mapOf a) a.b.size) ∗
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
          (viPre (mapOf a) (Wof a) a.b.size ∗ (((Wof a + 3696#64) ↦₆₄ 0#64) ∗ Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size)))) ∗
        anyHeap ∗ R := by
  have h := ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.fr_pre_split9J a hok R
  have e : Cells3 (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ a) ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4ZJ (rest4AJ (mapOf a) a.b.size) =
      viPre (mapOf a) (Wof a) a.b.size ∗ (((Wof a + 3696#64) ↦₆₄ 0#64) ∗ Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size)) := by
    rw [ConLecheX86.Compose.Bridge.FrPreSplitM.take (Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4WJ a) ConLecheX86.F2.Compose.Bridge.FrPreSplit8J.rest4ZJ
        (rest4AJ (mapOf a) a.b.size) T12G,
      rest4WJ_T12, rest4ZJ_T12, rest4AJ_T12, cells3_zero, ConLecheX86.F2.Compose.Bridge.FrPreSplit4M.taken4_eq, sepConj_assoc]
    · rfl
    all_goals rfl
  rw [e, ConLecheX86.F2.Compose.FrPost.FrameJ5.frLayoutJ_split] at h
  exact h

end ConLecheX86.F2.Compose.Bridge.FrPreSplit12J

/-! ## The axioms of what this file adds -/
