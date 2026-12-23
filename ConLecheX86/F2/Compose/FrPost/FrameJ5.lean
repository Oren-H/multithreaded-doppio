import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.F2.Compose.FrPost.FrameJ
import ConLecheX86.Hand.KeptTblEntry
import ConLecheX86.Hand.Kept.TblHead
import ConLecheX86.Hand.Kept.FrLx
import ConLecheX86.Hand.Kept.FrPwm
import ConLecheX86.Compose.Bridge.FrPreSplit
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.SideShare

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' nb)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap ofL)
open ConLecheX86.Prove.F0.LayoutJoinM (genCell)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.FrPost.FrameJ (frAreasJ FrLayoutJ FrFJ)
open ConLecheX86.F2.Compose.FrPost.FrameJ (frWordsJ frZerosJ)

namespace ConLecheX86.F2.Compose.FrPost.FrameJ5
open_if_ns ConLecheX86.Compose.FrPost.FrameJ5
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

/-! ## The lists -/

/-- The stage-5 frame's written words: `FrameJ`'s less the two limb words. -/
def frWordsJ5 (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  (frWordsJ M W inl L).filter (fun p => !inT ConLecheX86.Compose.FrPost.FrameJ5.limbOffs p.1)

/-- The stage-5 frame's areas: `FrameJ.frAreasJ` less the limb area. -/
def frAreasJ5 (M : LMap) : List (Nat × Nat) :=
  [(2490368, 147456), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (M.lbv, C_LBV_BYTES),
   (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.ib, M.cIb), (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog), (M.env, M.cEnv)]

variable [XHost]

omit [XHost] in
theorem zeroAreas_frAreasJ (M : LMap) (W : BitVec 64) :
    zeroAreas W (ConLecheX86.F2.Compose.FrPost.FrameJ.frAreasJ M) =
      zeroAreas W [(M.limb, M.cLimb)] ∗ zeroAreas W (ConLecheX86.F2.Compose.FrPost.FrameJ5.frAreasJ5 M) := by
  simp only [ConLecheX86.F2.Compose.FrPost.FrameJ.frAreasJ, ConLecheX86.F2.Compose.FrPost.FrameJ5.frAreasJ5,
    zeroAreas, sepConj_emp]
  ac_rfl

/-! ## The frame -/

def FrLayoutJ5 (M : LMap) (W : BitVec 64) (inl L : Nat) : SepProp :=
  cellsAt W (frWordsJ5 M W inl L) ∗ cellsAt W (frZerosJ.map (·, 0#64)) ∗ zeroAreas W (frAreasJ5 M) ∗
    genCell W (BitVec.ofNat 32 1) ∗ ((W + BitVec.ofNat 64 S_OVL_GEN + 4#64) ↦₃₂ (0#32 : BitVec 32))

def FrFJ5o (a : CallArgs) : SepProp :=
  FrLayoutJ5 (F2.Prove.F9.ClCheck.ELM.mapOf a) (Wof a) a.b.size (Lof a) ∗
    ConLecheX86.F2.Compose.FrPost.SideLay (F2.Prove.F9.ClCheck.ELM.mapOf a) (Wof a) a.b.size ∗
    FrPost.FrRO a ∗ anyHeap

/-- T_APP's mark word at the entry: the limit less the mark (`0` when the mark is the limit; the limit's quarter in
the small map, whose mark is `tappMark true lg`), as `LayoutCapM.appWordsR` writes it. -/
def markRQ (q : Bool) (lg : Nat) : BitVec 64 :=
  nb (if q then ConLecheX86.F2.Prove.F0.TappLimit.tappLimit lg - ConLecheX86.F2.Prove.F0.TappLimit.tappMark true lg
    else 0)

/-- T_LAM's and T_PI's mark words at the entry: the limit less the mark (`0` when the mark is the limit; the limit's
quarter in the small map, whose mark is three quarters of the limit), as `LayoutCapM.hotWordsR` writes them. -/
def markRH (q : Bool) (lg : Nat) : BitVec 64 :=
  nb (if q then ConLecheX86.Prove.F0.Layout.hotLimit lg / 4 else 0)

/-- **The cap ghost at the entry** over the map `M`, the state block `W`, input length `inl` and parse length `L`.
(`W` gives `S_ENV_SCAN`'s entry value, `at' W (M.env + EL_ENV_FIRST)`, as `entry_layout` writes it.) -/
def capGJ (M : LMap) (W : BitVec 64) (inl L : Nat) : ConLecheX86.Compose.OuterCap.CapG where
  scrBase := nb C_ARENA_WORDS
  scrMark := nb C_ARENA_WORDS
  tappMark := markRQ M.quarterMark (ConLecheX86.Prove.F0.LayoutM.lgAppM M.toLMap inl)
  tlamMark := markRH M.quarterMark (ConLecheX86.Prove.F0.LayoutM.lgLamM M.toLMap inl)
  tpiMark := markRH M.quarterMark (ConLecheX86.Prove.F0.LayoutM.lgPiM M.toLMap inl)
  tgenMark := ConLecheX86.Compose.FrPost.FrameJ5.markQ M.quarterMark (ConLecheX86.Prove.F0.LayoutM.lgGenM M.toLMap inl)
  flushN := 0#64
  promoTop := nb C_ARENA_WORDS
  promoLimit := nb C_ARENA_WORDS
  small := ConLecheX86.Compose.OuterCap.smallBit L
  arenaEnd := nb M.arenaWords
  envScan := at' W (M.env + EL_ENV_FIRST)
  instMask := nb ((2 ^ ConLecheX86.Prove.F0.LayoutM.lgSideM M.toLMap inl - 1) * 2 ^ EL_LG_SIDE)
  instBase := at' W M.inst
  instN := 2 * 2 ^ ConLecheX86.Prove.F0.LayoutM.lgSideM M.toLMap inl

/-- **The cap words' share of the frame**: the cap part's words `capWords` at the entry's ghost, and the kept memo
field's cells less the free range's tenants, `tblHead`, at the field's entry image `tblEntry` (the INST area's first
`2 * 2 ^ lgInstM M inl` words, its five written words and the zero slot word), and the level memo's base word
`FrLx.entryExtra` (`S_LX_BASE`, which the entry layout writes), and PWM's table zero at `W' + M.pwm` with its base
word and its count word 0, `FrPwm.entryExtra`. The first four tenants' cells come from the free range's zero area,
which the frame's areas `frAreasJ5` carry, and the level memo's word; the fifth's are PWM's part here. -/
def CapLay (M : LMap) (W : BitVec 64) (inl L : Nat) : SepProp :=
  ConLecheX86.F2.Compose.OuterCap.capWords W (capGJ M W inl L) ∗
    ConLecheX86.Hand.Kept.TblHead.tblHead W (ConLecheX86.Hand.KeptTblEntry.tblEntry M W inl) ∗
    ConLecheX86.Hand.Kept.FrLx.entryExtra W ∗
    ((at' W M.pwm ↦₆₄* List.replicate ConLecheX86.Hand.Kept.FrPwm.PWM_WORDS 0#64) ∗
      ConLecheX86.Hand.Kept.FrPwm.entryExtra W (at' W M.pwm))

/-- **The counts' table's share of the frame**: its zero area at `W' + W_LVCNT`, the kept field's sixth tenant's
(`FrXs.cnt_entry`). `fr_main` does not touch it. -/
def CntLay (W : BitVec 64) : SepProp :=
  zeroAreas W [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_LVCNT, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LVCNT_BYTES)]

def FrFJ5 (a : CallArgs) : SepProp :=
  CapLay (F2.Prove.F9.ClCheck.ELM.mapOf a) (Wof a) a.b.size (Lof a) ∗ (CntLay (Wof a) ∗ FrFJ5o a)

omit [XHost] in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem frWordsJ_limb (M : LMap) (W : BitVec 64) (inl L : Nat) :
    (frWordsJ M W inl L).filter (fun p => inT ConLecheX86.Compose.FrPost.FrameJ5.limbOffs p.1) =
      ConLecheX86.Compose.FrPost.FrameJ5.limbWordsM M.toLMap W := by
  rfl

set_option maxRecDepth 100000 in
theorem frLayoutJ_split (M : LMap) (W : BitVec 64) (inl L : Nat) :
    ConLecheX86.F2.Compose.FrPost.FrameJ.FrLayoutJ M W inl L =
      ConLecheX86.Compose.FrPost.FrameJ5.LimbLay M.toLMap W ∗ ConLecheX86.F2.Compose.FrPost.FrameJ5.FrLayoutJ5 M W inl L := by
  unfold ConLecheX86.F2.Compose.FrPost.FrameJ.FrLayoutJ ConLecheX86.F2.Compose.FrPost.FrameJ5.FrLayoutJ5
    ConLecheX86.Compose.FrPost.FrameJ5.LimbLay ConLecheX86.F2.Compose.FrPost.FrameJ5.frWordsJ5
  rw [ConLecheX86.Compose.Bridge.FrPreSplit.cellsAt_take' W (frWordsJ M W inl L)
      (fun p => inT ConLecheX86.Compose.FrPost.FrameJ5.limbOffs p.1),
    ConLecheX86.F2.Compose.FrPost.FrameJ5.frWordsJ_limb, ConLecheX86.F2.Compose.FrPost.FrameJ5.zeroAreas_frAreasJ]
  exact ConLecheX86.Compose.FrPost.FrameJ5.ac_lay5 _ _ _ _ _ _ _

/-! ## The limb share as the limb cells -/

end ConLecheX86.F2.Compose.FrPost.FrameJ5

/-! ## The axioms of what this file adds -/
