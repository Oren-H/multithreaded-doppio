import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.FrameJ
import ConLecheX86.Compose.Bridge.FrPreSplit
import ConLecheX86.Compose.Bridge.FrontTM
import ConLecheX86.Prove.View.EntryCells
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Compose.OuterCap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' nb)
open ConLecheX86.Prove.F0.LayoutMap (LMap ofL)
open ConLecheX86.Prove.F0.LayoutJoinM (genCell)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.FrPost.FrameJ (frWordsJ frZerosJ frAreasJ FrLayoutJ FrFJ)

namespace ConLecheX86.Compose.FrPost.FrameJ5

/-! ## The lists -/

/-- The offsets of the limb space's two words. -/
def limbOffs : List Nat := [S_LIMB_BASE, S_LIMB_CAP]

/-- The limb space's two words over the map: the base `S + M.limb`, the size in words. -/
def limbWordsM (M : LMap) (W : BitVec 64) : List (Nat × BitVec 64) :=
  [(S_LIMB_BASE, at' W M.limb), (S_LIMB_CAP, nb (M.cLimb / 2 ^ EL_WORD_SHIFT))]

/-- The stage-5 frame's written words: `FrameJ`'s less the two limb words. -/
def frWordsJ5 (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  (frWordsJ M W inl L).filter (fun p => !inT limbOffs p.1)

set_option maxRecDepth 100000 in
/-- The limb words out of the frame's words are the two over the map (by `rfl`: the filters compute). -/
theorem frWordsJ_limb (M : LMap) (W : BitVec 64) (inl L : Nat) :
    (frWordsJ M W inl L).filter (fun p => inT limbOffs p.1) = limbWordsM M W := by
  rfl

/-- The stage-5 frame's areas: `FrameJ.frAreasJ` less the limb area. -/
def frAreasJ5 (M : LMap) : List (Nat × Nat) :=
  [(2490368, 147456), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (M.lbv, C_LBV_BYTES),
   (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.ib, M.cIb), (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog), (M.env, M.cEnv)]

variable [XHost]

omit [XHost] in
/-- The frame's areas are the limb area and the stage-5 frame's. -/
theorem zeroAreas_frAreasJ (M : LMap) (W : BitVec 64) :
    zeroAreas W (frAreasJ M) = zeroAreas W [(M.limb, M.cLimb)] ∗ zeroAreas W (frAreasJ5 M) := by
  simp only [frAreasJ, frAreasJ5, zeroAreas, sepConj_emp]
  ac_rfl

/-! ## The frame -/

def FrLayoutJ5 (M : LMap) (W : BitVec 64) (inl L : Nat) : SepProp :=
  cellsAt W (frWordsJ5 M W inl L) ∗ cellsAt W (frZerosJ.map (·, 0#64)) ∗ zeroAreas W (frAreasJ5 M) ∗
    genCell W (BitVec.ofNat 32 1) ∗ ((W + BitVec.ofNat 64 S_OVL_GEN + 4#64) ↦₃₂ (0#32 : BitVec 32))

/-- **The stage-5 frame without the cap words**: `FrameJ.FrFJ` with `FrLayoutJ5` for `FrLayoutJ`; `FrFJ5` below is it
with the cap words' share `CapLay`. -/
def FrFJ5o (a : CallArgs) : SepProp :=
  FrLayoutJ5 (ConLecheX86.Prove.F9.ClCheck.ELM.mapOf a) (Wof a) a.b.size (Lof a) ∗ FrPost.FrRO a ∗ anyHeap

/-- The fifth word of `LayoutCapM.hotWordsQ`: a hot table's mark. -/
def markQ (q : Bool) (lg : Nat) : BitVec 64 :=
  nb (if q then ConLecheX86.Prove.F0.Layout.hotLimit lg - ConLecheX86.Prove.F0.Layout.hotLimit lg / 4
    else ConLecheX86.Prove.F0.Layout.hotLimit lg)

/-- **The cap ghost at the entry** over the map `M`, the state block `W`, input length `inl` and parse length `L`.
(`W` gives `S_ENV_SCAN`'s entry value, `at' W (M.env + EL_ENV_FIRST)`, as `entry_layout` writes it.) -/
def capGJ (M : LMap) (W : BitVec 64) (inl L : Nat) : ConLecheX86.Compose.OuterCap.CapG where
  scrBase := nb C_ARENA_WORDS
  scrMark := nb C_ARENA_WORDS
  tappMark := markQ M.quarterMark (ConLecheX86.Prove.F0.LayoutM.lgAppM M inl)
  tlamMark := markQ M.quarterMark (ConLecheX86.Prove.F0.LayoutM.lgLamM M inl)
  tpiMark := markQ M.quarterMark (ConLecheX86.Prove.F0.LayoutM.lgPiM M inl)
  tgenMark := markQ M.quarterMark (ConLecheX86.Prove.F0.LayoutM.lgGenM M inl)
  flushN := 0#64
  promoTop := nb C_ARENA_WORDS
  promoLimit := nb C_ARENA_WORDS
  small := ConLecheX86.Compose.OuterCap.smallBit L
  arenaEnd := nb M.arenaWords
  envScan := at' W (M.env + EL_ENV_FIRST)
  instMask := nb ((2 ^ ConLecheX86.Prove.F0.LayoutM.lgSideM M inl - 1) * 2 ^ EL_LG_SIDE)
  instBase := at' W M.inst
  instN := 2 * 2 ^ ConLecheX86.Prove.F0.LayoutM.lgSideM M inl

/-- **The cap words' share of the frame**: `OuterCap.capCells` at the entry's ghost. -/
def CapLay (M : LMap) (W : BitVec 64) (inl L : Nat) : SepProp :=
  ConLecheX86.Compose.OuterCap.capCells W (capGJ M W inl L)

def FrFJ5 (a : CallArgs) : SepProp :=
  CapLay (ConLecheX86.Prove.F9.ClCheck.ELM.mapOf a) (Wof a) a.b.size (Lof a) ∗ FrFJ5o a

/-- The limb space's share of the layout: its two words and its zero area. -/
def LimbLay (M : LMap) (W : BitVec 64) : SepProp :=
  cellsAt W (limbWordsM M W) ∗ zeroAreas W [(M.limb, M.cLimb)]

omit [XHost] in
/-- The frame's factors, reassociated (variables only). -/
theorem ac_lay5 (lw rw z la ra g h : SepProp) :
    (lw ∗ rw) ∗ z ∗ (la ∗ ra) ∗ g ∗ h = (lw ∗ la) ∗ rw ∗ z ∗ ra ∗ g ∗ h := by
  ac_rfl

omit [XHost] in
set_option maxRecDepth 100000 in
/-- **`FrameJ`'s frame IS the limb share and the stage-5 frame.** -/
theorem frLayoutJ_split (M : LMap) (W : BitVec 64) (inl L : Nat) :
    FrLayoutJ M W inl L = LimbLay M W ∗ FrLayoutJ5 M W inl L := by
  unfold FrLayoutJ FrLayoutJ5 LimbLay frWordsJ5
  rw [ConLecheX86.Compose.Bridge.FrPreSplit.cellsAt_take' W (frWordsJ M W inl L) (fun p => inT limbOffs p.1),
    frWordsJ_limb, zeroAreas_frAreasJ]
  exact ac_lay5 _ _ _ _ _ _ _

/-! ## The limb share as the limb cells -/

/-- **The front's limb cells at the entry over the map**: the base word `S + M.limb`, the size word, and
`M.cLimb / 8` zero words. -/
def limbPreM (M : LMap) (W : BitVec 64) : SepProp :=
  ConLecheX86.Prove.Nat.Node.LimbCells W (ConLecheX86.Prove.View.WholeM.limbW M W)
    (List.replicate (M.cLimb / 8) 0)

omit [XHost] in
/-- The limb area is a whole number of words in the map `ofL L` chooses, for every `L`. -/
theorem cLimb_ofL (L : Nat) : (ofL L).cLimb % 8 = 0 := by
  unfold ofL
  split
  · show C_LIMB % 8 = 0
    decide
  · show C_LIMB_SM % 8 = 0
    decide

omit [XHost] in
/-- **The limb share IS the limb cells** over a map whose limb area is a whole number of words
(`EntryCells.limbCells_of_layout`'s proof at `M.limb`, `M.cLimb`). -/
theorem limbLay_eq (M : LMap) (W : BitVec 64) (h8 : M.cLimb % 8 = 0) : LimbLay M W = limbPreM M W := by
  have h23 : (2 : Nat) ^ EL_WORD_SHIFT = 8 := by decide
  have h0 : M.cLimb - 8 * (M.cLimb / 8) = 0 := by omega
  have htail : ConLecheX86.Prove.View.areaTail W M.limb M.cLimb (M.cLimb / 8) = emp := by
    unfold ConLecheX86.Prove.View.areaTail
    rw [h0]
    rfl
  unfold LimbLay limbWordsM limbPreM
  simp only [cellsAt, zeroAreas, sepConj_emp, ConLecheX86.Prove.Nat.Node.LimbCells, List.length_replicate, h23]
  rw [ConLecheX86.Prove.View.area_split W M.limb M.cLimb (M.cLimb / 8) (by omega), htail, sepConj_emp]
  simp only [at', nb, ConLecheX86.Prove.View.WholeM.limbW, S_LIMB_BASE, S_LIMB_CAP]
  ac_rfl

end ConLecheX86.Compose.FrPost.FrameJ5

/-! ## The axioms of what this file adds -/
