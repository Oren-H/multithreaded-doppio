import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.FrameJ
import ConLecheX86.Compose.Bridge.FrPreSplit
import ConLecheX86.Compose.Bridge.FrontT
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.View.EntryCells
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

namespace ConLecheX86.Compose.FrPost.FrameJ5

/-! ## The lists -/

/-- The offsets of the limb space's two words. -/
def limbOffs : List Nat := [S_LIMB_BASE, S_LIMB_CAP]

/-- The limb space's two words over the map: the base `S + M.limb`, the size in words. -/
def limbWordsM (M : LMap) (W : BitVec 64) : List (Nat × BitVec 64) :=
  [(S_LIMB_BASE, at' W M.limb), (S_LIMB_CAP, nb (M.cLimb / 2 ^ EL_WORD_SHIFT))]

variable [XHost]

/-! ## The frame -/

/-- The fifth word of `LayoutCapM.hotWordsQ`: a hot table's mark. -/
def markQ (q : Bool) (lg : Nat) : BitVec 64 :=
  nb (if q then ConLecheX86.Prove.F0.Layout.hotLimit lg - ConLecheX86.Prove.F0.Layout.hotLimit lg / 4
    else ConLecheX86.Prove.F0.Layout.hotLimit lg)

/-- The limb space's share of the layout: its two words and its zero area. -/
def LimbLay (M : LMap) (W : BitVec 64) : SepProp :=
  cellsAt W (limbWordsM M W) ∗ zeroAreas W [(M.limb, M.cLimb)]

omit [XHost] in
/-- The frame's factors, reassociated (variables only). -/
theorem ac_lay5 (lw rw z la ra g h : SepProp) :
    (lw ∗ rw) ∗ z ∗ (la ∗ ra) ∗ g ∗ h = (lw ∗ la) ∗ rw ∗ z ∗ ra ∗ g ∗ h := by
  ac_rfl

/-! ## The limb share as the limb cells -/

/-- **The front's limb cells at the entry over the map**: the base word `S + M.limb`, the size word, and
`M.cLimb / 8` zero words. -/
def limbPreM (M : LMap) (W : BitVec 64) : SepProp :=
  ConLecheX86.Prove.Nat.Node.LimbCells W (ConLecheX86.Prove.View.WholeM.limbW M W)
    (List.replicate (M.cLimb / 8) 0)

omit [XHost] in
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
