import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.Bridge.FrPreSplitM
import ConLecheX86.Compose.FrPost.FrameJ

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas cellsAt_append zeroAreas_append carve Fits any_any)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F0.LayoutJoinM (genCell)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK B mapOf mapOf_is)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT bootA fitB zeroAreas_perm' cellsAt_cons' cellsAt_nil')
open ConLecheX86.Compose.Bridge.FrPreSplitM (loA loAS loAt Cells3 take)
open ConLecheX86.Compose.FrPost.FrameJ (frWordOffsJ)

namespace ConLecheX86.Compose.Bridge.FrPreSplitJ

/-! ## The areas with T15 and LBV -/

/-! ## The second run fits, in both maps -/

variable [XHost]

/-! ## The carve of the whole left side -/

/-- The two u32 halves of the word at `S_OVL_GEN`: the generation cell at 1 and the high half at 0. -/
def GenH (W : BitVec 64) : SepProp :=
  genCell W (BitVec.ofNat 32 1) ∗ ((W + BitVec.ofNat 64 S_OVL_GEN + 4#64) ↦₃₂ (0#32 : BitVec 32))

/-! ## The frame's part of the carve -/

def frOffsJ : List Nat := frWordOffsJ ++ ConLecheX86.Compose.FrPost.frZeroOffs ++
  (ConLecheX86.Compose.FrPost.frAreaBases ++ [W_LOCAL, W_LBV])

omit [XHost] in
theorem swap3 (F Rr G : SepProp) : (F ∗ Rr) ∗ G = (F ∗ G) ∗ Rr := by ac_rfl

end ConLecheX86.Compose.Bridge.FrPreSplitJ

/-! ## The axioms of what this file adds -/
