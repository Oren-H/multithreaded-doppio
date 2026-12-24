import ConLecheX86.Compose.Bridge.FrPreSplit8J
import ConLecheX86.Compose.Bridge.FrPreSplit4M
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Compose.Bridge.FrontT
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.Layout (bv0 cellsAt zeroAreas)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK B mapOf)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplit3H (T12 taken4Z)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 take hPre declPre)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (orderPre)
open ConLecheX86.Compose.Bridge.FrPreSplit4M (taken4A)
open ConLecheX86.Compose.FrPost.FrameJ5 (LimbLay limbLay_eq)
open ConLecheX86.Prove.F10.BiInit (wholeT)

namespace ConLecheX86.Compose.Bridge.FrPreSplit12J

/-! ## Stage 4: the store tables' part -/

variable [XHost]

omit [XHost] in
/-- `LayoutCells.words64_zero` with the zero word written `0#64`, as `OuterCap.instCells` writes it. -/
theorem words64_zero' (p : BitVec 64) (n : Nat) :
    (p ↦₆₄* List.replicate n 0#64) = (p ↦ₛ List.replicate (8 * n) 0) :=
  ConLecheX86.Prove.F0.Layout.words64_zero p n

omit [XHost] in
/-- The side tables' log is at most the map's largest (`logOf` takes the minimum with it). -/
theorem lgSideM_le (M : LMap) (inl : Nat) : ConLecheX86.Prove.F0.LayoutM.lgSideM M inl ≤ M.sideMaxLog := by
  unfold ConLecheX86.Prove.F0.LayoutM.lgSideM ConLecheX86.Prove.F0.Layout.logOf
  exact Nat.min_le_right _ _

/-! ## The front's view at the entry, over the map -/

/-! ## The split -/

end ConLecheX86.Compose.Bridge.FrPreSplit12J

/-! ## The axioms of what this file adds -/
