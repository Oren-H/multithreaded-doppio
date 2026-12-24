import ConLecheX86.Compose.Bridge.FrPreSplit3H
import ConLecheX86.Compose.Bridge.FrPreSplit3M
import ConLecheX86.Prove.F10.BiInit.Whole
import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (at' nb hotLimit cellsAt zeroAreas words64_zero bv0 gen0)
open ConLecheX86.Prove.F0.LayoutM (lgGenM)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (mapOf ElOK B)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplit3H (sw32_zero T12 taken4Z)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 take hPre declPre)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (orderPre)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Prove.F10.BiInit (wholeT)

namespace ConLecheX86.Compose.Bridge.FrPreSplit4M

def taken4A (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) :=
  [(W_BVAR, W_BVAR, 4 * 65536), (W_TGEN, M.tgen, 8 * 2 ^ lgGenM M inl)]

/-! ## The table view's premise over the map -/

variable [XHost]

end ConLecheX86.Compose.Bridge.FrPreSplit4M

/-! ## The axioms of what this file adds -/
