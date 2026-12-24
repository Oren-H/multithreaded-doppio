import ConLecheX86.Compose.Bridge.FrPreSplit
import ConLecheX86.Compose.Bridge.FrPreSplit3H
import ConLecheX86.Compose.Bridge.FrPreSplitM
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.M1.Layout
import ConLecheX86.Prove.F10.BiInit.Defs
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.FrPreLCellsM
import ConLecheX86.Compose.Bridge.FrPreIdsM
import ConLecheX86.Prove.F9.FrPreWords

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (at' nb hotLimit)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (mapOf)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplit3H (pw32_eq sw32_zero w64z)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 take hPre declPre)
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas words64_zero hot0)
open ConLecheX86.Prove.F9.ClCheck (zbytes)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK B)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Prove.F10.BiInit (BiTabs BiCells HCells RoCells)

namespace ConLecheX86.Compose.Bridge.FrPreSplit3M

/-! ## The two takers' premises over the map -/

variable [XHost]

def orderPre (M : LMap) (W : BitVec 64) : SepProp :=
  ((W + BitVec.ofNat 64 S_ORDER_BASE) ↦₆₄ (W + BitVec.ofNat 64 M.order)) ∗
    ((W + BitVec.ofNat 64 S_ORDER_N) ↦ₛ List.replicate 8 (0 : BitVec 8)) ∗
    ((W + BitVec.ofNat 64 M.order) ↦ₛ List.replicate (4 * M.cDecl) (0 : BitVec 8))

end ConLecheX86.Compose.Bridge.FrPreSplit3M

/-! ## The axioms of what this file adds -/

/-! Axiom prints: bare in this commit; guarded from its build. -/
