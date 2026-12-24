import ConLecheX86.Compose.Bridge.FrPreSplit8J
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.FrPreIdsM
import ConLecheX86.Compose.Bridge.FrPreHcellsM
import ConLecheX86.Prove.F10.HoistSpecC16
import ConLecheX86.Prove.F10.FrMainCC16
import ConLecheX86.Prove.F10.HoistSpec
import ConLecheX86.Prove.F10.PartOrder
import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.Prove.F9.ClEnvGeomM

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Check (CallArgs SliceOk bytesOf textImage)
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes zb_region Wof Lof BootOK RO3)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK B mapOf mapOf_is)
open ConLecheX86.Prove.F10.BiInit (BiTabs BiCells RoCells)
open ConLecheX86.Prove.F10.Prep (HoistSpec OrderCells)
open ConLecheX86.Prove.F10.Hoist (depsA depsBytes)
open ConLecheX86.Prove.F10.HoistC16 (hoistV)
open ConLecheX86.Prove.F1.PgView (RestFam lineF lineFc LCellsC)
open ConLecheX86.Prove.F10.FrMainC16 (Args frMainC Fixed preA preLenA)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells wiOf)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 hPre declPre)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (orderPre)
open ConLecheX86.Prove.F10.Prep (OrderImg)
open ConLecheX86.Prove.F10.PartOrder (word64_of_zbytes words32_of_zbytes)

namespace ConLecheX86.Compose.Bridge.FrPreJ

def orderGhostJ (M : LMap) (W : BitVec 64) : OrderImg where
  ob := W + BitVec.ofNat 64 M.order
  m := 0
  cells := List.replicate M.cDecl (0 : BitVec 32)

variable [XHost]

omit [XHost] in
theorem orderCells_of_entryJ (M : LMap) (W : BitVec 64) : orderPre M W ⊢ OrderCells W (orderGhostJ M W) := by
  rw [orderPre, word64_of_zbytes, words32_of_zbytes]
  simp only [OrderCells, orderGhostJ, ConLecheX86.Model.Layout.S_ORDER_BASE, ConLecheX86.Model.Layout.S_ORDER_N,
    BitVec.ofNat_eq_ofNat]
  xent

/-! ## The six groups at the capped contract -/

/-! ## `Fixed` at the capped contract, over the map -/

/-! ## The assembly -/

end ConLecheX86.Compose.Bridge.FrPreJ

/-! ## The axioms of what this file adds -/
