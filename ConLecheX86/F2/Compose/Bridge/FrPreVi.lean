import ConLecheX86.Compose.Bridge.FrPreVi
import ConLecheX86.Prove.F10.BiInit.Whole
import ConLecheX86.F2.Prove.F10.BiInit.Whole
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Model.Layout (W_S W_END W_BVAR W_TGEN C_TINT_MAXLOG C_ARENA_WORDS)
open ConLecheX86.Prove.F0.Layout (at' bv0 lgGen lgGen_range)
open ConLecheX86.F2.Prove.F0.Layout (img0 gen0)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.Prove.F9.ClCheck.EL (ElOK)
open ConLecheX86.Compose.Values.PartFrAcc (work_wr)
open ConLecheX86.F2.Prove.F10.BiInit (wholeT)

namespace ConLecheX86.F2.Compose.Bridge.FrPreVi
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-- The view's cells at any image, as `storeT` writes them (generic, so no table is unfolded). -/
theorem wholeT_cells (S : BitVec 64) (i : wholeT.V.Img) :
    wholeT.V.cells S i = (BvarCells S (StoreTImg.bv i) ∗ GenCells S (StoreTImg.gen i)) := rfl

/-- The view's access facts at any image. -/
theorem wholeT_acc (S : BitVec 64) (i : wholeT.V.Img) :
    wholeT.V.acc S i = (BvarAcc (StoreTImg.bv i) ∧ GenAcc (StoreTImg.gen i)) := rfl

end ConLecheX86.F2.Compose.Bridge.FrPreVi
