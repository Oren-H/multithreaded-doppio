import ConLecheX86.Prove.F10.BiInit.Whole
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutFacts
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Compose.Values.PartFrAcc

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout (W_S W_END W_BVAR W_TGEN C_TINT_MAXLOG C_ARENA_WORDS)
open ConLecheX86.Prove.F0.Layout (at' img0 gen0 bv0 lgGen lgGen_range)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.Prove.F9.ClCheck.EL (ElOK)
open ConLecheX86.Compose.Values.PartFrAcc (work_wr)
open ConLecheX86.Prove.F10.BiInit (wholeT)

namespace ConLecheX86.Compose.Bridge.FrPreVi

variable [XHost]

/-- The view's cells at any image, as `storeT` writes them (generic, so no table is unfolded). -/
theorem wholeT_cells (S : BitVec 64) (i : wholeT.V.Img) :
    wholeT.V.cells S i = (BvarCells S (StoreTImg.bv i) ∗ GenCells S (StoreTImg.gen i)) := rfl

end ConLecheX86.Compose.Bridge.FrPreVi

/-! ## The axioms of what this file adds -/
