import ConLecheX86.Compose.FrPost.Frame
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.View.EntryCells

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F0.Layout (cellsAt)
open ConLecheX86.F2.Model.Layout (S_T2M_COUNT S_T1M_COUNT S_IR_K48)

namespace ConLecheX86.F2.Compose.FrPost

theorem kept_zero_split (S : BitVec 64) :
    cellsAt S (ConLecheX86.F2.Prove.View.keptZeroOffs.map (·, 0#64)) =
      (cellsAt S (ConLecheX86.Compose.FrPost.keptZeroOffs'.map (·, 0#64)) ∗
        ConLecheX86.Prove.Store.LitCell S 0#64 ∗
        cellsAt S [(S_T2M_COUNT, 0#64), (S_T1M_COUNT, 0#64), (S_IR_K48, 0#64)]) := by
  simp only [cellsAt, ConLecheX86.F2.Prove.View.keptZeroOffs, ConLecheX86.Compose.FrPost.keptZeroOffs',
    List.map_cons, List.map_nil, sepConj_emp, ConLecheX86.Prove.Store.LitCell,
    ConLecheX86.F2.Model.Layout.S_IR_TOP, ConLecheX86.F2.Model.Layout.S_IR_K,
    ConLecheX86.F2.Model.Layout.S_IR_ONE, ConLecheX86.F2.Model.Layout.S_ILIFT_TOP,
    ConLecheX86.F2.Model.Layout.S_ILIFT_K, ConLecheX86.F2.Model.Layout.S_XMAP_COUNT,
    ConLecheX86.F2.Model.Layout.S_LIT_RES,
    ConLecheX86.Model.Layout.S_IR_TOP, ConLecheX86.Model.Layout.S_IR_K, ConLecheX86.Model.Layout.S_IR_ONE,
    ConLecheX86.Model.Layout.S_ILIFT_TOP, ConLecheX86.Model.Layout.S_ILIFT_K,
    ConLecheX86.Model.Layout.S_XMAP_COUNT]
  ac_rfl

end ConLecheX86.F2.Compose.FrPost
