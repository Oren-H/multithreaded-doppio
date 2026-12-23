import ConLecheX86.Compose.FrPost.Frame
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Compose.OuterF11
import ConLecheX86.Compose.OuterPins

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' words64_zero at'_add)
open ConLecheX86.Prove.Env (EnvImg)

namespace ConLecheX86.Compose.FrPost

variable [XHost]

omit [XHost] in
/-- The pin area's zero bytes, cut where the pins' part reads them: PNSET (16 KiB), PNLL (16 KiB), PNTMP (1 MiB),
a gap, the 4 MiB copy, a tail. -/
theorem pn_area_split (W : BitVec 64) :
    zeroAreas W [(W_PN, C_PN)] =
      ((at' W W_PN ↦ₛ List.replicate 16384 0) ∗ (at' W (W_PN + 16384) ↦ₛ List.replicate 16384 0) ∗
        (at' W (W_PN + 32768) ↦ₛ List.replicate 1048576 0) ∗ (at' W (W_PN + 1081344) ↦ₛ List.replicate 1015808 0) ∗
        (at' W (W_PN + 2097152) ↦ₛ List.replicate 4194304 0) ∗ (at' W (W_PN + 6291456) ↦ₛ List.replicate 2097152 0)) := by
  simp only [zeroAreas, sepConj_emp]
  rw [show C_PN = 16384 + (16384 + (1048576 + (1015808 + (4194304 + 2097152)))) from rfl]
  rw [ConLecheX86.Prove.F0.Layout.zbytes_add (at' W W_PN) 16384, at'_add,
    ConLecheX86.Prove.F0.Layout.zbytes_add (at' W (W_PN + 16384)) 16384, at'_add,
    ConLecheX86.Prove.F0.Layout.zbytes_add (at' W (W_PN + 16384 + 16384)) 1048576, at'_add,
    ConLecheX86.Prove.F0.Layout.zbytes_add (at' W (W_PN + 16384 + 16384 + 1048576)) 1015808, at'_add,
    ConLecheX86.Prove.F0.Layout.zbytes_add (at' W (W_PN + 16384 + 16384 + 1048576 + 1015808)) 4194304, at'_add]

end ConLecheX86.Compose.FrPost
