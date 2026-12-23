import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsEL

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F0.Layout (at' nb words32_zero cellsAt zeroAreas zeroOffs otherAreas restWords zeroRest)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof BootOK wr_at wr_from)

namespace ConLecheX86.Compose.Bridge.FrPreIds

/-- The seven state words the row takes (four of `writes`, three of `zeroOffs`). -/
def idWords (W : BitVec 64) : SepProp :=
  ((W + 1024#64) ↦₆₄ at' W W_NMAP) ∗ ((W + 1032#64) ↦₆₄ at' W W_LMAP) ∗ ((W + 1040#64) ↦₆₄ at' W W_EMAP) ∗
    ((W + 1048#64) ↦₆₄ 0#64) ∗ ((W + 1056#64) ↦₆₄ 0#64) ∗ ((W + 1064#64) ↦₆₄ 0#64) ∗
    ((W + 1072#64) ↦₆₄ nb C_IDMAP)

/-- The zero bytes the row takes: the three arrays. -/
def idBytes (W : BitVec 64) : SepProp :=
  zbytes (at' W W_NMAP) (4 * C_IDMAP) ∗ zbytes (at' W W_LMAP) (4 * C_IDMAP) ∗ zbytes (at' W W_EMAP) (4 * C_IDMAP)

/-! ## The same footprint as named sub-lists of `entry_layout`'s lists (for a split by `cellsAt_filter`) -/

/-- The three zero words (the counts). -/
def idZeroOffs : List Nat := [S_NNAMES, S_NLVLS, S_NEXPRS]

theorem pv_mv4 (A B C D E F G R : SepProp) :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ R) = (A ∗ B ∗ C ∗ E ∗ F ∗ G ∗ D ∗ R) := by
  rw [sepConj_left_comm D E, sepConj_left_comm D F, sepConj_left_comm D G]

variable [XHost]

end ConLecheX86.Compose.Bridge.FrPreIds
