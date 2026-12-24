import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.M1.Layout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F0.Layout (at' nb words32_zero cellsAt zeroAreas)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof BootOK wr_at wr_from)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)

namespace ConLecheX86.Compose.Bridge.FrPreIdsM

def idWords (M : LMap) (W : BitVec 64) (cap : Nat) : SepProp :=
  ((W + 1024#64) ↦₆₄ at' W M.nmap) ∗ ((W + 1032#64) ↦₆₄ at' W M.lmap) ∗ ((W + 1040#64) ↦₆₄ at' W M.emap) ∗
    ((W + 1048#64) ↦₆₄ 0#64) ∗ ((W + 1056#64) ↦₆₄ 0#64) ∗ ((W + 1064#64) ↦₆₄ 0#64) ∗
    ((W + 1072#64) ↦₆₄ nb cap)

/-- The zero bytes the row takes: the three arrays, over the map. -/
def idBytes (M : LMap) (W : BitVec 64) : SepProp :=
  zbytes (at' W M.nmap) (4 * M.cIdmap) ∗ zbytes (at' W M.lmap) (4 * M.cIdmap) ∗
    zbytes (at' W M.emap) (4 * M.cIdmap)

/-! ## The same footprint as named sub-lists -/

variable [XHost]

end ConLecheX86.Compose.Bridge.FrPreIdsM
