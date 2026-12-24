import ConLecheX86.Prove.F10.HoistSpec
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Compose.Bridge.FrPreHcells
import ConLecheX86.M1.Layout

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Prep ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F10.Hoist (HImg HCells HAcc hoistV depsA depsBytes)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc zbytes padOf padOf_lt wr_from wr_at)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.Model.Layout (W_S S_HOISTIX_BASE W_END W_SMALL_MIN)
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')
open ConLecheX86.Prove.F0.LayoutMap

namespace ConLecheX86.Compose.Bridge.FrPreHcellsM

/-! ## The ghost and the facts over the map -/

/-- **The ghost of the hoist area at the state block `W`**, over the map: its base `W + M.hoistix` and its
`M.cHoistix` bytes, all zero. -/
def hiW (M : LMap) (W : BitVec 64) : HImg := ⟨at' W M.hoistix, List.replicate M.cHoistix 0#8⟩

variable [XHost]

end ConLecheX86.Compose.Bridge.FrPreHcellsM

/-! ## The axioms of what this file adds -/

/-! Axiom prints: bare in this commit; guarded from its build. -/
