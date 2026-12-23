import ConLecheX86.Prove.F10.HoistSpec
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsEL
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
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is mapOf_full)
open ConLecheX86.Model.Layout (W_S S_HOISTIX_BASE W_END W_SMALL_MIN)
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas zeroAreas_single at')
open ConLecheX86.Prove.F0.LayoutMap

namespace ConLecheX86.Compose.Bridge.FrPreHcellsM

/-! ## The ghost and the facts over the map -/

/-- **The ghost of the hoist area at the state block `W`**, over the map: its base `W + M.hoistix` and its
`M.cHoistix` bytes, all zero. -/
def hiW (M : LMap) (W : BitVec 64) : HImg := ⟨at' W M.hoistix, List.replicate M.cHoistix 0#8⟩

/-- **The ghost of the hoist area of a call**, over the map the layout chose: `hiW (mapOf a) (Wof a)`. -/
def hiOf (a : CallArgs) : HImg := hiW (mapOf a) (Wof a)

variable [XHost]

/-- **The cells of the hoist view from the layout**, over the map: the S_HOISTIX_BASE word, the zero area, the
deps table. -/
theorem hcells_of_layout (a : CallArgs) :
    ((Wof a + 1608#64) ↦₆₄ (Wof a + BitVec.ofNat 64 (mapOf a).hoistix)) ∗
      (zbytes (Wof a + BitVec.ofNat 64 (mapOf a).hoistix) (mapOf a).cHoistix ∗ (depsA ↦ᵣ depsBytes)) ⊢
    hoistV.cells (Wof a) (hiOf a) := by
  dsimp only [hoistV, HCells, hiOf, hiW, zbytes, at']
  exact entails_refl _

end ConLecheX86.Compose.Bridge.FrPreHcellsM

/-! ## The axioms of what this file adds -/


/-! Axiom prints: bare in this commit; guarded from its build. -/
