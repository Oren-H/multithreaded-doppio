import ConLecheX86.Prove.F10.HoistSpec
import ConLecheX86.Prove.F10.HoistSpecC16
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Compose.Bridge.FrPreHcells
import ConLecheX86.Compose.Bridge.FrPreHcellsM
import ConLecheX86.Compose.Values.FrPreDeclM
import ConLecheX86.M1.Layout

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Prep ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F10.HoistC16 (HImg HCells HNeeds HAcc OpFlag hoistV depsA depsBytes)
open ConLecheX86.Prove.F10.FrMain (NeedsFrom FlagsOK fm_names_dec)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc zbytes padOf padOf_lt wr_from wr_at)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is writesNoTopB)
open ConLecheX86.Prove.F0.LayoutCapM (writesCapM writesM newWordsM)
open ConLecheX86.Compose.Values.FrPreDeclM (declImg0)
open ConLecheX86.Model.Layout (W_S S_HOISTIX_BASE S_HOISTIX_BYTES S_STACK_TOP S_ARENA_B C_HOISTIX C_HOISTIX_SM
  W_END W_SMALL_MIN)
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas zeroAreas_single at' nb)
open ConLecheX86.Prove.F0.LayoutMap

namespace ConLecheX86.Compose.Bridge.FrPreHcellsC16

/-! ## The two bounds of the capped view, in both maps -/

/-- The hoist area's size is at most `2 ^ 34` in the map `ofL L` chooses, for every `L`. -/
theorem cHoistix_ofL (L : Nat) : (ofL L).cHoistix ≤ 2 ^ 34 := by
  unfold ofL
  split
  · show C_HOISTIX ≤ 2 ^ 34
    decide
  · show C_HOISTIX_SM ≤ 2 ^ 34
    decide

/-! ## The ghost -/

/-- **The ghost of the hoist area at the state block `W`**, over the map, in the capped view: its base
`W + M.hoistix`, its size `M.cHoistix` (at most `2 ^ 34` by `h`), and its `M.cHoistix` bytes, all zero. -/
def hiW (M : LMap) (W : BitVec 64) (h : M.cHoistix ≤ 2 ^ 34) : HImg :=
  ⟨at' W M.hoistix, M.cHoistix, h, List.replicate M.cHoistix 0#8⟩

/-- **The ghost of the hoist area of a call**: `hiW (mapOf a) (Wof a)`. -/
def hiOf (a : CallArgs) : HImg := hiW (mapOf a) (Wof a) (cHoistix_ofL (Lof a))

variable [XHost]

/-! ## The relation to the old view -/

/-! ## The cells -/

/-- **The cells of the capped hoist view from the layout**, over the map: the S_HOISTIX_BASE word, the
S_HOISTIX_BYTES word, the zero area, the deps table. -/
theorem hcells_of_layout (a : CallArgs) :
    ((Wof a + 1608#64) ↦₆₄ (Wof a + BitVec.ofNat 64 (mapOf a).hoistix)) ∗
      (((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cHoistix) ∗
        (zbytes (Wof a + BitVec.ofNat 64 (mapOf a).hoistix) (mapOf a).cHoistix ∗ (depsA ↦ᵣ depsBytes))) ⊢
    hoistV.cells (Wof a) (hiOf a) := by
  dsimp only [hoistV, HCells, hiOf, hiW, zbytes, at']
  exact entails_refl _

/-! ## What `pr_hoist` asks -/

/-! ## The access facts -/

end ConLecheX86.Compose.Bridge.FrPreHcellsC16

/-! ## The axioms of what this file adds -/


/-! Axiom prints: bare in this commit; guarded from its build. -/
