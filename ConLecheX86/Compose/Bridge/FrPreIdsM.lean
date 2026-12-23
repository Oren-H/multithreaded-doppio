import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsEL
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Compose.Bridge.FrPreIds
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
open ConLecheX86.Compose.Bridge.FrPreIds (idZeroOffs pv_mv4)

namespace ConLecheX86.Compose.Bridge.FrPreIdsM

/-- **The ghost** over the map: the id maps right after `entry_layout` at `W'`: the three arrays at the map's bases
with `M.cIdmap` zero cells each, the three counts 0, the capacity `M.cIdmap`. -/
def idsImg0 (M : LMap) (W : BitVec 64) : IdImg :=
  ⟨⟨at' W M.nmap, List.replicate M.cIdmap 0⟩, ⟨at' W M.lmap, List.replicate M.cIdmap 0⟩,
    ⟨at' W M.emap, List.replicate M.cIdmap 0⟩, 0, 0, 0, M.cIdmap⟩

/-- The seven state words the row takes (four of `writes`, three of `zeroOffs`), over the map. -/
def idWords (M : LMap) (W : BitVec 64) : SepProp :=
  ((W + 1024#64) ↦₆₄ at' W M.nmap) ∗ ((W + 1032#64) ↦₆₄ at' W M.lmap) ∗ ((W + 1040#64) ↦₆₄ at' W M.emap) ∗
    ((W + 1048#64) ↦₆₄ 0#64) ∗ ((W + 1056#64) ↦₆₄ 0#64) ∗ ((W + 1064#64) ↦₆₄ 0#64) ∗
    ((W + 1072#64) ↦₆₄ nb M.cIdmap)

/-- The zero bytes the row takes: the three arrays, over the map. -/
def idBytes (M : LMap) (W : BitVec 64) : SepProp :=
  zbytes (at' W M.nmap) (4 * M.cIdmap) ∗ zbytes (at' W M.lmap) (4 * M.cIdmap) ∗
    zbytes (at' W M.emap) (4 * M.cIdmap)

/-- **The words and the zero bytes ARE the id maps' cells** at the ghost `idsImg0 M W`. -/
theorem idCells_eq (M : LMap) (W : BitVec 64) : (idWords M W ∗ idBytes M W) = IdCells W (idsImg0 M W) := by
  simp only [idWords, idBytes, zbytes, IdCells, idsImg0, words32_zero, sepConj_assoc] <;> rfl

/-- **Row `top:fr_pre:IdCells`** over the map: the bytes the row takes give
`IdCells (Wof a) (idsImg0 (mapOf a) (Wof a))`. Holds for every call. -/
theorem idCells_of_layout (a : CallArgs) :
    idWords (mapOf a) (Wof a) ∗ idBytes (mapOf a) (Wof a) ⊢ IdCells (Wof a) (idsImg0 (mapOf a) (Wof a)) := by
  rw [idCells_eq]
  exact entails_refl _

/-! ## The same footprint as named sub-lists -/

variable [XHost]

end ConLecheX86.Compose.Bridge.FrPreIdsM

/-! ## The axioms of what this file adds -/


/-! Axiom prints: bare in this commit; guarded from its build. -/
