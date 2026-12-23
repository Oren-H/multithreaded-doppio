import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsEL
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Compose.Values.FrPreDecl
import ConLecheX86.M1.Layout

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Layout (W_SMALL_MIN)
open ConLecheX86.Prove.F0.Layout (at' nb words64_zero)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclsOK DeclAcc)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof padOf)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)

namespace ConLecheX86.Compose.Values.FrPreDeclM

/-- **The ghost** over the map: the declaration area as `entry_layout` leaves it, at `W = Wof a`. -/
def declImg0 (M : LMap) (W : BitVec 64) : DeclImg where
  db := at' W M.decl
  dw := List.replicate (4 * M.cDecl) 0
  n := 0
  cap := M.cDecl
  bb := at' W M.block
  bw := List.replicate M.cBlock 0
  top := 0
  bcap := M.cBlock

/-- **`fr_main`'s DECL cells at entry**, over the map. -/
theorem declCells_init (M : LMap) (W : BitVec 64) :
    ((W + 1080#64) ↦₆₄ at' W M.decl) ∗ ((W + 1088#64) ↦₆₄ 0#64) ∗ ((W + 1096#64) ↦₆₄ nb M.cDecl) ∗
      ((W + 1112#64) ↦₆₄ at' W M.block) ∗ ((W + 1120#64) ↦₆₄ 0#64) ∗ ((W + 1128#64) ↦₆₄ nb M.cBlock) ∗
      zbytes (at' W M.decl) (32 * M.cDecl) ∗ zbytes (at' W M.block) (8 * M.cBlock) ⊢
    DeclCells W (declImg0 M W) := by
  have e1 : 8 * (4 * M.cDecl) = 32 * M.cDecl := by omega
  simp only [DeclCells, declImg0, zbytes, nb]
  rw [words64_zero, words64_zero, e1]
  exact Entails.of_eq rfl

end ConLecheX86.Compose.Values.FrPreDeclM

/-! ## The axioms of what this file adds -/


/-! Axiom prints: bare in this commit; guarded from its build. -/
