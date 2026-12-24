import ConLecheX86.F2.Prove.F9.BasisNamesSpec
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreCells2 StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open_if_ns ConLecheX86.F2.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells RecAt)

namespace ConLecheX86.F2.Prove.F9.BasisNames

open_if_ns ConLecheX86.Prove.F9.BasisNames
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

/-- **The hand-written blocks are the first 123 directives of the reader's reading of `basis_names_ok.s`**; `basis_hit_at` and `basis_reserved` follow. -/
theorem code_eq_text : ConLecheX86.Prove.F9.BasisNames.code = ConLecheX86.Text.F2.fn.basis_names_ok.take 123 := by rfl

variable [XHost]

/-- A placement of the file places `basis_names_ok`'s blocks at its start. -/
theorem infix_of_file {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k) : XInfixAt ConLecheX86.Prove.F9.BasisNames.code k := by
  rw [← List.take_append_drop 123 ConLecheX86.Text.F2.fn.basis_names_ok, ← code_eq_text] at hk
  exact hk.append_left

end ConLecheX86.F2.Prove.F9.BasisNames
