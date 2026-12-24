import ConLecheX86.Prove.F9.BasisReserved
import ConLecheX86Text.F9A2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.BasisReserved

/-- The directives of `basis_names_ok.s` before `basis_reserved` (the functions `basis_names_ok`, `basis_hit_at`). -/
def pre : Program := ConLecheX86.Text.F9A2.fn.basis_names_ok.take 160

/-- `basis_reserved` is the last function of the file: its blocks are the file's reading from directive 160 on. -/
theorem code_eq_drop : code = ConLecheX86.Text.F9A2.fn.basis_names_ok.drop 160 := by rfl

theorem file_eq : ConLecheX86.Text.F9A2.fn.basis_names_ok = pre ++ code := by
  rw [code_eq_drop, pre, List.take_append_drop]

theorem pre_length : pre.length = 160 := by rfl

variable [XHost]

/-- `basis_reserved`'s blocks sit in the reader's reading of the pinned file `basis_names_ok.s` at directive 160: a placement of the file places them. -/
theorem infix_of_file {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.basis_names_ok k) :
    XInfixAt code (k + 160) := by
  rw [file_eq] at hk
  have := hk.append_right
  rwa [pre_length] at this

/-- **`basis_reserved` meets `basisReservedC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's frame
and return address. -/
theorem basis_reserved_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.basis_names_ok k) :
    basisReservedC.Meets 0 (Kraken.Labels.label! "basis_reserved") :=
  basisReserved_meets_code (infix_of_file hk)

end ConLecheX86.Prove.F9.BasisReserved
