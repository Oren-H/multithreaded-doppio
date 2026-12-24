import ConLecheX86.Prove.F9.BasisHitAt
import ConLecheX86Text.F9A2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.BasisHitAt

open ConLecheX86.Prove.F9.BlkMember

/-- The function of `basis_names_ok.s` before `basis_hit_at` (`basis_names_ok`): 123 directives. -/
def front : Program := ConLecheX86.Text.F9A2.fn.basis_names_ok.take 123

/-- The function after it (`basis_reserved`). -/
def back : Program := ConLecheX86.Text.F9A2.fn.basis_names_ok.drop 160

/-- **The hand-written blocks are inside the reader's reading of `basis_names_ok.s`**, between `basis_names_ok` and `basis_reserved`. -/
theorem code_in_text : ConLecheX86.Text.F9A2.fn.basis_names_ok = front ++ (code ++ back) := by
  have h : (ConLecheX86.Text.F9A2.fn.basis_names_ok.drop 123).take 37 = code := by rfl
  rw [front, back, ← h, show 160 = 123 + 37 from rfl, ← List.drop_drop, List.take_append_drop,
    List.take_append_drop]

end ConLecheX86.Prove.F9.BasisHitAt
