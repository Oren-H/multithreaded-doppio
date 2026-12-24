import ConLecheX86.Prove.F1.PiBool
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1

variable [XHost]

omit [XHost] in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.pi_bool := by rfl

/-- **`pi_bool` meets its contract**: the code the reader reads from the pinned text of `pi_bool`, placed anywhere in any
host program. -/
theorem pi_bool_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.pi_bool k) :
    piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool") :=
  piBool_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1
