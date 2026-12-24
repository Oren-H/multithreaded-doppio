import ConLecheX86.Prove.F1.PiDesc
import ConLecheX86Text.F1Ind

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.Desc

variable [XHost]

omit [XHost] in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pi_desc := by rfl

/-- **`pi_desc` meets its contract**: the code the reader reads from the pinned text of `pi_desc`, placed anywhere
in any host program. -/
theorem pi_desc_meets {kc : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pi_desc kc) :
    descC.Meets 0 (Kraken.Labels.label! "pi_desc") :=
  piDesc_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.Desc
