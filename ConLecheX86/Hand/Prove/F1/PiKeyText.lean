import ConLecheX86.Hand.Prove.F1.PiKey
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Hand.Prove.F1.PiKey

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.Key
variable [XHost]

omit [XHost] in
/-- The hand-written blocks are the reader's reading of `pi_key.s` in the text set. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.pi_key := by rfl

/-- **`pi_key` meets its contract**: the code the reader reads from the pinned text of `pi_key`, placed anywhere in any
host program. -/
theorem pi_key_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.pi_key k) :
    keyC.Meets 0 (Kraken.Labels.label! "pi_key") :=
  piKey_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Hand.Prove.F1.PiKey
