import ConLecheX86.Prove.F1.PaLps
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem Bnd below_of word_ne)

namespace ConLecheX86.Prove.F1.PaLps

open ConLecheX86.Prove.F1.Apply
variable [XHost]

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.pa_lps := by rfl

/-- **`pa_lps`, the pinned text**, placed anywhere in any host program, meets `lpsC`. -/
theorem pa_lps_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.pa_lps k) : lpsC.Meets 0 (Kraken.Labels.label! "pa_lps") :=
  pa_lps_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PaLps
