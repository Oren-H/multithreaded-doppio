import ConLecheX86.Prove.F1.PaRlist
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem Bnd Look below_of word_ne)

namespace ConLecheX86.Prove.F1.PaRlist

open ConLecheX86.Prove.F1.Apply
variable [XHost]

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.pa_rlist := by rfl

/-- **`pa_rlist`, the pinned text**, placed anywhere in any host program, meets `rlC`. -/
theorem pa_rlist_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_rlist k) : rlC.Meets 0 (Kraken.Labels.label! "pa_rlist") :=
  pa_rlist_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PaRlist
