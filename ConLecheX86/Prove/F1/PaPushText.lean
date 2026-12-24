import ConLecheX86.Prove.F1.PaPush
import ConLecheX86Text.Pa1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.PaPush

variable [XHost]

omit [XHost] in
/-- The block above is the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Pa1.fn.pa_push := by rfl

/-- **`pa_push`, the pinned text.** The code the reader reads from the pinned text of `pa_push`,
placed anywhere in any host program, meets `pushC`. -/
theorem pa_push_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Pa1.fn.pa_push k) :
    pushC.Meets 0 (Kraken.Labels.label! "pa_push") :=
  pa_push_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PaPush
