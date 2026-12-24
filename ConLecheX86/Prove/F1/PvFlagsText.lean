import ConLecheX86.Prove.F1.PvFlags
import ConLecheX86Text.F1Ind

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend ConLecheX86.Model.Parse

namespace ConLecheX86.Prove.F1.PvFlags

open ConLecheX86.Prove.F1

theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pv_flags := by rfl

variable [XHost]

/-- **`pv_flags`, the pinned text**, placed anywhere in any host program, meets `pvFlagsC`. -/
theorem pv_flags_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_flags k) :
    pvFlagsC.Meets 0 (Kraken.Labels.label! "pv_flags") :=
  pvFlags_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PvFlags
