import ConLecheX86.Prove.F1.PvNamesEq
import ConLecheX86Text.F1Ind

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PvNamesEq

open ConLecheX86.Prove.F1

theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pv_names_eq := by rfl

variable [XHost]

/-- **`pv_names_eq`, the pinned text**, placed anywhere in any host program. -/
theorem pv_names_eq_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_names_eq k) :
    pvNamesEqC.Meets 0 (Kraken.Labels.label! "pv_names_eq") :=
  pvNamesEq_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PvNamesEq
