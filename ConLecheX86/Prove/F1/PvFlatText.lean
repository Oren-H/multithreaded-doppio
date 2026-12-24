import ConLecheX86.Prove.F1.PvFlat
import ConLecheX86Text.F1Ind

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PvFlat

open ConLecheX86.Prove.F1

theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pv_flat := by rfl

variable [XHost]

/-- **`pv_flat`, the pinned text**, placed anywhere in any host program. -/
theorem pv_flat_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_flat k) :
    pvFlatC.Meets 0 (Kraken.Labels.label! "pv_flat") :=
  pvFlat_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PvFlat
