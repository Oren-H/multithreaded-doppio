import ConLecheX86.Prove.F1.PvNParams
import ConLecheX86Text.F1Ind

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PvNParams

open ConLecheX86.Prove.F1

theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pv_nparams := by rfl

variable [XHost]

/-- **`pv_nparams`, the pinned text**, placed anywhere in any host program, meets `pvNParamsC`. -/
theorem pv_nparams_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_nparams k) :
    pvNParamsC.Meets 0 (Kraken.Labels.label! "pv_nparams") :=
  pvNParams_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PvNParams
