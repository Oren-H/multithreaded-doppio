import ConLecheX86.Prove.F1.PvUnsafe
import ConLecheX86Text.F1Ind

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PvUnsafe

open ConLecheX86.Prove.F1

theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pv_unsafe := by rfl

variable [XHost]

/-- **`pv_unsafe`, the pinned text**, placed anywhere in any host program, meets `pvUnsafeC`. -/
theorem pv_unsafe_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_unsafe k) :
    pvUnsafeC.Meets 0 (Kraken.Labels.label! "pv_unsafe") :=
  pvUnsafe_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PvUnsafe
