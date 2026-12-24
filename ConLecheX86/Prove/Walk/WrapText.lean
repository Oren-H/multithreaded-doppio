import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86Text.InstRev3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Walk.Wrap

open ConLecheX86.Prove.Walk

theorem code_eq_text3 : code = ConLecheX86.Text.InstRev3.fn.walk_wrap := by rfl

variable [XHost]

/-- **`walk_wrap` meets `wrapC` wherever its own file's code is placed**. -/
theorem walk_wrap_meets_fn {k : Nat} (hk : XInfixAt ConLecheX86.Text.InstRev3.fn.walk_wrap k) :
    wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") :=
  wrap_meets_code (code_eq_text3 ▸ hk)

end ConLecheX86.Prove.Walk.Wrap
