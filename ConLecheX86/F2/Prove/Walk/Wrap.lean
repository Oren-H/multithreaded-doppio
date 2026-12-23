import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.Wrap

open X86WP ConLecheX86.Prove.Walk.Wrap

variable [XHost]

theorem code_eq_text : ConLecheX86.Prove.Walk.Wrap.code = ConLecheX86.Text.F2.fn.walk_wrap := by rfl

theorem walk_wrap_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k) :
    wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") :=
  wrap_meets_code (code_eq_text ▸ hk)

theorem walk_wrap_meets_fn {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k) :
    wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") :=
  walk_wrap_meets_f2 hk

end ConLecheX86.F2.Prove.Walk.Wrap
