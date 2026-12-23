import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86Text.F2

open Kraken.X64

set_option maxRecDepth 8192

open X86WP X86WP.Mech

namespace ConLecheX86.F2.Prove.F5.Spine

theorem spine_text : ConLecheX86.Text.F2.fn.spine = code_len ++ code_fill := by rfl

variable [XHost]

theorem spine_len_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.spine k) :
    spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") :=
  spine_len_meets (infix_append_left (spine_text ▸ hk))

theorem spine_fill_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.spine k) :
    spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") :=
  spine_fill_meets (infix_append_right (spine_text ▸ hk))

end ConLecheX86.F2.Prove.F5.Spine
