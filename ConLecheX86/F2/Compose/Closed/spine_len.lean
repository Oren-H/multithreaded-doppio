import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F5.SpineText2

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem spine_len_closed :
    ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.spine k →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") := by
  intro _ k h1
  exact ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 (k := k) h1

end ConLecheX86.F2.Compose.Closed
