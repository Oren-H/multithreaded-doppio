import ConLecheX86.F2.Prove.Kept.SecondXLook
import ConLecheX86.F2.Prove.Kept.SecondXCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.SecondX

variable [XHost]

theorem kr_x2_look_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_x2 k) : x2LookC.Meets 0 (Kraken.Labels.label! "kr_x2_look") := by
  rw [← code_eq_text] at hk
  exact look_meets_code hk.append_right.append_left

end ConLecheX86.F2.Prove.Kept.SecondX
