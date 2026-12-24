import ConLecheX86.F2.Prove.Kept.SecondXPut
import ConLecheX86.F2.Prove.Kept.SecondXCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.SecondX

variable [XHost]

theorem kr_x2_put_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_x2 k) : x2PutC.Meets 0 (Kraken.Labels.label! "kr_x2_put") := by
  rw [← code_eq_text] at hk
  exact put_meets_code hk.append_left

end ConLecheX86.F2.Prove.Kept.SecondX
