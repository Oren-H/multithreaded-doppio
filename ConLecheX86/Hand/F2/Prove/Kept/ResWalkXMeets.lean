import ConLecheX86Text.Version14
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkXAll
import ConLecheX86.F2.Prove.Kept.ResWalkText

open Kraken.X64

open X86WP X86WP.Mech

namespace ConLecheX86.F2.Prove.Kept.Fresh.X

variable [XHost]

theorem resWalkXB_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.res_walk k) (n : Nat) :
    (resWalkXB n).Meets 0 (Kraken.Labels.label! "res_walk") :=
  resWalk_meets_code (rwCode_eq_text ▸ hk) n

/-- **`res_walk` meets its contract in the X form at every entry** (`resWalkX = resWalkXB (2^64)`). -/
theorem resWalkX_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.res_walk k) :
    resWalkX.Meets 0 (Kraken.Labels.label! "res_walk") :=
  resWalkXB_meets_text hk (2 ^ 64)

end ConLecheX86.F2.Prove.Kept.Fresh.X
