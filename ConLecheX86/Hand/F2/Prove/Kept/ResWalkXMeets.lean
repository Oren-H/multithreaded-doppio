import ConLecheX86Text.Version26
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.All

open Kraken.X64

open X86WP X86WP.Mech

namespace ConLecheX86.F2.Prove.Kept.Fresh.X

variable [XHost]

/-- The blocks are the text of `res_walk.s`. -/
theorem code_eq_text : E.code = ConLecheX86.Text.Version26.fn.res_walk := by rfl

theorem resWalkXB_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.res_walk k) (n : Nat) :
    (resWalkXB n).Meets 0 (Kraken.Labels.label! "res_walk") :=
  E.resWalk_meets_code (code_eq_text ▸ hk) n

end ConLecheX86.F2.Prove.Kept.Fresh.X
