import ConLecheX86.F2.Prove.Kept.PmGetL
import ConLecheX86Text.Version14

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.PmGetL

/-- The blocks of `pm_get_l` are the text of `pm_get_l.s`. -/
theorem code_eq_text : ConLecheX86.Prove.Kept.PmGetL.code = ConLecheX86.Text.Version14.fn.pm_get_l := by rfl

/-- **`pm_get_l`, the pinned text**, meets its contract at every placement `k` in any host. -/
theorem pm_get_l_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pm_get_l k) :
    pmGetLC.Meets 0 (Kraken.Labels.label! "pm_get_l") :=
  pm_get_l_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Kept.PmGetL
