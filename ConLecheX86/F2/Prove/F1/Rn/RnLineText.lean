import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F1.Rn.RnText
import ConLecheX86.Prove.F1.Rn.RnLine

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open ConLecheX86.Prove.F1.Rn

namespace ConLecheX86.F2.Prove.F1.Rn

variable [XHost]

/-- **`rn_line`, the pinned text**, meets its contract; `ki` and `kd` are where `rn_ind` and `rn_ids` lie. -/
theorem rn_line_meets {k ki kd : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.rn_line k)
    (hki : XInfixAt ConLecheX86.Text.Version14.fn.rn_ind ki) (hkd : XInfixAt ConLecheX86.Text.Version14.fn.rn_ids kd) :
    lineC.Meets 64 (Kraken.Labels.label! "rn_line") :=
  RnLine.rn_line_meets_code (rn_line_eq_text ▸ hk) (rn_ids_meets hkd) (rn_ind_meets hki hkd)

end ConLecheX86.F2.Prove.F1.Rn
