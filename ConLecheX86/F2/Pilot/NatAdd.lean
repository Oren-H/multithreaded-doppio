import ConLecheX86.Pilot.NatAdd
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Pilot

set_option maxRecDepth 1000000 in
theorem code_eq_f2 : ConLecheX86.Pilot.code = ConLecheX86.Text.F2.fn.pilot_nat_add := by rfl

variable [XHost]

theorem pilot_nat_add_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pilot_nat_add k) :
    ConLecheX86.Pilot.natAddC.Meets 0 (Kraken.Labels.label! "pilot_nat_add") :=
  ConLecheX86.Pilot.natAdd_meets_code (code_eq_f2 ▸ hk)

end ConLecheX86.F2.Pilot
