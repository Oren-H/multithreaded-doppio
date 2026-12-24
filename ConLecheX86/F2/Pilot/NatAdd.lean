import ConLecheX86Text.Version29
import ConLecheX86.Pilot.NatAdd
import ConLecheX86.F2.Pilot.NatAddRun
import ConLecheX86.F2.Pilot.NatAddRunText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Pilot

variable [XHost]

theorem pilot_nat_add_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.pilot_nat_add k) :
    ConLecheX86.Pilot.natAddC.Meets 0 (Kraken.Labels.label! "pilot_nat_add") :=
  NatAddRun.pilot_nat_add_meets_code (NatAddRun.code_eq_text ▸ hk)

end ConLecheX86.F2.Pilot
