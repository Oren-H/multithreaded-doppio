import ConLecheX86.F2.Pilot.NatAddRun
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Pilot ConLecheX86.F2.Pilot

namespace ConLecheX86.F2.Pilot.NatAddRun

set_option maxRecDepth 1000000 in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.pilot_nat_add := by rfl

end ConLecheX86.F2.Pilot.NatAddRun
