import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVarText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem ib_class_of_motive_var_closed :
    ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.ib_class_read_minor k →
      ConLecheX86.Prove.F11.ClassOfMotiveVar.comvC.Meets 0 (Kraken.Labels.label! "ib_class_of_motive_var") := by
  intro _ k h1
  exact ConLecheX86.F2.Prove.F11.ClassOfMotiveVar.comv_meets (k := k) h1

end ConLecheX86.F2.Compose.Closed
