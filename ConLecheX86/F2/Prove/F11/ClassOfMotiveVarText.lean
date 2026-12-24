import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinorText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.ClassOfMotiveVar

open ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.ClassOfMotiveVar
open ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor (code code_eq_text)
variable [XHost]

theorem comv_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.ib_class_read_minor k) :
    comvC.Meets 0 (Kraken.Labels.label! "ib_class_of_motive_var") :=
  comv_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
