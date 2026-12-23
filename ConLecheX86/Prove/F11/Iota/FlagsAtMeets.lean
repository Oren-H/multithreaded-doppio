import ConLecheX86.Prove.F11.Iota.FlagsAt
import ConLecheX86.Prove.F11.Iota.FlagsAtText
import ConLecheX86.Prove.F11.Iota.FlagsAtForms

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Iota.FlagsAt

variable [XHost]

/-- **The core contract at the checker's text.** -/
theorem core_meets_checker2 {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Checker2.fn.ib_flags_at k) :
    flagsAtCoreC.Meets 0 (Kraken.Labels.label! "ib_flags_at") :=
  flags_at_core_meets (k := k) (by rw [code_eq_text, ← checker2_eq_text]; exact hk)

theorem flagsAtKC_meets_checker2 {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Checker2.fn.ib_flags_at k) :
    (RecK.flagsAtKC shapeV).Meets 0 (Kraken.Labels.label! "ib_flags_at") :=
  Forms.flags_at_kc_meets_of_core (core_meets_checker2 hk)

end ConLecheX86.Prove.F11.Iota.FlagsAt
