import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Walk.GoNBase
import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Prove.Walk.Inst1Text
import ConLecheX86.F2.Prove.Walk.AbsGoMeets
import ConLecheX86.F2.Prove.Walk.LiftGoMeets
import ConLecheX86.F2.Prove.F5.InstLiftGoMeets
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Walk.AbsCodeText
import ConLecheX86.F2.Prove.Walk.LiftCodeText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.Part292

variable [XHost]

theorem ib_flags_at_closed
    (flagsAtG_meets_checker2 : ∀ {k : Nat} (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat),
      XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k →
      (ConLecheX86.F2.Prove.F11.G2.flagsAtG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_flags_at"))
    (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.G2.flagsAtG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
      (Kraken.Labels.label! "ib_flags_at") :=
  flagsAtG_meets_checker2 T nd hk

end ConLecheX86.F2.Compose.Closed.Part292
