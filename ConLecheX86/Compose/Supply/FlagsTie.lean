import AsmRead
import ConLecheX86.Prove.F11.Iota.FlagsAtMeets
import ConLecheX86Text.Checker2
import ConLecheX86Text.F11G2_1
import ConLecheX86.Prove.F11.G2.Forms

open Kraken.X64

namespace ConLecheX86.Compose.Supply.Part229

open X86WP
open X86WP (XHost XInfixAt)

set_option maxRecDepth 1000000 in
theorem flags_at_placed_c2 [XHost] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11G2_1.fn.ib_flags_at k) :
    XInfixAt ConLecheX86.Text.Checker2.fn.ib_flags_at k :=
  (show ConLecheX86.Text.F11G2_1.fn.ib_flags_at = ConLecheX86.Text.Checker2.fn.ib_flags_at from rfl) ▸ hk

theorem flags_at_kc_of_field [XHost] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11G2_1.fn.ib_flags_at k) :
    (ConLecheX86.Prove.F11.RecK.flagsAtKC ConLecheX86.Prove.F11.shapeV).Meets 0
      (Kraken.Labels.label! "ib_flags_at") :=
  ConLecheX86.Prove.F11.Iota.FlagsAt.flagsAtKC_meets_checker2 (flags_at_placed_c2 hk)

end ConLecheX86.Compose.Supply.Part229
