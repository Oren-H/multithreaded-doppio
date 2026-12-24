import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.Prove.F9.LpsHasText
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.F2.Compose.Bridge.LeafReadersB

open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

section L33

variable [XHost]
open ConLecheX86.Prove.F9.LpsHas (Args lpsHasC)

omit [XHost] in
theorem text_eq : ConLecheX86.Text.F2.fn.lps_has = ConLecheX86.Text.Lps.fn.lps_has := rfl

theorem leafLpsHasK_of_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lps_has k) (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Leaf.lpsHasK T nd).Meets 0 (Kraken.Labels.label! "lps_has") :=
  leafLpsHasK_of_lpsHasC T (ConLecheX86.Prove.F9.LpsHas.lps_has_meets (text_eq ▸ hk)) nd

end L33

end ConLecheX86.F2.Compose.Bridge.LeafReadersB
