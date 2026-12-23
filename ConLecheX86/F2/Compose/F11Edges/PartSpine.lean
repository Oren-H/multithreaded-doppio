import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Compose.Bridge.B24
import ConLecheX86.F2.Compose.Bridge.B77
import ConLecheX86.F2.Compose.FieldsF5
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.F11Edges.PartSpine

/-- **`spine_len` in the F11 knot form, from the placement alone**. -/
theorem spine_len_meetsK [XHost] {T : ConLecheX86.F2.Prove.F11.TierI} {nd k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.spine k) :
    (ConLecheX86.F2.Prove.F11.spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len") :=
  ConLecheX86.F2.Compose.Bridge.B22.spineLenK_of_spineLenC
    (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 hk)

end ConLecheX86.F2.Compose.F11Edges.PartSpine
