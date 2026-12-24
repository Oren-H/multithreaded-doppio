import ConLecheX86.F2.Prove.F9.PinsB.LitShape
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeSmallText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape

variable [XHost]

/-- **`lit_shape_ok` meets `litShapeC`**, at any placement of its pinned text, given
`pin_eqe`'s read-only contract. -/
theorem lit_shape_ok_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.lit_shape_ok k)
    (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    ConLecheX86.F2.Prove.F9.PinsB.LitShape.litShapeC.Meets 0 (Kraken.Labels.label! "lit_shape_ok") :=
  litShapeC_of_small slotsTie (Small.lit_shape_ok_meetsS hk hE)

end ConLecheX86.F2.Prove.F9.PinsB.LitShape
