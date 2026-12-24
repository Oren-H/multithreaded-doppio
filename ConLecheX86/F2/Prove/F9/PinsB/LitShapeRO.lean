import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F9.PinsB.LitShape
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeSmallText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO

variable [XHost]

/-- **`lit_shape_ok` meets `litShapeRC`**, at any placement of its pinned text, given `pin_eqe`'s read-only
contract. -/
theorem lit_shape_ok_meetsRO_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.lit_shape_ok k)
    (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO.litShapeRC.Meets 0 (Kraken.Labels.label! "lit_shape_ok") :=
  ConLecheX86.F2.Prove.F9.PinsB.LitShape.litShapeRC_of_small ConLecheX86.F2.Prove.F9.PinsB.LitShape.slotsTie
    (ConLecheX86.F2.Prove.F9.PinsB.LitShape.Small.lit_shape_ok_meetsS hk hE)

end ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO
