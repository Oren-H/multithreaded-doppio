import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F9.PinRO.Eql2
import ConLecheX86.F2.Prove.F9.PinRO.Eqll2
import ConLecheX86.F2.Prove.F9.PinRO.Eqe2
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.PinRO.Eqll2Text
import ConLecheX86.F2.Prove.F9.PinRO.Eql2Text

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO

open X86WP

variable [XHost]

/-- `pin_eqe` with the list read-only (C form), from the `pin_eq` placement alone. -/
theorem pin_eqe_meetsRO_closed_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.pin_eq k) :
    ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe") :=
  ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe.pin_eqe_meets hk (ConLecheX86.F2.Prove.F9.PinEq.RO.Eql.pin_eql_meets_exh hk)
    (ConLecheX86.F2.Prove.F9.PinEq.RO.Eqll.pin_eqll_meetsX hk (ConLecheX86.F2.Prove.F9.PinEq.RO.Eql.pin_eql_meets_exh hk))

theorem lit_shape_ok_meetsRO_closed_f2 {k k_pin_eq : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.lit_shape_ok k)
    (h_pin_eq : XInfixAt ConLecheX86.Text.Version30.fn.pin_eq k_pin_eq) :
    ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO.litShapeRC.Meets 0 (Kraken.Labels.label! "lit_shape_ok") :=
  lit_shape_ok_meetsRO_f2 hk (pin_eqe_meetsRO_closed_f2 h_pin_eq)

end ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO
