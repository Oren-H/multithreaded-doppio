import ConLecheX86.F2.Prove.F9.PinRO.Eql2
import ConLecheX86.F2.Prove.F9.PinEqText

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 tagOf pack fld)
open ConLecheX86.Prove.F10.B3 (node_of_decodeL pack_lo32 decodeL_param_view)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinEq.RO.Eql

open_if_ns ConLecheX86.Prove.F9.PinEq.RO.Eql ConLecheX86.Prove.F9.PinEq.RO ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove
open ConLecheX86.F2.Prove.F9.PinEq.Eql
open ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe (p_retX p_exhX p_tailX meets_belowX)
open ConLecheX86.Prove.F9.Exh (exh meets_of_exh)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)
variable [XHost]

theorem pin_eql_meets_exh {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.pin_eq k) :
    (exh eqlC).Meets 0 (Kraken.Labels.label! "pin_eql") :=
  pin_eql_meets_exh_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F9.PinEq.RO.Eql
