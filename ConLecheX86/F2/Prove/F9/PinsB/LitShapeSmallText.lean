import ConLecheX86.F2.Prove.F9.PinsB.LitShapeSmall
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons)
open ConLecheX86.Prove.F11 (LpsRO)

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape.Small

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB
open ConLecheX86.F2.Prove.F9.PinsB.LitShape
variable [XHost]

/-- **`lit_shape_ok`, the pinned text**, placed anywhere: it meets `litShapeSC`, given `pin_eqe`'s read-only
contract. -/
theorem lit_shape_ok_meetsS {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.lit_shape_ok k)
    (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    litShapeSC.Meets 0 (Kraken.Labels.label! "lit_shape_ok") :=
  small_meets_code (code_eq_text ▸ hk) hE

end ConLecheX86.F2.Prove.F9.PinsB.LitShape.Small
