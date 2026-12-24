import ConLecheX86.F2.Prove.F7.OffsetMeets2
import ConLecheX86.F2.Prove.F7.OffsetText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Offset

open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

section Region2

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem defeq_offset_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.defeq_offset k) {n : Nat}
    (hS : HSlots V) (hK : KnotMeets V K n) {nd : Nat} (hnd : nd + 32 ≤ cStackSlack)
    (hnp : (natPredC V nd).Meets 0 (Kraken.Labels.label! "nat_pred")) :
    (offsetC V K n).Meets 0 (Kraken.Labels.label! "defeq_offset") :=
  defeq_offset_meets_code V K (ocode_eq_text ▸ hk) hS hK hnd hnp

end Region2

end ConLecheX86.F2.Prove.F7.Offset
