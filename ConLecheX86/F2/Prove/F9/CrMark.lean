import ConLecheX86.F2.Prove.F9.CrMarkB
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

/-- **`cr_go__mark`'s region** (the memo put, then the return of 1). -/
theorem r_mark {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : GArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) (nst : ConLecheX86.F2.Prove.Walk.Wn.NumSt) (f : Nat) :
    (cuts ans x R ra t).Region (OutC ans x R ra t) (.mark v nst f) :=
  r_markB hk ans x R ra t v nst f

end ConLecheX86.F2.Prove.F9.Cr
