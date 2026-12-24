import ConLecheX86.F2.Prove.F9.CrMark
import ConLecheX86.F2.Prove.F9.CrBMarkB
import ConLecheX86.F2.Prove.F9.CrMarkB
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.CrBCode

namespace ConLecheX86.F2.Prove.F9.Cr.B
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

theorem r_mark {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : CArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) (aws : List (BitVec 64)) (f : Nat) :
    (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.mark v aws f) :=
  r_markB hk ans x R ra t v aws f

end ConLecheX86.F2.Prove.F9.Cr.B
