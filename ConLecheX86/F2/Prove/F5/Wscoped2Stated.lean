import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F5.Wscoped2
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.F2.Prove.F5.Wscoped2Stated
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5

open ConLecheX86.F2.Prove.F5.Wscoped2

variable [XHost]

theorem wscoped2_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.wscoped k)
    (hwr : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    wscoped2C.Meets 0 (Kraken.Labels.label! "wscoped") :=
  ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2_meets_text hk hwr

end ConLecheX86.F2.Prove.F5.Wscoped2Stated
