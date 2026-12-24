import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F9.LpTop

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Lp

variable [XHost]

theorem lp_go_meets_all {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version30.fn.all_lparams_defined k)
    (ans : Handle → Option Bool) :
    (lpGoC ans).Meets 0 (Kraken.Labels.label! "lp_go") :=
  lpGoC_of_below fun n => (lp_go_below hk ans n).1

end ConLecheX86.F2.Prove.F9.Lp
