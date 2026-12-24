import ConLecheX86.F2.Prove.F7.QuickDefeqMeets2
import ConLecheX86.F2.Prove.F7.DefeqTie

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.QuickDefeq

open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem quick_defeq_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.quick_defeq k) {n : Nat}
    (hc : Callees V K n) :
    (ConLecheX86.F2.Prove.F7.Arm.quickC V K n).Meets 0 (Kraken.Labels.label! "quick_defeq") :=
  quick_defeq_meets_code V K (code_eq_list ▸ ConLecheX86.F2.Prove.F7.DefeqTie.at_quick hk) hc

end ConLecheX86.F2.Prove.F7.QuickDefeq
