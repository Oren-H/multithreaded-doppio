import ConLecheX86Text.Version37
import ConLecheX86.Prove.F1.PsNatB1Run
import ConLecheX86.Prove.F1.PsNatB1RunText

open Kraken.X64

open X86WP
open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat

namespace ConLecheX86.F2.Prove.F1.PsNat

variable [XHost]

theorem ps_nat_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ps_nat k) :
    psNatC.Meets 0 (Kraken.Labels.label! "ps_nat") :=
  ConLecheX86.Prove.F1.PsNatB1.ps_nat_meets (k := k) hk

end ConLecheX86.F2.Prove.F1.PsNat
