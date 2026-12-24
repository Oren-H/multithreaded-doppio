import ConLecheX86.Prove.F1.PvFlags
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F1.PvFlagsText

open Kraken.X64

open X86WP
open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend ConLecheX86.Model.Parse
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvFlags

namespace ConLecheX86.F2.Prove.F1.PvFlags

variable [XHost]

theorem pv_flags_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pv_flags k) :
    pvFlagsC.Meets 0 (Kraken.Labels.label! "pv_flags") :=
  ConLecheX86.Prove.F1.PvFlags.pv_flags_meets (k := k) (hk := (ConLecheX86.F2.Tie.Checker5_pv_flags_f2.trans ConLecheX86.Compose.CutTieC3.F1Ind_pv_flags_c3) ▸ hk)

end ConLecheX86.F2.Prove.F1.PvFlags
