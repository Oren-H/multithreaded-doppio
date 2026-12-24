import ConLecheX86.Prove.F1.PvNParams
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F1.PvNParamsText

open Kraken.X64

open X86WP
open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvNParams

namespace ConLecheX86.F2.Prove.F1.PvNParams

variable [XHost]

theorem pv_nparams_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pv_nparams k) :
    pvNParamsC.Meets 0 (Kraken.Labels.label! "pv_nparams") :=
  ConLecheX86.Prove.F1.PvNParams.pv_nparams_meets (k := k) (hk := (ConLecheX86.F2.Tie.Checker5_pv_nparams_f2.trans ConLecheX86.Compose.CutTieC3.F1Ind_pv_nparams_c3) ▸ hk)

end ConLecheX86.F2.Prove.F1.PvNParams
