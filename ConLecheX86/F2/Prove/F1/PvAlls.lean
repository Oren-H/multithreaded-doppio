import ConLecheX86.Prove.F1.PvAlls
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F1.PvAllsText

open Kraken.X64

open X86WP
open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvAlls

namespace ConLecheX86.F2.Prove.F1.PvAlls

variable [XHost]

theorem pv_alls_meets {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pv_alls k)
    (hk' : XInfixAt ConLecheX86.Text.F2.fn.pv_names_eq k') :
    pvAllsC.Meets D (Kraken.Labels.label! "pv_alls") :=
  ConLecheX86.Prove.F1.PvAlls.pv_alls_meets (k := k) (k' := k') (hk := (ConLecheX86.F2.Tie.Checker5_pv_alls_f2.trans ConLecheX86.Compose.CutTieC3.F1Ind_pv_alls_c3) ▸ hk) (hk' := (ConLecheX86.F2.Tie.Checker5_pv_names_eq_f2.trans ConLecheX86.Compose.CutTieC3.F1Ind_pv_names_eq_c3) ▸ hk')

end ConLecheX86.F2.Prove.F1.PvAlls
