import ConLecheX86.Prove.F1.PvFlat
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F1.PvFlatText

open Kraken.X64

open X86WP
open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvFlatL in
open ConLecheX86.Prove.F1.PvFlatL in
open ConLecheX86.Prove.F1.PvFlatL
open ConLecheX86.Prove.F1.PvFlat

namespace ConLecheX86.F2.Prove.F1.PvFlat

variable [XHost]

theorem pv_flat_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pv_flat k) :
    pvFlatC.Meets 0 (Kraken.Labels.label! "pv_flat") :=
  ConLecheX86.Prove.F1.PvFlat.pv_flat_meets (k := k) (hk := (ConLecheX86.F2.Tie.Checker5_pv_flat_f2.trans ConLecheX86.Compose.CutTieC3.F1Ind_pv_flat_c3) ▸ hk)

end ConLecheX86.F2.Prove.F1.PvFlat
