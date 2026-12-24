import ConLecheX86.Prove.F1.PvUnsafe
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F1.PvUnsafeText

open Kraken.X64

open X86WP
open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvUnsafe

namespace ConLecheX86.F2.Prove.F1.PvUnsafe

variable [XHost]

theorem pv_unsafe_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pv_unsafe k) :
    pvUnsafeC.Meets 0 (Kraken.Labels.label! "pv_unsafe") :=
  ConLecheX86.Prove.F1.PvUnsafe.pv_unsafe_meets (k := k) (hk := (ConLecheX86.F2.Tie.Checker5_pv_unsafe_f2.trans ConLecheX86.Compose.CutTieC3.F1Ind_pv_unsafe_c3) ▸ hk)

end ConLecheX86.F2.Prove.F1.PvUnsafe
