import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Prove.F5.HasLooseBVarCode2Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.F2.Prove.F5.Read
open ConLecheX86.Prove (Store.fld)

namespace ConLecheX86.F2.Prove.F5.HLB

variable [XHost]

theorem goMC_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k) :
    goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m") :=
  goMC_meets_code (code_eq_text ▸ hk).append_right
    (goC_meets_code (code_eq_text ▸ hk).append_left.append_right)

theorem has_loose_bvar_in_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k)
    (hgm : goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m")) :
    hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") :=
  in_meets_code (code_eq_text ▸ hk) hgm

/-- **`has_loose_bvar` meets its contract**: as `has_loose_bvar_in_meets`, with `i` in `rdi`, `e` in `rsi` and the
answer `looseBVarBS st e i` (the tail jump to `has_loose_bvar_in` with the window 1; `lbb_eq_lbi`), and gated on
the memo walk's contract for the same reason. -/
theorem has_loose_bvar_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k)
    (hgm : goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m")) :
    hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar") :=
  b_meets_code (code_eq_text ▸ hk) hgm

end ConLecheX86.F2.Prove.F5.HLB
