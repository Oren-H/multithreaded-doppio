import ConLecheX86.Prove.F1.PvAlls
import ConLecheX86.Prove.F1.PvNamesEqText

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PvAlls

open ConLecheX86.Prove.F1

theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pv_alls := by rfl

variable [XHost]

/-- **`pv_alls`, the pinned text**, with `pv_names_eq`'s pinned text, placed anywhere. -/
theorem pv_alls_meets {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_alls k)
    (hk' : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_names_eq k') :
    pvAllsC.Meets D (Kraken.Labels.label! "pv_alls") :=
  pvAlls_meets_code (code_eq_text ▸ hk) (PvNamesEq.pv_names_eq_meets hk')

end ConLecheX86.Prove.F1.PvAlls
