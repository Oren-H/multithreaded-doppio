import ConLecheX86.Prove.F1.PaIndRes
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.PaIndRes

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply
variable [XHost]

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.pa_ind_res := by rfl

/-- **`pa_ind_res`, the pinned text.** The code the reader reads from the pinned text of `pa_ind_res`, placed anywhere in any host program, meets `iresC`, when `pa_rlist` meets `rlC`. -/
theorem pa_ind_res_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.pa_ind_res k)
    (hrl : PaRlist.rlC.Meets 0 (Kraken.Labels.label! "pa_rlist")) :
    iresC.Meets 32 (Kraken.Labels.label! "pa_ind_res") :=
  pa_ind_res_meets_code (code_eq_text ▸ hk) hrl

end ConLecheX86.Prove.F1.PaIndRes
