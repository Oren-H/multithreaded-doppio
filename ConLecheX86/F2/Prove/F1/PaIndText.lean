import ConLecheX86.F2.Prove.F1.PaInd
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
  ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F1.PaInd

open ConLecheX86.Prove.F1.PaInd (D)
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply
variable [XHost]

omit [XHost] in
/-- The block above is the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.pa_ind := by rfl

/-- **`pa_ind`, the pinned text.** The code the reader reads from the pinned text of `pa_ind`,
placed anywhere in any host program, meets `indC`, when `pa_ind_res`, `pi_validate` and `pa_ind_build` meet
theirs. -/
theorem pa_ind_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pa_ind k)
    (hu : PvUnsafe.pvUnsafeC.Meets 0 (Kraken.Labels.label! "pv_unsafe"))
    (hf : PvFlags.pvFlagsC.Meets 0 (Kraken.Labels.label! "pv_flags"))
    (hn : PvNParams.pvNParamsC.Meets 0 (Kraken.Labels.label! "pv_nparams"))
    (hres : PaIndRes.iresC.Meets 32 (Kraken.Labels.label! "pa_ind_res"))
    (hval : ConLecheX86.F2.Prove.F1.PiValidate.piValidateC.Meets ConLecheX86.F2.Prove.F1.PiValidate.D (Kraken.Labels.label! "pi_validate"))
    (hbld : PaIndBuild.buildC.Meets 48 (Kraken.Labels.label! "pa_ind_build")) :
    PaInd.indC.Meets PaInd.D (Kraken.Labels.label! "pa_ind") :=
  pa_ind_meets_code (code_eq_text ▸ hk) hu hf hn hres hval hbld

end ConLecheX86.F2.Prove.F1.PaInd
