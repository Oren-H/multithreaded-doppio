import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.F2.Prove.F11.G0.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.G0.PiResult

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.F2.Prove.F11.G0.StripCode (code)
open ConLecheX86.Prove.F11.WalkPureAux (kids lt3 lt_fuel fuel_lt ok_bind)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewBind_apply)
variable {σ : Type} [IndCtx σ]
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 pack fld pack_toNat)
open ConLecheX86.F2.Prove.F11 (viewE_tag viewE_fields viewE_span)
open ConLecheX86.Prove.F11 (words_e_ge)
variable [XHost]

/-- **`ib_pi_result`, the pinned text**: the code the reader reads
from the file, placed anywhere in any host program, meets `G0.piResultC σ` with reservation 0, for every model
state type `σ` with `[IndCtx σ]`. -/
theorem ib_pi_result_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (ConLecheX86.F2.Prove.F11.G0.piResultC σ).Meets 0 (Kraken.Labels.label! "ib_pi_result") :=
  ib_pi_result_meets_code (F2.Prove.F11.G0.StripCode.code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F11.G0.PiResult
