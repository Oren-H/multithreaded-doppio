import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F9.CrMeets

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.Prove.Walk.Wrap (wrapC)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.CrCode

/-- The blocks are the text of `consts_resolve.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.consts_resolve := by rfl

end ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr

variable [XHost]

/-- **`consts_resolve` meets `crTopX`** (X form: a give-up ends at `cl_exhausted`), given `env_find`, `lit_stored` and
`walk_wrap`. -/
theorem consts_resolve_meetsX {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.consts_resolve k)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    crTopX.Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  consts_resolve_meetsX_code (CrCode.code_eq_text ▸ hk) hef hl hwrap

/-- `consts_resolve` meets `crTopC` (the C form), on the same callees. -/
theorem consts_resolve_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.consts_resolve k)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  crTopC_of_X (consts_resolve_meetsX hk hef hl hwrap)

end ConLecheX86.F2.Prove.F9.Cr
