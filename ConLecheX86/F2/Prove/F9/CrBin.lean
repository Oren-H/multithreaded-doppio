import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F9.CrAll
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Env.EnvFindXText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.Prove.Walk.Wrap (wrapC)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

theorem envFindXL_eq : envFindXL = ConLecheX86.F2.Prove.Env.envFindX := rfl

theorem consts_resolve_meetsX_text {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.consts_resolve k)
    (hke : XInfixAt ConLecheX86.Text.F2.fn.env_find k')
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    crTopX.Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  consts_resolve_meetsX hk (ConLecheX86.F2.Prove.Env.EnvFindX.env_find_meetsX hke) hl hwrap

/-- `consts_resolve` meets `crTopC`, the same hypotheses. -/
theorem consts_resolve_meets_text {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.consts_resolve k)
    (hke : XInfixAt ConLecheX86.Text.F2.fn.env_find k')
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  crTopC_of_X (consts_resolve_meetsX_text hk hke hl hwrap)

end ConLecheX86.F2.Prove.F9.Cr
