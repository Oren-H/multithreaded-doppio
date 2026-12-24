import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F9.CrMeets

open Kraken.X64

open X86WP X86WP.Mech
open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.Walk.Wn (clearC Key.KLookRuns)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.CrCode

/-- The blocks are the text of `consts_resolve.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.consts_resolve := by rfl

end ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr

variable [XHost]

theorem consts_resolve_door {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.consts_resolve k)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (look : Key.KLookRuns) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (hleaf : ∃ kl, XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW Top.crTopD Top.BackD 0 (Kraken.Labels.label! "consts_resolve__door") :=
  consts_resolve_door_code (CrCode.code_eq_text ▸ hk) hef hl look hcl hleaf

end ConLecheX86.F2.Prove.F9.Cr
