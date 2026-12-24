import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F9.CrAll
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Env.EnvFindXText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.Walk.Wn (clearC Key.KLookRuns)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

theorem consts_resolve_door_text {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.consts_resolve k)
    (hke : XInfixAt ConLecheX86.Text.F2.fn.env_find k')
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (look : Key.KLookRuns) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (hleaf : ∃ kl, XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW Top.crTopD Top.BackD 0 (Kraken.Labels.label! "consts_resolve__door") :=
  consts_resolve_door hk (ConLecheX86.F2.Prove.Env.EnvFindX.env_find_meetsX hke) hl look hcl hleaf

end ConLecheX86.F2.Prove.F9.Cr
