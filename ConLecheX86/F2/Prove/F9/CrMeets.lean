import ConLecheX86.F2.Prove.F9.CrGo
import ConLecheX86.F2.Prove.F9.CrCompound
import ConLecheX86.F2.Prove.F9.CrMark
import ConLecheX86.F2.Prove.F9.CrTop
import ConLecheX86.F2.Prove.F9.CrFinal
import ConLecheX86.F2.Prove.F9.CrNames
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.Prove.Walk.Wrap (wrapC)
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.CrCode (code)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

/-- **`cr_go` meets `crGoX ans` for every answer table**, given `env_find` and `lit_stored`. -/
theorem cr_go_meets_code {k : Nat} (hk : XInfixAt code k)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (ans : Handle → Option Bool) :
    (crGoX ans).Meets 0 (Kraken.Labels.label! "cr_go") :=
  cr_go_meets_of hk ans (cr_find_meets_code hk hef) (cr_names_meets_code hk hef) hl
    (fun x R ra t _ v => r_compound hk ans x R ra t v)
    (fun x R ra t _ v => r_c3 hk ans x R ra t v)
    (fun x R ra t v aws f => r_mark hk ans x R ra t v aws f)

/-- **`consts_resolve` meets `crTopX`**,
given `env_find`, `lit_stored` and `walk_wrap`. -/
theorem consts_resolve_meetsX_code {k : Nat} (hk : XInfixAt code k)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    crTopX.Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  Top.crTop_meets_code hk hwrap (cr_go_meets_code hk hef hl)

end ConLecheX86.F2.Prove.F9.Cr
