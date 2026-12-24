import ConLecheX86.F2.Prove.F9.CrMeets
import ConLecheX86.F2.Prove.F9.CrBGo
import ConLecheX86.F2.Prove.F9.CrGo
import ConLecheX86.F2.Prove.F9.CrBCompound
import ConLecheX86.F2.Prove.F9.CrCompound
import ConLecheX86.F2.Prove.F9.CrBMark
import ConLecheX86.F2.Prove.F9.CrMark
import ConLecheX86.F2.Prove.F9.CrBTop
import ConLecheX86.F2.Prove.F9.CrTop
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.CrBSpec
import ConLecheX86.F2.Prove.F9.CrNames

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.Prove.Walk.Wrap (wrapC)
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.CrBCode (code)

namespace ConLecheX86.F2.Prove.F9.Cr.B
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

theorem cr_go_meets_code {k k0 : Nat} (hk : XInfixAt code k) (hk0 : XInfixAt ConLecheX86.F2.Prove.F9.CrCode.code k0)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (ans : Handle → Option Bool) :
    (crGoX ans).Meets 0 (Kraken.Labels.label! "cr_go_b") :=
  cr_go_meets_of hk ans (cr_find_meets_code hk0 hef) (cr_names_meets_code hk0 hef) hl
    (fun x R ra t _ v => r_compound hk ans x R ra t v)
    (fun x R ra t _ v => r_c3 hk ans x R ra t v)
    (fun x R ra t v aws f => r_mark hk ans x R ra t v aws f)

theorem consts_resolve_meetsX_code {k k0 : Nat} (hk : XInfixAt code k) (hk0 : XInfixAt ConLecheX86.F2.Prove.F9.CrCode.code k0)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    crTopX.Meets 0 (Kraken.Labels.label! "consts_resolve_b") :=
  Top.crTop_meets_code hk hwrap (cr_go_meets_code hk hk0 hef hl)

end ConLecheX86.F2.Prove.F9.Cr.B
