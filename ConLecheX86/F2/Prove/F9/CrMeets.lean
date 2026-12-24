import ConLecheX86.F2.Prove.F9.CrGo
import ConLecheX86.F2.Prove.F9.CrTop
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.CrNames

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.Walk.Wn (clearC Key.KLookRuns)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.CrCode (code)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

theorem cr_go_meets_code {k : Nat} (hk : XInfixAt code k)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (look : Key.KLookRuns) (ans : Handle → Option Bool) :
    MeetsW (crGoX ans) (FullC ans) 0 (Kraken.Labels.label! "cr_go") :=
  cr_go_meets_of hk ans (cr_find_meets_code hk hef) (cr_names_meets_code hk hef) hl look

theorem consts_resolve_door_code {k : Nat} (hk : XInfixAt code k)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (look : Key.KLookRuns) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (hleaf : ∃ kl, XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl) :
    MeetsW Top.crTopD Top.BackD 0 (Kraken.Labels.label! "consts_resolve__door") :=
  let ⟨_, hf⟩ := hleaf
  Top.crTop_meetsW hk hf hcl (cr_go_meets_code hk hef hl look)

end ConLecheX86.F2.Prove.F9.Cr
